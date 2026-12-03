module

public import Foxglove.Rules
public import Foxglove.Rules.Ownership

/-! # Adequacy

What a proved triple says about the program itself.  The rules of `Rules.lean` are sound for
`wp`, but `wp` quantifies over ambient footprints and frames.  Adequacy says what the triple
means for the program run by itself, as a distribution over its results: its law `lawOf`, the
mass its own run on the coin-flip tape puts on each value.

The theorems come in three layers.

* **Raw adequacy** (`wp_adequate`).  Instantiate `wp` at the unit footprint (nothing read yet)
  and the unit frame: some valid resource inside the closed run's output space owns the
  postcondition of the run's result.  This is the definition of `wp`, unfolded.
* **The semantic core** (`lawOf_map_eq_of_own_hasDistribution`, `lawOf_eq_zero_of_own_sure`).
  A resource inside the run's output space measures the run's result as the run does: if it
  gives `f ∘ result` the law `μ`, then `μ` is the law of `f <$> t`, and if it makes a
  predicate of the result sure, the run gives that predicate's failures no mass.  These are
  facts about the model: the closed run is the fixpoint of the program's root tree
  (`run_one_spec`), and a space below it agrees with it on its own measurable and null sets.
* **Adequacy for each kind of postcondition** (`ADEQUACY_LAW`, `ADEQUACY_EXISTS`,
  `ADEQUACY_PROB`, `ADEQUACY_SURE`, and the stateful `ADEQUACY_ST_*`), derived from the two
  layers above.  These are what a user applies: from `⊢ wp t ⦃X, X ~ μ⦄` conclude
  `lawOf t = μ`; from a bound on some law of the result, conclude the bound on the program's
  law.

Bluebell (Bao, D'Osualdo and Farzan) and Amaryllis (Lohse et al.) each state adequacy for
their weakest precondition; the shape here follows theirs, adapted to Foxglove's monadic
programs, whose result is a random variable rather than a store. -/

@[expose] public section

namespace Foxglove

open ProbSpace Iris BI UpperSetBI OURAProp Interp Interp.ProbTree
open scoped ENNReal

noncomputable section

/-! ### Raw adequacy -/

section Raw

variable {α : Type} [Inhabited α] {m : Type → Type} [BernoulliInterpretable m]

/-- **Raw adequacy.**  A proved triple holds of the closed run, the run from the unit
footprint: some valid resource inside the run's output space owns the postcondition of the
run's result. -/
theorem wp_adequate {t : m α} {Q : RV α → FProp} (h : ⊢ wp t Q) :
    ∃ b : BoundedFootprintSpace Bool,
      b ≤ (run t 1).1.toSpace ∧ ✓b ∧ (own b ⊢ Q (result (run t 1))) := by
  obtain ⟨b, hb₁, hb₂, -, hb₄⟩ := h 1 OrderedUnitalResourceAlgebra.valid_one (show (1 : BoundedFootprintSpace Bool) ≤ 1 from le_refl 1)
    1 1 BoundedFootprintPsp.valid_one (by rw [mul_one]; exact PSp.one_le)
  exact ⟨b, by rwa [mul_one] at hb₁, hb₂, hb₄⟩

end Raw

/-! ### The closed run

The run from the unit footprint is the fixpoint of the program's root tree: its space carries
that tree's σ-algebra and measure, and the value it reports is `runValue`.  `lawOf` is that
measure's mass on the preimage of a point, and `lawSet` on the preimage of a set. -/

section ClosedRun

open MeasureTheory Interp.ProbTree.BoundedFootprintPsp

variable {α β : Type}

/-- The mass the run of `m` puts on the tapes whose value lies in `S`. -/
def lawSet (m : BernoulliM α) (S : Set α) : ℝ≥0∞ :=
  (fixpoint (rootTree m)).2 (runValue m ⁻¹' S)

lemma lawSet_pure (a : α) (S : Set α) [Decidable (a ∈ S)] :
    lawSet (PFunctor.FreeM.pure a : BernoulliM α) S = if a ∈ S then 1 else 0 := by
  unfold lawSet
  refine Eq.trans (measure_congr_tree (fixpoint_rootTree_pure a) _) ?_
  change (rootTree (PFunctor.FreeM.pure a : BernoulliM α)).2 _ = _
  by_cases h : a ∈ S
  · rw [show runValue (PFunctor.FreeM.pure a : BernoulliM α) ⁻¹' S = Set.univ from by
      ext ρ; simp [runValue, h], rootTree_univ]
    simp [h]
  · rw [show runValue (PFunctor.FreeM.pure a : BernoulliM α) ⁻¹' S = ∅ from by
      ext ρ; simp [runValue, h], measure_empty]
    simp [h]

lemma lawSet_liftBind (op : BernoulliPFunctor.A) (c : BernoulliPFunctor.B op → BernoulliM α)
    (S : Set α) :
    lawSet (PFunctor.FreeM.liftBind op c) S
      = flipWeight op.1 true * lawSet (c true) S + flipWeight op.1 false * lawSet (c false) S := by
  have hE : MeasurableSet[(ProbTree.node (fixpoint (rootTree (c true))).1
      (fixpoint (rootTree (c false))).1).ms]
      (runValue (PFunctor.FreeM.liftBind op c) ⁻¹' S) := by
    have h := (reports_fixpoint_rootTree
      (PFunctor.FreeM.liftBind op c)).measurableSet_preimage S
    rw [congrArg Sigma.fst (fixpoint_rootTree_liftBind op c)] at h
    exact h
  unfold lawSet
  refine Eq.trans (measure_congr_tree (fixpoint_rootTree_liftBind op c) _) ?_
  change joinMeasure (flipWeight op.1 true • _) (flipWeight op.1 false • _) _ = _
  exact joinMeasure_smul_preimage _ _ _ _
    (by ext ρ; simp [runValue]) (by ext ρ; simp [runValue]) hE

/-- The law of a mapped program is the run's mass on a preimage. -/
lemma lawOf_map (f : α → β) (m : BernoulliM α) (c : β) :
    lawOf (f <$> m) c = lawSet m (f ⁻¹' {c}) := by
  classical
  induction m with
  | pure a =>
    change lawOf (PFunctor.FreeM.pure (f a) : BernoulliM β) c = _
    rw [lawOf_pure, lawSet_pure]
    simp [eq_comm]
  | liftBind op k ih =>
    change lawOf (PFunctor.FreeM.liftBind op fun u ↦ f <$> k u) c = _
    rw [lawOf_liftBind, lawSet_liftBind, ih, ih]

/-- The value reported by a finished run read off a tree that reports `g` is `g`. -/
lemma result_ofTree [Inhabited α] (W V : TreeWithMeasure α) (hW : IsProbabilityMeasure W.2)
    (hd : W.1.done = true) (hWV : W = V) {g : Ω → α} (hg : ProbTree.Reports V.1 g) (ρ : Ω) :
    result (⟨@ofTree α W hW, fun X ↦ (W.1.followTape X.2.choose).get
        (followTape_isSome hd X.2.choose_spec.1)⟩ : Σ b : BoundedFootprintPsp, b.atoms → α) ρ
      = g ρ := by
  subst hWV
  obtain ⟨q, hq, hρq⟩ := exists_prefix_mem W.1 ρ
  apply Option.some_injective
  change some ((W.1.followTape _).get _) = _
  rw [Option.some_get, choose_atomOf_eq (W := W) hq hρq]
  exact hg q hq ρ hρq

/-- **The closed run.**  The run of `m` from the unit footprint has the space of the fixpoint
of `m`'s root tree, and reports `runValue m`. -/
lemma run_one_spec [Inhabited α] (m : BernoulliM α) :
    ∃ (W : TreeWithMeasure α) (hW : IsProbabilityMeasure W.2), W = fixpoint (rootTree m) ∧
      (bigStep 1 (fun _ ↦ m)).1.psp = .some ⟨⟨W.1.ms, W.2⟩, hW⟩ ∧
      ∀ ρ, result (bigStep 1 (fun _ ↦ m)) ρ = runValue m ρ := by
  rw [bigStep, dite_eq_left ProbSpace.BoundedFootprintPsp.valid_one]
  refine ⟨_, _, ?h, rfl, fun ρ ↦ result_ofTree _ _ _ fixpoint_done ?h
    (reports_fixpoint_rootTree m) ρ⟩
  rw [prunePrograms_one, toTree_one]

end ClosedRun

/-! ### Smaller spaces -/

section Order

open MeasureTheory

/-- A larger space gives a smaller one's measurable sets the same mass. -/
lemma PSpace.measure_eq_of_le {P R : PSpace Ω} (h : P ≤ R) {s : Set Ω}
    (hs : MeasurableSet[P.ms] s) : R.μ s = P.μ s := by
  obtain ⟨hms, hμ⟩ := h
  change R.μ s = P.1.μ s
  rw [hμ]
  exact (Measure.le_preserves_measure (h := hms) (hu := hs)).symm

/-- Owning a resource that satisfies an existential over any sort satisfies one of its
instances: `own_exists_elim`, for the proof-indexed existential `ownP` uses. -/
lemma own_exists_elim' {γ : Sort*} {P : γ → FProp} {b : BoundedFootprintSpace Bool} (hv : ✓b)
    (h : own b ⊢ iprop(∃ x, P x)) : ∃ x, own b ⊢ P x := by
  obtain ⟨U, hU⟩ : ∃ U : γ → UpperSet (BoundedFootprintSpace Bool), P = fun x ↦ fmk (U x) := by
    choose U hU using fun x ↦ Quotient.exists_rep (P x)
    exact ⟨U, funext fun x ↦ (hU x).symm⟩
  subst hU
  obtain ⟨q, ⟨x, hq⟩, hqb⟩ := h b hv (le_refl b)
  exact ⟨x, fun y hvy hy ↦ (Quotient.exact hq).2 y hvy (q.upper' hy hqb)⟩

/-- Owning `b` and a space gives a space below `b`. -/
lemma le_of_own_ownP {b : BoundedFootprintSpace Bool} (hv : ✓b) {P : PSpace Ω}
    (h : own b ⊢ ownP P) : ((P : PSp Ω)) ≤ (b : PSp Ω) := by
  unfold ownP at h
  obtain ⟨_, h'⟩ := own_exists_elim' hv h
  exact h' b hv (le_refl b)

/-- Owning `b` and a law of `E`: some space below `b` gives `E` that law. -/
lemma own_hasDistribution {β : Type} {b : BoundedFootprintSpace Bool} (hv : ✓b) {E : RV β}
    {μ : PMF β} (h : own b ⊢ E ~ μ) :
    ∃ P : PSpace Ω, (P : PSp Ω) ≤ (b : PSp Ω) ∧ almostMeasurable E P ∧
      @Measure.map Ω β P.ms ⊤ E P.μ = μ.toMeasureWithMs ⊤ := by
  unfold hasDistribution at h
  obtain ⟨P, hP⟩ := own_exists_elim hv h
  obtain ⟨hae, hmap⟩ := (entails_trans hP sep_elim_right) b hv (le_refl b)
  exact ⟨P, le_of_own_ownP hv (entails_trans hP sep_elim_left), hae, hmap⟩

/-- Owning `b` and a sure fact: some space below `b` gives its failures no mass. -/
lemma own_sure {b : BoundedFootprintSpace Bool} (hv : ✓b) {a : Ω → Prop}
    (h : own b ⊢ LiftPred.lift a) :
    ∃ P : PSpace Ω, (P : PSp Ω) ≤ (b : PSp Ω) ∧ P.μ {ρ | ¬a ρ} = 0 := by
  obtain ⟨P, hP⟩ := own_exists_elim hv h
  exact ⟨P, le_of_own_ownP hv (entails_trans hP sep_elim_left),
    (entails_trans hP sep_elim_right) b hv (le_refl b)⟩

end Order

/-! ### The semantic core -/

section Core

open MeasureTheory

variable {α β : Type} [Inhabited α] {m : Type → Type} [BernoulliInterpretable m]

/-- A space below a resource inside the closed run's output space sits below the run's space. -/
lemma le_run_space {t : m α} {b : BoundedFootprintSpace Bool}
    (hb : b ≤ (run t 1).1.toSpace) {W : TreeWithMeasure α} {hW : IsProbabilityMeasure W.2}
    (hpsp : (run t 1).1.psp = .some ⟨⟨W.1.ms, W.2⟩, hW⟩) {P : PSpace Ω}
    (hP : (P : PSp Ω) ≤ (b : PSp Ω)) :
    P ≤ (⟨⟨W.1.ms, W.2⟩, hW⟩ : PSpace Ω) := by
  have h : (P : PSp Ω) ≤ ((run t 1).1.psp) := le_trans hP hb
  rw [hpsp] at h
  exact WithTop.coe_le_coe.1 h

/-- **Laws are read off the run.**  If a resource inside the closed run's output space gives
`f` of the run's result the law `μ`, then `μ` is the law of `f <$> t`.  Owning the law gives a
space `P` below the run's, under which `f ∘ result` is almost everywhere a measurable function
with law `μ`.  The run's measure agrees with `P`'s on `P`'s measurable sets and null sets, so
the run gives `f ∘ result`, which is `f ∘ runValue`, the law `μ` too. -/
theorem lawOf_map_eq_of_own_hasDistribution {t : m α} {b : BoundedFootprintSpace Bool}
    (hb : b ≤ (run t 1).1.toSpace) (hv : ✓b) (f : α → β) {μ : PMF β}
    (h : own b ⊢ (f ∘ result (run t 1)) ~ μ) :
    ∀ c, lawOf (f <$> BernoulliInterpretable.interp t) c = μ c := by
  intro c
  obtain ⟨W, hW, hWeq, hpsp, hres⟩ := run_one_spec (BernoulliInterpretable.interp t)
  obtain ⟨P, hPb, hae, hmap⟩ := own_hasDistribution hv h
  have hPR := le_run_space hb hpsp hPb
  set R : PSpace Ω := ⟨⟨W.1.ms, W.2⟩, hW⟩
  set E : Ω → β := f ∘ result (run t 1)
  let _ : MeasurableSpace β := ⊤
  have hae' : @AEMeasurable Ω β ⊤ P.ms E P.μ := hae
  -- `E` agrees with a `P`-measurable function off a `P`-null set, which is `R`-null too
  have hPae : ∀ᵐ ρ ∂P.μ, E ρ = hae'.mk E ρ := hae'.ae_eq_mk
  have hRae : ∀ᵐ ρ ∂R.μ, E ρ = hae'.mk E ρ :=
    ae_iff.2 (PSpace.null_of_le hPR (ae_iff.1 hPae))
  have hset : ∀ (ms : MeasurableSpace Ω) (ν : @Measure Ω ms), (∀ᵐ ρ ∂ν, E ρ = hae'.mk E ρ) →
      ν (E ⁻¹' {c}) = ν (hae'.mk E ⁻¹' {c}) := fun _ ν hν ↦
    measure_congr (hν.mono fun ρ hρ ↦ by
      change (E ρ ∈ ({c} : Set β)) = (hae'.mk E ρ ∈ ({c} : Set β))
      rw [hρ])
  have hmk : MeasurableSet[P.ms] (hae'.mk E ⁻¹' {c}) :=
    hae'.measurable_mk (MeasurableSpace.measurableSet_top)
  calc lawOf (f <$> BernoulliInterpretable.interp t) c
      = (fixpoint (rootTree (BernoulliInterpretable.interp t))).2
          (runValue (BernoulliInterpretable.interp t) ⁻¹' (f ⁻¹' {c})) := lawOf_map _ _ _
    _ = R.μ (E ⁻¹' {c}) := by
        rw [← measure_congr_tree hWeq]
        congr 1
        ext ρ
        simp only [Set.mem_preimage, E, Function.comp_apply]
        rw [show result (run t 1) ρ = runValue (BernoulliInterpretable.interp t) ρ from hres ρ]
    _ = R.μ (hae'.mk E ⁻¹' {c}) := hset _ R.μ hRae
    _ = P.μ (hae'.mk E ⁻¹' {c}) := PSpace.measure_eq_of_le hPR hmk
    _ = P.μ (E ⁻¹' {c}) := (hset _ P.μ hPae).symm
    _ = @Measure.map Ω β P.ms ⊤ E P.μ {c} :=
        (Measure.map_apply_of_aemeasurable hae' (MeasurableSpace.measurableSet_top)).symm
    _ = μ c := by
        rw [hmap]
        exact @PMF.toMeasure_apply_singleton β ⊤ μ c (MeasurableSpace.measurableSet_top)

/-- **Sure facts are read off the run.**  If a resource inside the closed run's output space
makes `P` of the run's result sure, then the run gives no mass to values failing `P`: the
failure set is null for a space below the run's, so null for the run, and each failing value
is reported only on it. -/
theorem lawOf_eq_zero_of_own_sure {t : m α} {b : BoundedFootprintSpace Bool}
    (hb : b ≤ (run t 1).1.toSpace) (hv : ✓b) {P : α → Prop}
    (h : own b ⊢ LiftPred.lift fun ω ↦ P (result (run t 1) ω)) :
    ∀ a, ¬P a → lawOf (BernoulliInterpretable.interp t) a = 0 := by
  intro a ha
  obtain ⟨W, hW, hWeq, hpsp, hres⟩ := run_one_spec (BernoulliInterpretable.interp t)
  obtain ⟨P', hPb, hnull⟩ := own_sure hv h
  have hR := PSpace.null_of_le (le_run_space hb hpsp hPb) hnull
  change (fixpoint (rootTree (BernoulliInterpretable.interp t))).2
    (runValue (BernoulliInterpretable.interp t) ⁻¹' {a}) = 0
  rw [← measure_congr_tree hWeq]
  refine measure_mono_null (fun ρ hρ ↦ ?_) hR
  change ¬P (result (run t 1) ρ)
  rw [show result (run t 1) ρ = runValue (BernoulliInterpretable.interp t) ρ from hres ρ]
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hρ
  rwa [hρ]

end Core

/-! ### Adequacy, by postcondition -/

section Stateless

variable {α β : Type} [Inhabited α] {m : Type → Type} [BernoulliInterpretable m]

/-- An owned existential of a pure fact and an assertion gives the fact and the assertion. -/
lemma own_exists_pure_sep {γ : Type} {φ : γ → Prop} {R : γ → FProp}
    {b : BoundedFootprintSpace Bool} (hv : ✓b) (h : own b ⊢ iprop(∃ x, ⌜φ x⌝ ∗ R x)) :
    ∃ x, φ x ∧ (own b ⊢ R x) := by
  obtain ⟨x, hx⟩ := own_exists_elim hv h
  exact ⟨x, (entails_trans hx sep_elim_left) b hv (le_refl b), entails_trans hx sep_elim_right⟩

/-- **Adequacy for an existential law of a function of the result.**  If the triple gives
`f` of the result some law satisfying `φ`, then the law of `f <$> t` satisfies `φ`. -/
theorem ADEQUACY_EXISTS_MAP {t : m α} (f : α → β) {φ : PMF β → Prop}
    (h : ⊢ wp t ⦃X, ∃ μ : PMF β, ⌜φ μ⌝ ∗ (f ∘ X) ~ μ⦄) :
    ∃ μ : PMF β, φ μ ∧ ∀ c, lawOf (f <$> BernoulliInterpretable.interp t) c = μ c := by
  obtain ⟨b, hb, hv, hQ⟩ := wp_adequate h
  obtain ⟨μ, hφ, hd⟩ := own_exists_pure_sep hv hQ
  exact ⟨μ, hφ, lawOf_map_eq_of_own_hasDistribution hb hv f hd⟩

/-- **Adequacy for an existential law.**  If the triple gives the result some law satisfying
`φ`, then the program's law satisfies `φ`. -/
theorem ADEQUACY_EXISTS {t : m α} {φ : PMF α → Prop}
    (h : ⊢ wp t ⦃X, ∃ μ : PMF α, ⌜φ μ⌝ ∗ X ~ μ⦄) :
    ∃ μ : PMF α, φ μ ∧ ∀ a, lawOf (BernoulliInterpretable.interp t) a = μ a := by
  obtain ⟨μ, hφ, hlaw⟩ := ADEQUACY_EXISTS_MAP (t := t) id (φ := φ) h
  exact ⟨μ, hφ, fun a ↦ by rw [← hlaw a, id_map]⟩

/-- **Adequacy for a law.**  If the triple gives the result the law `μ`, the program's law
is `μ`. -/
theorem ADEQUACY_LAW {t : m α} {μ : PMF α} (h : ⊢ wp t ⦃X, X ~ μ⦄) :
    ∀ a, lawOf (BernoulliInterpretable.interp t) a = μ a := by
  obtain ⟨b, hb, hv, hQ⟩ := wp_adequate h
  intro a
  rw [← lawOf_map_eq_of_own_hasDistribution hb hv id hQ a, id_map]

/-- **Adequacy for a probability bound.**  If the triple gives the result some law putting
mass at most `ε` on `S`, the program puts mass at most `ε` on `S`. -/
theorem ADEQUACY_PROB {t : m α} {S : Set α} {ε : ℝ≥0∞}
    (h : ⊢ wp t ⦃X, ∃ μ : PMF α, ⌜μ.toOuterMeasure S ≤ ε⌝ ∗ X ~ μ⦄) :
    ∑' a, S.indicator (lawOf (BernoulliInterpretable.interp t)) a ≤ ε := by
  obtain ⟨μ, hμ, hlaw⟩ := ADEQUACY_EXISTS h
  rwa [show lawOf (BernoulliInterpretable.interp t) = μ from funext hlaw,
    ← PMF.toOuterMeasure_apply]

/-- **Adequacy for a sure fact.**  If the triple makes `P` of the result sure, the program
gives no mass to values failing `P`. -/
theorem ADEQUACY_SURE {t : m α} {P : α → Prop}
    (h : ⊢ wp t fun X ↦ LiftPred.lift fun ω ↦ P (X ω)) :
    ∀ a, ¬P a → lawOf (BernoulliInterpretable.interp t) a = 0 := by
  obtain ⟨b, hb, hv, hQ⟩ := wp_adequate h
  exact lawOf_eq_zero_of_own_sure hb hv hQ

end Stateless

/-! ### Adequacy for stateful programs

`wpSt s t Q` is `wp` of the interpretation of `t` from state `s`, a `BernoulliM` program
(`Proofs.wpSt_eq_wp`), so each stateful theorem is the stateless one for that program. -/

section Stateful

variable {α β : Type} [Inhabited α] {m : Type → Type}
  [inst : BernoulliInterpretableState m] [Inhabited inst.st] {s : inst.st}

theorem ADEQUACY_ST_EXISTS_MAP {t : m α} (f : α × inst.st → β) {φ : PMF β → Prop}
    (h : ⊢ wpSt s t ⦃X, ∃ μ : PMF β, ⌜φ μ⌝ ∗ (f ∘ X) ~ μ⦄) :
    ∃ μ : PMF β, φ μ ∧
      ∀ c, lawOf (f <$> BernoulliInterpretableState.interp t s) c = μ c :=
  ADEQUACY_EXISTS_MAP (m := BernoulliM) f h

theorem ADEQUACY_ST_LAW {t : m α} {μ : PMF (α × inst.st)} (h : ⊢ wpSt s t ⦃X, X ~ μ⦄) :
    ∀ v, lawOf (BernoulliInterpretableState.interp t s) v = μ v :=
  ADEQUACY_LAW (m := BernoulliM) h

theorem ADEQUACY_ST_PROB {t : m α} {S : Set (α × inst.st)} {ε : ℝ≥0∞}
    (h : ⊢ wpSt s t ⦃X, ∃ μ : PMF (α × inst.st), ⌜μ.toOuterMeasure S ≤ ε⌝ ∗ X ~ μ⦄) :
    ∑' v, S.indicator (lawOf (BernoulliInterpretableState.interp t s)) v ≤ ε :=
  ADEQUACY_PROB (m := BernoulliM) h

/-- **Adequacy for a bound on a won bit.**  The shape of a security game's triple: the bit the
game reports has some law putting mass at most `ε` on `true`.  The actual run then reports
`true` with probability at most `ε`. -/
theorem ADEQUACY_ST_WIN {t : m Bool} {ε : ℝ≥0∞}
    (h : ⊢ wpSt s t ⦃X, ∃ μ : PMF Bool, ⌜μ (true : Bool) ≤ ε⌝ ∗ (Prod.fst ∘ X) ~ μ⦄) :
    lawOf (Prod.fst <$> BernoulliInterpretableState.interp t s) true ≤ ε := by
  obtain ⟨μ, hμ, hlaw⟩ := ADEQUACY_ST_EXISTS_MAP Prod.fst h
  rwa [hlaw]

end Stateful

end

end Foxglove
