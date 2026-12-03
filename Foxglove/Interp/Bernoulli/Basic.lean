module

public import Foxglove.Algebra.MeasureOnSpace
import Foxglove.Algebra.OURA
public import Cslib.Foundations.Data.PFunctor.Free
public import Foxglove.Basic
import Init.Data.Rat.Basic

public section

namespace Foxglove

namespace Interp

open ProbSpace MeasureTheory unitInterval ENNReal NNReal Classical

inductive BernoulliOps
| Flip : I → BernoulliOps

/-- Reducible so that `BernoulliPFunctor.A` and `BernoulliPFunctor.B a` unfold to
`BernoulliOps` and `Bool` without delta: `rw` checks motives at `instances` transparency, and
would otherwise reject terms that mix the two spellings. -/
@[reducible, expose]
def BernoulliPFunctor : PFunctor where
  A := BernoulliOps
  B _ := Bool

abbrev BernoulliM := PFunctor.FreeM BernoulliPFunctor

class BernoulliInterpretable (m : Type → Type) where
  interp {α : Type} : m α → BernoulliM α

class BernoulliInterpretableState (m : Type → Type) where
  st : Type
  interp {α : Type} : m α → StateT st BernoulliM α

/-- `BernoulliM` is its own interpretation. -/
instance : BernoulliInterpretable BernoulliM where
  interp := id

@[simp]
lemma interp_bernoulliM {α : Type} (m : BernoulliM α) :
    BernoulliInterpretable.interp m = m := rfl

/-- An interpretation that is a monad morphism.  Without these laws `interp (pure x)` and
`interp (t >>= f)` are unconstrained, so `run (pure x)` need have nothing to do with
returning `x`, and `run (t >>= f)` need have nothing to do with running `t` and then `f` --
and no `wp` rule for `pure` or `>>=` can hold. -/
class LawfulBernoulliInterpretable (m : Type → Type) [Monad m] extends
    BernoulliInterpretable m where
  interp_pure {α : Type} (a : α) :
    BernoulliInterpretable.interp (pure a : m α) = PFunctor.FreeM.pure a
  interp_bind {α β : Type} (t : m α) (f : α → m β) :
    BernoulliInterpretable.interp (t >>= f)
      = BernoulliInterpretable.interp t >>= fun a ↦ BernoulliInterpretable.interp (f a)

class LawfulBernoulliInterpretableState (m : Type → Type) [Monad m] extends
    BernoulliInterpretableState m where
  interp_pure {α : Type} (a : α) :
    BernoulliInterpretableState.interp (pure a : m α) = StateT.lift (PFunctor.FreeM.pure a)
  interp_bind {α β : Type} (t : m α) (f : α → m β) :
    BernoulliInterpretableState.interp (t >>= f)
      = BernoulliInterpretableState.interp t >>= fun a ↦ BernoulliInterpretableState.interp (f a)

/-- `BernoulliM` interprets itself, and does so lawfully. -/
instance : LawfulBernoulliInterpretable BernoulliM where
  interp_pure _ := rfl
  interp_bind _ _ := rfl

instance {m : Type → Type} [BernoulliInterpretable m] : BernoulliInterpretableState m where
  st := Unit
  interp prog := StateT.lift (BernoulliInterpretable.interp prog)

instance {m : Type → Type} [Monad m] [LawfulBernoulliInterpretable m] :
    LawfulBernoulliInterpretableState m where
  interp_pure a := by
    show StateT.lift (BernoulliInterpretable.interp (pure a : m _)) = _
    rw [LawfulBernoulliInterpretable.interp_pure]
  interp_bind t f := by
    show StateT.lift (BernoulliInterpretable.interp (t >>= f))
      = StateT.lift (BernoulliInterpretable.interp t) >>=
          fun a ↦ StateT.lift (BernoulliInterpretable.interp (f a))
    rw [LawfulBernoulliInterpretable.interp_bind]
    ext s
    simp [StateT.run_lift, StateT.run_bind]

instance {m : Type → Type} [BernoulliInterpretable m] :
    Inhabited (BernoulliInterpretableState.st m) := inferInstanceAs (Inhabited Unit)

/-- Run a computation on the first component of a product state. -/
def liftFst {σ₁ σ₂ α : Type} (t : StateT σ₁ BernoulliM α) : StateT (σ₁ × σ₂) BernoulliM α :=
  fun s ↦ (fun p ↦ (p.1, (p.2, s.2))) <$> t s.1

/-- Run a computation on the second component of a product state. -/
def liftSnd {σ₁ σ₂ α : Type} (t : StateT σ₂ BernoulliM α) : StateT (σ₁ × σ₂) BernoulliM α :=
  fun s ↦ (fun p ↦ (p.1, (s.1, p.2))) <$> t s.2

def flip (r : I) : BernoulliM Bool :=
  PFunctor.FreeM.liftBind (BernoulliOps.Flip r) PFunctor.FreeM.pure

lemma flip_def (r : I) :
    flip r = PFunctor.FreeM.liftBind (BernoulliOps.Flip r) PFunctor.FreeM.pure := by
  rfl


/-- The `ℝ≥0` value of a point of the unit interval is at most `1`. -/
lemma toNNReal_le_one (r : I) : unitInterval.toNNReal r ≤ 1 :=
  NNReal.coe_le_coe.mp
    (show ((unitInterval.toNNReal r : NNReal) : ℝ) ≤ ((1 : NNReal) : ℝ) by simpa using r.2.2)

/-- An unbiased coin. -/
def half : I := ⟨0.5, by simp; apply And.intro <;> linarith⟩

lemma half_coe : (half : ℝ) = 0.5 := by
  rfl

def consFlip (b : Bool) (ω : Ω) : Ω := fun n => if n = 0 then b else ω (n - 1)

@[simp]
lemma consFlip_zero (b : Bool) (ω : Ω) : consFlip b ω 0 = b := by rfl

@[simp]
lemma consFlip_succ (b : Bool) (ω : Ω) (n : ℕ) : consFlip b ω (n + 1) = ω n := by rfl

def tailFlip (ω : Ω) : Ω := fun n => ω (n + 1)

@[simp]
lemma shift_consFlip (b : Bool) (ω : Ω) : tailFlip (consFlip b ω) = ω := by rfl

inductive ProbTree (α : Type) where
  | leaf (m : BernoulliM α)
  | node (l r : ProbTree α)

/-
Honestly, abbrevs just for my own sanity.
-/
abbrev BoolSeq := List Bool

abbrev Event := Set Ω

namespace ProbTree

section

variable {α : Type}

/--
`{[true], [false]}`
`{[true, true], [true, false], [false, true], [false, false]}`
...
-/
def prefixes (tree : ProbTree α) : Finset BoolSeq :=
  match tree with
  | .leaf _ => {[]}
  | .node l r =>
    l.prefixes.map ⟨(true :: ·), List.cons_injective⟩ ∪
    r.prefixes.map ⟨(false :: ·), List.cons_injective⟩

def prefixEqEvent (tape : BoolSeq) : Event := {ω | ∀ (i : Fin tape.length), ω i = tape[i]}

def events (tree : ProbTree α) : Set Event := prefixEqEvent '' {tape | tape ∈ tree.prefixes}

def split (tree : ProbTree α) : ProbTree α :=
  match tree with
  | .leaf m =>
    match m with
    | .pure _ => tree
    | .liftBind _ cont => .node (.leaf (cont true)) (.leaf (cont false))
  | .node l r => .node l.split r.split

@[instance_reducible]
def ms {α : Type} (tree : ProbTree α) : MeasurableSpace Ω := MeasurableSpace.generateFrom tree.events

/-- The empty prefix constrains nothing. -/
@[simp]
lemma prefixEqEvent_nil : prefixEqEvent [] = (Set.univ : Event) :=
  Set.eq_univ_of_forall fun _ i => i.elim0

/-- A leaf has only the empty prefix, so its only event is `Set.univ`. -/
@[simp]
lemma events_leaf (m : BernoulliM α) : (ProbTree.leaf m).events = {Set.univ} := by
  simp [events, prefixes]

/-- A leaf has not read the tape yet, so it carries the trivial σ-algebra `⊥`: the only
measurable sets are `∅` and `Set.univ`. -/
@[simp]
lemma ms_leaf (m : BernoulliM α) : (ProbTree.leaf m).ms = ⊥ := by
  rw [ms, events_leaf, MeasurableSpace.generateFrom_singleton_univ]

/-! ### The measure after one flip

Splitting the leaf `liftBind (Flip p) c` into `node (leaf (c true)) (leaf (c false))`
refines the trivial σ-algebra of `ms_leaf` into the one generated by the two halves "the
first flip came up `true`" and "… `false`".  Those two events are atoms — nothing in the
tree separates tapes that agree on their first bit — so a measure on the split tree is
exactly a choice of their masses, and `flipMeasure` makes that choice `p` and `1 - p`. -/

/-- `prefixEqEvent [b]` really is the event "the first flip came up `b`": it constrains
`ω 0` and nothing else. -/
@[simp]
lemma mem_prefixEqEvent_singleton (ω : Ω) (b : Bool) :
    ω ∈ prefixEqEvent [b] ↔ ω 0 = b := by
  simp [prefixEqEvent]

lemma mem_prefixEqEvent_cons (b : Bool) (p : BoolSeq) (ρ : Ω) :
    ρ ∈ prefixEqEvent (b :: p) ↔ ρ 0 = b ∧ (fun n ↦ ρ (n + 1)) ∈ prefixEqEvent p := by
  simp [prefixEqEvent, Fin.forall_fin_succ]

/-- Every tape follows some root-to-leaf path. -/
lemma exists_prefix_mem (tree : ProbTree α) (ρ : Ω) :
    ∃ p ∈ tree.prefixes, ρ ∈ prefixEqEvent p := by
  induction tree generalizing ρ with
  | leaf m => exact ⟨[], by simp [prefixes], fun i ↦ i.elim0⟩
  | node l r ihl ihr =>
    cases h : ρ 0
    · obtain ⟨q, hq, hρ⟩ := ihr fun n ↦ ρ (n + 1)
      exact ⟨false :: q, by simp [prefixes, hq], (mem_prefixEqEvent_cons ..).mpr ⟨h, hρ⟩⟩
    · obtain ⟨q, hq, hρ⟩ := ihl fun n ↦ ρ (n + 1)
      exact ⟨true :: q, by simp [prefixes, hq], (mem_prefixEqEvent_cons ..).mpr ⟨h, hρ⟩⟩

/-- Every root-to-leaf prefix of a tree gives a measurable set in its σ-algebra: the events
are its generators. -/
lemma measurableSet_prefixEqEvent {tree : ProbTree α} {p : BoolSeq} (hp : p ∈ tree.prefixes) :
    MeasurableSet[tree.ms] (prefixEqEvent p) :=
  MeasurableSpace.measurableSet_generateFrom ⟨p, hp, rfl⟩

/-- A path of the `b`-subtree, prefixed by `b`, is a path of the node. -/
lemma mem_prefixes_node {l r : ProbTree α} (b : Bool) {p : BoolSeq}
    (hp : p ∈ (if b then l else r).prefixes) : b :: p ∈ (ProbTree.node l r).prefixes := by
  simp only [prefixes, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
  cases b
  · exact Or.inr ⟨p, by simpa using hp, rfl⟩
  · exact Or.inl ⟨p, by simpa using hp, rfl⟩

/-- `prefixEqEvent [b]` is the union of the events of the subtree's prefixes: every tape
starting with `b` follows one of the subtree's root-to-leaf paths. -/
lemma prefixEqEvent_singleton_eq_biUnion (tree : ProbTree α) (b : Bool) :
    prefixEqEvent [b] = ⋃ p ∈ tree.prefixes, prefixEqEvent (b :: p) := by
  ext ρ
  simp only [Set.mem_iUnion, mem_prefixEqEvent_cons, prefixEqEvent_nil, Set.mem_univ, and_true,
    exists_prop]
  refine ⟨fun h ↦ ?_, fun ⟨_, _, h, _⟩ ↦ h⟩
  obtain ⟨p, hp, hρ⟩ := exists_prefix_mem tree (fun n ↦ ρ (n + 1))
  exact ⟨p, hp, h, hρ⟩

/-- A node has read its first flip, so each of its two halves is measurable. -/
lemma measurableSet_prefixEqEvent_singleton {l r : ProbTree α} (b : Bool) :
    MeasurableSet[(ProbTree.node l r).ms] (prefixEqEvent [b]) := by
  cases b
  · rw [prefixEqEvent_singleton_eq_biUnion r false]
    exact Finset.measurableSet_biUnion _ fun p hp ↦
      measurableSet_prefixEqEvent (mem_prefixes_node false (by simpa using hp))
  · rw [prefixEqEvent_singleton_eq_biUnion l true]
    exact Finset.measurableSet_biUnion _ fun p hp ↦
      measurableSet_prefixEqEvent (mem_prefixes_node true (by simpa using hp))

/-- The two halves of a node partition the tapes, so their masses add up to the total. -/
lemma measure_prefixEqEvent_add {l r : ProbTree α} (μ : Measure[(ProbTree.node l r).ms] Ω) :
    μ (prefixEqEvent [true]) + μ (prefixEqEvent [false]) = μ Set.univ := by
  rw [show prefixEqEvent ([false] : BoolSeq) = (prefixEqEvent ([true] : BoolSeq))ᶜ by
    ext ρ; simp [mem_prefixEqEvent_singleton]]
  exact measure_add_measure_compl (measurableSet_prefixEqEvent_singleton true)

/-- The two events of a split leaf: the tapes starting with `true`, resp. with `false`. -/
@[simp]
lemma events_node_leaf (ml mr : BernoulliM α) :
    (ProbTree.node (.leaf ml) (.leaf mr)).events
      = {prefixEqEvent [true], prefixEqEvent [false]} := by
  simp only [events, prefixes]
  simp only [Finset.map_singleton, Function.Embedding.coeFn_mk, Finset.mem_union,
    Finset.mem_singleton]
  exact Set.image_pair ..

noncomputable def flipMeasure (m : MeasurableSpace Ω) (p : I) : Measure[m] Ω :=
  ((toNNReal p) • Measure.dirac (fun _ ↦ true))
    + (1 - (toNNReal p)) • Measure.dirac (fun _ ↦ false)

lemma flipMeasure_apply {m : MeasurableSpace Ω} (p : I) {E : Set Ω} (hE : MeasurableSet[m] E) :
    flipMeasure m p E
      = (if (fun _ ↦ true) ∈ E then (toNNReal p : ℝ≥0∞) else 0)
        + (if (fun _ ↦ false) ∈ E then 1 - (toNNReal p : ℝ≥0∞) else 0) := by
  rw [flipMeasure, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hE]
  simp [Set.indicator_apply]

instance flipMeasure_isProbabilityMeasure {m : MeasurableSpace Ω} {p : I} :
    IsProbabilityMeasure (flipMeasure m p) where
  measure_univ := by
    rw [flipMeasure_apply p (@MeasurableSet.univ Ω m)]
    simp only [Set.mem_univ, ite_true]
    exact add_tsub_cancel_of_le (by exact_mod_cast toNNReal_le_one p)

def descend (b : Bool) (ω : Ω) : Ω := if ω 0 = b then tailFlip ω else fun _ ↦ b

/-- Descending into the `b` branch is measurable from the node into the `b`-subtree.  On the
tapes starting with `b` it is the shift, so the preimage of the subtree's event for `p` is the
node's event for `b :: p`; the remaining tapes all go to the constant tape `b`, which
contributes the other half `prefixEqEvent [!b]` exactly when that tape lies in the event. -/
lemma measurable_descend {l r : ProbTree α} (b : Bool) :
    Measurable[(ProbTree.node l r).ms, (if b then l else r).ms] (descend b) := by
  refine @measurable_generateFrom Ω Ω (ProbTree.node l r).ms _ _ ?_
  rintro _ ⟨p, hp, rfl⟩
  have hb : b :: p ∈ (ProbTree.node l r).prefixes := mem_prefixes_node b hp
  by_cases hc : (fun _ ↦ b) ∈ prefixEqEvent p
  · rw [show descend b ⁻¹' prefixEqEvent p = prefixEqEvent (b :: p) ∪ prefixEqEvent [!b] by
      ext ρ
      by_cases h : ρ 0 = b
      · simp only [Set.mem_preimage, descend, h, mem_prefixEqEvent_cons, Set.mem_union,
          Bool.eq_not_iff, ne_eq, not_true_eq_false, false_and, or_false, true_and]
        rfl
      · simp [Set.mem_preimage, descend, h, hc, mem_prefixEqEvent_cons, Bool.eq_not_iff]]
    exact (measurableSet_prefixEqEvent hb).union (measurableSet_prefixEqEvent_singleton _)
  · rw [show descend b ⁻¹' prefixEqEvent p = prefixEqEvent (b :: p) by
      ext ρ
      by_cases h : ρ 0 = b
      · simp only [Set.mem_preimage, descend, h, mem_prefixEqEvent_cons, true_and]
        rfl
      · simp [Set.mem_preimage, descend, h, hc, mem_prefixEqEvent_cons]]
    exact measurableSet_prefixEqEvent hb

/-- Pushing a measure forward along a measurable map keeps its total mass. -/
lemma map!_univ {m₁ m₂ : MeasurableSpace Ω} {f : Ω → Ω} (hf : Measurable[m₁, m₂] f)
    (ν : Measure[m₁] Ω) : (Measure.map! m₁ m₂ f ν) Set.univ = ν Set.univ := by
  rw [show Measure.map! m₁ m₂ f ν = @Measure.map Ω Ω m₁ m₂ f ν from rfl,
    @Measure.map_apply Ω Ω m₁ m₂ ν f hf Set.univ (@MeasurableSet.univ Ω m₂), Set.preimage_univ]

noncomputable def branchMeasure (b : Bool) {l r : ProbTree α}
    (μ : Measure[(ProbTree.node l r).ms] Ω) : Measure[(if b then l else r).ms] Ω :=
  Measure.map! (ProbTree.node l r).ms (if b then l else r).ms (descend b)
    (μ.restrict (prefixEqEvent [b]))

/-- Descending into the `b` branch keeps exactly the mass of the tapes starting with `b`. -/
lemma branchMeasure_univ {l r : ProbTree α} (b : Bool)
    (μ : Measure[(ProbTree.node l r).ms] Ω) :
    branchMeasure b μ Set.univ = μ (prefixEqEvent [b]) := by
  rw [branchMeasure, map!_univ (measurable_descend b), Measure.restrict_apply_univ]

/-- Prepending the bit `b` is measurable from the `b`-subtree into the node: the preimage of
the node's event for `b :: p` is the subtree's event for `p`, and the events of the other
branch pull back to `∅`. -/
lemma measurable_consFlip {l r : ProbTree α} (b : Bool) :
    Measurable[(if b then l else r).ms, (ProbTree.node l r).ms] (consFlip b) := by
  refine @measurable_generateFrom Ω Ω (if b then l else r).ms _ _ ?_
  rintro _ ⟨q, hq, rfl⟩
  simp only [Set.mem_ofPred_eq, prefixes, Finset.mem_union, Finset.mem_map,
    Function.Embedding.coeFn_mk] at hq
  rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> cases b
  · rw [show consFlip false ⁻¹' prefixEqEvent (true :: p) = ∅ by
      ext ρ; simp [mem_prefixEqEvent_cons]]
    exact MeasurableSpace.measurableSet_empty _
  · rw [show consFlip true ⁻¹' prefixEqEvent (true :: p) = prefixEqEvent p by
      ext ρ; simp [mem_prefixEqEvent_cons]]
    exact measurableSet_prefixEqEvent (by simpa using hp)
  · rw [show consFlip false ⁻¹' prefixEqEvent (false :: p) = prefixEqEvent p by
      ext ρ; simp [mem_prefixEqEvent_cons]]
    exact measurableSet_prefixEqEvent (by simpa using hp)
  · rw [show consFlip true ⁻¹' prefixEqEvent (false :: p) = ∅ by
      ext ρ; simp [mem_prefixEqEvent_cons]]
    exact MeasurableSpace.measurableSet_empty _

noncomputable def joinMeasure {l r : ProbTree α}
    (μₗ : Measure[l.ms] Ω) (μᵣ : Measure[r.ms] Ω) : Measure[(ProbTree.node l r).ms] Ω :=
  Measure.map! l.ms (ProbTree.node l r).ms (consFlip true) μₗ
    + Measure.map! r.ms (ProbTree.node l r).ms (consFlip false) μᵣ

/-- Joining adds the masses of the two branches. -/
lemma joinMeasure_univ {l r : ProbTree α} (μₗ : Measure[l.ms] Ω) (μᵣ : Measure[r.ms] Ω) :
    joinMeasure μₗ μᵣ Set.univ = μₗ Set.univ + μᵣ Set.univ := by
  rw [joinMeasure, add_apply, map!_univ (measurable_consFlip (l := l) (r := r) true),
    map!_univ (measurable_consFlip (l := l) (r := r) false)]

abbrev TreeWithMeasure (α : Type) := Σ tree : ProbTree α, Measure[tree.ms] Ω

noncomputable def step' (path : BoolSeq) (tree : TreeWithMeasure α) : TreeWithMeasure α :=
  match tree with
  | ⟨.leaf m, μ⟩ =>
    match m with
    | .pure _ => Sigma.mk (.leaf m) μ
    | .liftBind a c =>
      let tree' : ProbTree α := .node (.leaf (c true)) (.leaf (c false))
      let μ' : Measure[tree'.ms] Ω := μ Set.univ • flipMeasure tree'.ms a.1
      Sigma.mk tree' μ'
  | ⟨.node l r, μ⟩ =>
    let μₗ : Measure[l.ms] Ω := branchMeasure true μ
    let μᵣ : Measure[r.ms] Ω := branchMeasure false μ
    let ⟨l', μₗ'⟩ := step' (path ++ [true]) ⟨l, μₗ⟩
    let ⟨r', μᵣ'⟩ := step' (path ++ [false]) ⟨r, μᵣ⟩
    let t' := ProbTree.node l' r'
    let μ' : Measure[t'.ms] Ω := joinMeasure μₗ' μᵣ'
    Sigma.mk (ProbTree.node l' r') μ'

noncomputable def step (tree : TreeWithMeasure α) : TreeWithMeasure α :=
  step' [] tree

/-- On trees, `step'` is just `split`; it only adds the measure. -/
lemma step'_fst {path : BoolSeq} {tree : TreeWithMeasure α} :
    (step' path tree).1 = tree.1.split := by
  obtain ⟨tree, μ⟩ := tree
  induction tree generalizing path with
  | leaf m =>
    cases m with
    | pure a => simp only [step', split]
    | liftBind a c => simp only [step', split]
  | node l r ihl ihr =>
    have hl := @ihl (path ++ [true]) (branchMeasure true μ)
    have hr := @ihr (path ++ [false]) (branchMeasure false μ)
    simp only [step', split]
    revert hl hr
    generalize step' (path ++ [true]) ⟨l, branchMeasure true μ⟩ = sl
    generalize step' (path ++ [false]) ⟨r, branchMeasure false μ⟩ = sr
    obtain ⟨l', μl'⟩ := sl
    obtain ⟨r', μr'⟩ := sr
    rintro (rfl : l' = l.split) (rfl : r' = r.split)
    rfl

lemma step_fst {tree : TreeWithMeasure α} : (step tree).1 = tree.1.split :=
  step'_fst

/-- `step'` only redistributes mass: a leaf keeps its own, a flip splits it between the two
new branches, and a node hands each branch the mass of its half and adds the two back up. -/
lemma step'_univ {path : BoolSeq} {tree : TreeWithMeasure α} :
    (step' path tree).2 Set.univ = tree.2 Set.univ := by
  obtain ⟨tree, μ⟩ := tree
  induction tree generalizing path with
  | leaf m =>
    cases m with
    | pure a => rw [step']
    | liftBind a c =>
      rw [step']
      show (μ Set.univ • flipMeasure _ a.1) Set.univ = μ Set.univ
      rw [smul_apply, smul_eq_mul]
      simp
  | node l r ihl ihr =>
    have hl := @ihl (path ++ [true]) (branchMeasure true μ)
    have hr := @ihr (path ++ [false]) (branchMeasure false μ)
    rw [step']
    revert hl hr
    generalize step' (path ++ [true]) ⟨l, branchMeasure true μ⟩ = sl
    generalize step' (path ++ [false]) ⟨r, branchMeasure false μ⟩ = sr
    obtain ⟨l', μl'⟩ := sl
    obtain ⟨r', μr'⟩ := sr
    intro hl hr
    show joinMeasure μl' μr' Set.univ = μ Set.univ
    rw [joinMeasure_univ, hl, hr, branchMeasure_univ, branchMeasure_univ,
      measure_prefixEqEvent_add]

lemma step_univ (tree : TreeWithMeasure α) :
    (step tree).2 Set.univ = tree.2 Set.univ :=
  step'_univ

@[instance_reducible]
def msAfterSplit {α : Type} (tree : ProbTree α) : MeasurableSpace Ω := tree.split.ms

end

public
def done {α : Type} (tree : ProbTree α) : Bool :=
  match tree with
  | .leaf m =>
    match m with
    | .pure _ => true
    | .liftBind .. => false
  | .node l r => done l && done r

public
def leafDepth {α : Type} (m : BernoulliM α) : ℕ :=
  match m with
  | .pure _ => 0
  | .liftBind _ c => 1 + max (leafDepth (c true)) (leafDepth (c false))

public
def depth {α : Type} (tree : ProbTree α) : ℕ :=
  match tree with
  | .leaf m   => leafDepth m
  | .node l r => max l.depth r.depth

/-! ### Termination of `fixpoint`

`split` peels one layer of flips off every leaf, so it strictly decreases `depth` unless
the tree is already `done` — and a `done` tree has depth `0`. -/

/-- A finished tree has nothing left to split. -/
lemma depth_eq_zero_of_done {α : Type} {tree : ProbTree α} (h : tree.done = true) : tree.depth = 0 := by
  induction tree with
  | leaf m =>
      cases m with
      | pure a => rfl
      | liftBind op cont => simp [done] at h
  | node l r ihl ihr =>
      rw [done] at h
      simp only [Bool.and_eq_true] at h
      simp [depth, ihl h.1, ihr h.2]

/-- `split` never deepens a tree. -/
lemma depth_split_le {α : Type} (tree : ProbTree α) : tree.split.depth ≤ tree.depth := by
  induction tree with
  | leaf m =>
      cases m with
      | pure a => exact le_rfl
      | liftBind op cont => simp only [split, depth, leafDepth]; omega
  | node l r ihl ihr => simp only [split, depth]; omega

/-- As long as there is a flip left somewhere, `split` strictly decreases the depth. -/
lemma depth_split_lt {α : Type} (tree : ProbTree α) (h : tree.done = false) :
    tree.split.depth < tree.depth := by
  induction tree with
  | leaf m =>
      cases m with
      | pure a => simp [done] at h
      | liftBind op cont => simp only [split, depth, leafDepth]; omega
  | node l r ihl ihr =>
      have hl := depth_split_le l
      have hr := depth_split_le r
      rw [done] at h
      simp only [split, depth]
      cases hdl : l.done with
      | false =>
          have h₁ := ihl hdl
          cases hdr : r.done with
          | false => have h₂ := ihr hdr; omega
          | true => have h₂ := depth_eq_zero_of_done hdr; omega
      | true =>
          have hdr : r.done = false := by rw [hdl, Bool.true_and] at h; exact h
          have h₁ := ihr hdr
          have h₂ := depth_eq_zero_of_done hdl
          omega

public section

/-- A round of `step` is again a probability measure: by `step_univ` it has the same total
mass as the measure it started from. -/
instance {α : Type} {tree : TreeWithMeasure α} [IsProbabilityMeasure tree.2] :
  IsProbabilityMeasure (step tree).2 :=
  ⟨(step_univ tree).trans measure_univ⟩

noncomputable def fixpoint {α : Type} (tree : TreeWithMeasure α) : TreeWithMeasure α :=
  if done tree.1
  then tree
  else fixpoint (step tree)
  termination_by tree.1.depth
  decreasing_by
    rename_i h
    simp only [Bool.not_eq_true] at h
    rw [step_fst]
    exact depth_split_lt tree.1 h

instance {α : Type} {tree : TreeWithMeasure α} [IsProbabilityMeasure tree.2] :
  IsProbabilityMeasure (fixpoint tree).2 := by
  -- each round is a `step`, which preserves probability measures
  rename_i hμ
  revert hμ
  induction tree using fixpoint.induct with
  | case1 t hdone =>
    intro hμ
    -- `fixpoint t`'s measure has a type depending on `fixpoint t`, so rewrite it as a whole
    have e : fixpoint t = t := by rw [fixpoint]; simp [hdone]
    rw [e]
    exact hμ
  | case2 t hdone ih =>
    intro hμ
    have e : fixpoint t = fixpoint (step t) := by rw [fixpoint]; simp [hdone]
    rw [e]
    exact ih

/-- `fixpoint` only stops once every leaf is a `pure`. -/
lemma fixpoint_done {α : Type} {t : TreeWithMeasure α} : (fixpoint t).1.done = true := by
  induction t using fixpoint.induct with
  | case1 t hdone => rw [fixpoint]; simp [hdone]
  | case2 t hdone ih => rw [fixpoint]; simp [hdone, ih]

/-- The footprints over coin tapes: `ProbSpace.BoundedFootprintPsp` at `α := Bool`. -/
abbrev BoundedFootprintPsp := ProbSpace.BoundedFootprintPsp Bool

end

section scratch

end scratch

/-! ### Prefixes of a tree, for `ofTree` -/

public section

variable {α : Type}

/-- Two prefixes of the same tape are comparable. -/
lemma prefix_or_prefix_of_mem {p q : BoolSeq} {ρ : Ω}
    (hp : ρ ∈ prefixEqEvent p) (hq : ρ ∈ prefixEqEvent q) : p <+: q ∨ q <+: p := by
  have key : ∀ {p q : BoolSeq}, ρ ∈ prefixEqEvent p → ρ ∈ prefixEqEvent q →
      p.length ≤ q.length → p <+: q := by
    intro p q hp hq hle
    refine List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_)
    rw [List.getElem_take]
    exact (hp ⟨i, h₁⟩).symm.trans (hq ⟨i, by omega⟩)
  rcases le_total p.length q.length with h | h
  · exact .inl (key hp hq h)
  · exact .inr (key hq hp h)

/-- The root-to-leaf paths of a tree are prefix-free. -/
lemma prefixFree (tree : ProbTree α) {p q : BoolSeq}
    (hp : p ∈ tree.prefixes) (hq : q ∈ tree.prefixes) (hpq : p <+: q) : p = q := by
  induction tree generalizing p q with
  | leaf m => simp only [prefixes, Finset.mem_singleton] at hp hq; rw [hp, hq]
  | node l r ihl ihr =>
    simp only [prefixes, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hp hq
    rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
      simp only [List.cons_prefix_cons, true_and, Bool.true_eq_false, Bool.false_eq_true,
        false_and] at hpq
    · rw [ihl ha hb hpq]
    · rw [ihr ha hb hpq]

end

namespace BoundedFootprintPsp

@[expose]
public
noncomputable def toTree {α : Type}
  (bfpsp : BoundedFootprintPsp)
  (programs : bfpsp.atoms → BernoulliM α) : ProbTree α :=
  go []
where
  go (path : BoolSeq) : ProbTree α :=
  if leafy : ∃ X : bfpsp.atoms, bfpsp.prefixes X <+: path then
    .leaf (programs leafy.choose)
  else
    -- `complete` will be needed to reach the base case
    .node (go (path ++ [true])) (go (path ++ [false]))
  termination_by (⨆ X : bfpsp.atoms, bfpsp.boundmap X) - path.length
  decreasing_by
    all_goals
      -- the atom containing the tape through `path` has a prefix comparable with `path`, and
      -- (by `leafy`) not a prefix of it, so strictly longer
      obtain ⟨S, hS, hρ⟩ := bfpsp.complete (fun n ↦ path.getD n false)
      let X : bfpsp.atoms := ⟨S, hS⟩
      have hlt : path.length < (bfpsp.prefixes X).length := by
        by_contra hle
        rw [not_lt] at hle
        refine leafy ⟨X, List.prefix_iff_eq_take.mpr
          (List.ext_getElem (by simp; omega) fun i h₁ h₂ ↦ ?_)⟩
        have h := bfpsp.agreeOnPrefix X _ hρ ⟨i, h₁⟩
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : i < path.length), Option.getD_some] at h
        rw [List.getElem_take]
        exact h.symm
      have hle : (bfpsp.prefixes X).length ≤ ⨆ X : bfpsp.atoms, bfpsp.boundmap X := by
        rw [← bfpsp.boundmap_apply X]
        exact le_ciSup bfpsp.bddAbove_boundmap X
      simp only [List.length_append, List.length_singleton]
      omega

/-- Every atom is exactly the event of its prefix: any tape starting with the prefix lies in
some atom (`complete`), whose prefix is comparable with this one, so by `pathInTreeValid` it is
this atom. -/
lemma atom_eq_prefixEqEvent (bfpsp : BoundedFootprintPsp) (X : bfpsp.atoms) :
    X.1 = prefixEqEvent (bfpsp.prefixes X) := by
  ext ρ
  refine ⟨fun h ↦ bfpsp.agreeOnPrefix X ρ h, fun h ↦ ?_⟩
  obtain ⟨Y, hY, hρY⟩ := bfpsp.complete ρ
  let Y' : bfpsp.atoms := ⟨Y, hY⟩
  have hρY' : ρ ∈ prefixEqEvent (bfpsp.prefixes Y') := bfpsp.agreeOnPrefix Y' ρ hρY
  by_cases hXY : Y' = X
  · subst hXY
    exact hρY
  · rcases prefix_or_prefix_of_mem hρY' h with h' | h'
    · exact absurd h' (bfpsp.pathInTreeValid Y' X hXY)
    · exact absurd h' (bfpsp.pathInTreeValid X Y' (Ne.symm hXY))

/-- Started at a `path` that extends no atom's prefix except possibly as `path` itself, `toTree.go`
puts a leaf only at the full prefix of some atom. -/
lemma toTree_go_prefixes {α : Type} (bfpsp : BoundedFootprintPsp)
    (programs : bfpsp.atoms → BernoulliM α) (path : BoolSeq)
    (hpath : ∀ X : bfpsp.atoms, bfpsp.prefixes X <+: path → bfpsp.prefixes X = path)
    {q : BoolSeq} (hq : q ∈ (toTree.go bfpsp programs path).prefixes) :
    ∃ X : bfpsp.atoms, bfpsp.prefixes X = path ++ q := by
  induction path using toTree.go.induct bfpsp generalizing q with
  | case1 path leafy =>
    rw [toTree.go] at hq
    simp only [leafy, ↓reduceDIte] at hq
    simp only [ProbTree.prefixes, Finset.mem_singleton] at hq
    obtain ⟨X, hX⟩ := leafy
    exact ⟨X, by rw [hq, List.append_nil]; exact hpath X hX⟩
  | case2 path leafy ihl ihr =>
    rw [toTree.go] at hq
    simp only [leafy, ↓reduceDIte] at hq
    simp only [ProbTree.prefixes, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hq
    -- an atom's prefix below `path ++ [b]` is not below `path`, so it is `path ++ [b]`
    have hstep : ∀ b, ∀ X : bfpsp.atoms,
        bfpsp.prefixes X <+: path ++ [b] → bfpsp.prefixes X = path ++ [b] := by
      intro b X hX
      by_cases hle : (bfpsp.prefixes X).length ≤ path.length
      · exact absurd ⟨X, List.prefix_of_prefix_length_le hX (List.prefix_append _ _) hle⟩ leafy
      · exact hX.eq_of_length (by have := hX.length_le; simp at this ⊢; omega)
    rcases hq with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · obtain ⟨X, hX⟩ := ihl (hstep true) ha
      exact ⟨X, by simp [hX]⟩
    · obtain ⟨X, hX⟩ := ihr (hstep false) ha
      exact ⟨X, by simp [hX]⟩

/-- The tree's σ-algebra is no finer than the footprint's: each of the tree's events is the event of
an atom's prefix, which is that atom. -/
lemma toTree_ms_le {α : Type} (bfpsp : BoundedFootprintPsp) (programs : bfpsp.atoms → BernoulliM α) :
    (toTree bfpsp programs).ms ≤ MeasurableSpace.generateFrom bfpsp.atoms := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨X, hX⟩ := toTree_go_prefixes bfpsp programs [] (fun _ h ↦ List.prefix_nil.mp h) hq
  rw [List.nil_append] at hX
  rw [← hX, ← atom_eq_prefixEqEvent]
  exact MeasurableSpace.measurableSet_generateFrom X.2

/-- The footprint's measure, moved onto the tree's σ-algebra, is still a probability measure. -/
instance {α : Type} (bfpsp : BoundedFootprintPsp)
  (valid : ✓bfpsp.psp) (programs : bfpsp.atoms → BernoulliM α) :
    IsProbabilityMeasure
      ((ProbSpace.ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ.cast (toTree bfpsp programs).ms) where
  measure_univ := by
    have hle : (toTree bfpsp programs).ms ≤ (ProbSpace.ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).ms := by
      rw [bfpsp.sigmaAgrees valid]
      exact toTree_ms_le bfpsp programs
    rw [Measure.le_preserves_measure (h := hle) (hu := MeasurableSet.univ)]
    exact measure_univ

noncomputable def ofTree {α : Type} (tree : TreeWithMeasure α) [φ : IsProbabilityMeasure tree.2] : BoundedFootprintPsp :=
  {
    psp                := .some ⟨⟨tree.1.ms, tree.2⟩, φ⟩
    atoms              := tree.1.events
    measurable         := fun _ hX h ↦ by
      rw [ProbSpace.ValidPSp.toPSpace_eq h rfl, ProbSpace.PSpace.ms_mk]
      exact MeasurableSpace.measurableSet_generateFrom hX
    sigmaAgrees        := fun h ↦ by
      rw [ProbSpace.ValidPSp.toPSpace_eq h rfl, ProbSpace.PSpace.ms_mk]
      rfl
    disjoint           := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
      refine Set.disjoint_left.mpr fun ρ hρp hρq ↦ hne ?_
      rcases prefix_or_prefix_of_mem hρp hρq with h | h
      · rw [prefixFree tree.1 hp hq h]
      · rw [prefixFree tree.1 hq hp h]
    prefixes           := fun X ↦ X.2.choose
    agreeOnPrefix      := fun X ρ hρ i ↦ by
      rw [← X.2.choose_spec.2] at hρ
      exact hρ i
    determinedByPrefix := fun X ρ hρ ρ' h ↦ by
      rw [← X.2.choose_spec.2] at hρ ⊢
      intro i
      rw [← h i.1 i.2]
      exact hρ i
    pathInTreeValid    := fun X Y hXY hpXY ↦ hXY (Subtype.ext (by
      rw [← X.2.choose_spec.2, ← Y.2.choose_spec.2,
        prefixFree tree.1 X.2.choose_spec.1 Y.2.choose_spec.1 hpXY]))
    complete           := fun ρ ↦ (exists_prefix_mem tree.1 ρ).elim
      fun p ⟨hp, hρ⟩ ↦ ⟨prefixEqEvent p, ⟨p, hp, rfl⟩, hρ⟩
  }

/-- The prefix `ofTree` assigns to an atom is a root-to-leaf path of the tree. -/
lemma ofTree_prefixes_mem {α : Type} {tree : TreeWithMeasure α} [IsProbabilityMeasure tree.2]
    (X : (ofTree tree).atoms) : (ofTree tree).prefixes X ∈ tree.1.prefixes :=
  X.2.choose_spec.1

/-- An atom of `ofTree` is the event of the prefix it is assigned. -/
lemma prefixEqEvent_ofTree_prefixes {α : Type} {tree : TreeWithMeasure α}
    [IsProbabilityMeasure tree.2] (X : (ofTree tree).atoms) :
    prefixEqEvent ((ofTree tree).prefixes X) = X.1 :=
  X.2.choose_spec.2

end BoundedFootprintPsp

end ProbTree

open ProbTree BoundedFootprintPsp

def _root_.Foxglove.Interp.ProbTree.followTape {α : Type}
  (tree : ProbTree α) (tape : BoolSeq) : Option α :=
  match tree, tape with
  | .leaf (.pure a), _             => .some a
  | .node l _      , true :: tape  => l.followTape tape
  | .node _ r      , false :: tape => r.followTape tape
  | _              , _             => .none

/-- Following a root-to-leaf path of a finished tree reaches a value. -/
lemma followTape_isSome {α : Type} {tree : ProbTree α} {tape : BoolSeq}
  (h₁ : tree.done = true) (h₂ : tape ∈ tree.prefixes) : (tree.followTape tape).isSome := by
  induction tree generalizing tape with
  | leaf m =>
    cases m with
    | pure a => rfl
    | liftBind op c => simp [done] at h₁
  | node l r ihl ihr =>
    simp only [done, Bool.and_eq_true] at h₁
    simp only [ProbTree.prefixes, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk] at h₂
    rcases h₂ with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact ihl h₁.1 ha
    · exact ihr h₁.2 ha

namespace ProbTree

/-- The value a program reports on a tape: follow the flips the tape dictates. -/
def runValue {α : Type} : BernoulliM α → Ω → α
  | .pure a, _ => a
  | .liftBind _ c, ρ => runValue (c (ρ 0)) (tailFlip ρ)

lemma runValue_pure {α : Type} (a : α) (ρ : Ω) :
    runValue (PFunctor.FreeM.pure a : BernoulliM α) ρ = a := by
  rfl

lemma runValue_liftBind {α : Type} (op : BernoulliPFunctor.A)
    (c : BernoulliPFunctor.B op → BernoulliM α) (ρ : Ω) :
    runValue (PFunctor.FreeM.liftBind op c) ρ = runValue (c (ρ 0)) (tailFlip ρ) := by
  rfl

/-- A coin reports the first bit of the tape. -/
lemma runValue_flip (p : I) : runValue (Interp.flip p) = fun ρ ↦ ρ 0 := by
  funext ρ
  rfl

/-- The path a program takes on a tape: the bits it reads. -/
def runPath {α : Type} : BernoulliM α → Ω → BoolSeq
  | .pure _, _ => []
  | .liftBind _ c, ρ => ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ)

/-- **A program's value is determined by the bits it read.**  `runValue` and `runPath`
recurse on the same program and consume the same bits, so a tape is pinned down as far as
the value is concerned by the path. -/
lemma runValue_eq_of_runPath_eq {α : Type} (m : BernoulliM α) :
    ∀ {ρ ρ' : Ω}, runPath m ρ = runPath m ρ' → runValue m ρ = runValue m ρ' := by
  induction m with
  | pure a => intro ρ ρ' _; rfl
  | liftBind op c ih =>
    intro ρ ρ' h
    rw [runPath, runPath] at h
    obtain ⟨h0, htl⟩ := List.cons.inj h
    rw [runValue, runValue, h0]
    rw [h0] at htl
    exact ih (ρ' 0) htl

/-- The tape that spells out a path and reads `false` afterwards. -/
def tapeOf (π : BoolSeq) : Ω := fun i ↦ π.getD i false

@[simp]
lemma tapeOf_nil : tapeOf [] = fun _ ↦ false := by
  funext i
  simp [tapeOf]

@[simp]
lemma shift_tapeOf_cons (b : Bool) (π : BoolSeq) : tailFlip (tapeOf (b :: π)) = tapeOf π := by
  funext i
  rfl

/-- Replaying the bits a program read makes it read them again. -/
lemma runPath_tapeOf {α : Type} (m : BernoulliM α) :
    ∀ ρ : Ω, runPath m (tapeOf (runPath m ρ)) = runPath m ρ := by
  induction m with
  | pure a => intro ρ; rfl
  | liftBind op c ih =>
    intro ρ
    show tapeOf (ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ)) 0
        :: runPath (c (tapeOf (ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ)) 0))
          (tailFlip (tapeOf (ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ))))
      = ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ)
    rw [show tapeOf (ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ)) 0 = ρ 0 from rfl, shift_tapeOf_cons, ih]

/-- Replaying the bits a program read, followed by anything at all, makes it read them
again: a program's path depends only on the bits it reads. -/
lemma runPath_tapeOf_append {α : Type} (m : BernoulliM α) :
    ∀ (ρ : Ω) (rest : BoolSeq), runPath m (tapeOf (runPath m ρ ++ rest)) = runPath m ρ := by
  induction m with
  | pure a => intro ρ rest; rfl
  | liftBind op c ih =>
    intro ρ rest
    show tapeOf (ρ 0 :: (runPath (c (ρ 0)) (tailFlip ρ) ++ rest)) 0
        :: runPath (c (tapeOf (ρ 0 :: (runPath (c (ρ 0)) (tailFlip ρ) ++ rest)) 0))
          (tailFlip (tapeOf (ρ 0 :: (runPath (c (ρ 0)) (tailFlip ρ) ++ rest))))
      = ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ)
    rw [show tapeOf (ρ 0 :: (runPath (c (ρ 0)) (tailFlip ρ) ++ rest)) 0 = ρ 0 from rfl,
      shift_tapeOf_cons, ih]

/-- A program reads the same bits on any tape that starts with the bits it read. -/
lemma runPath_eq_of_mem_prefixEqEvent {α : Type} (m : BernoulliM α) :
    ∀ {ρ ρ' : Ω}, ρ' ∈ prefixEqEvent (runPath m ρ) → runPath m ρ' = runPath m ρ := by
  induction m with
  | pure a => intro ρ ρ' _; rfl
  | liftBind op c ih =>
    intro ρ ρ' h
    rw [runPath, mem_prefixEqEvent_cons] at h
    show ρ' 0 :: runPath (c (ρ' 0)) (tailFlip ρ') = ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ)
    rw [h.1]
    exact congrArg _ (ih (ρ 0) h.2)

/-- Every tape starts with the bits a program reads on it. -/
lemma mem_prefixEqEvent_runPath {α : Type} (m : BernoulliM α) :
    ∀ ρ : Ω, ρ ∈ prefixEqEvent (runPath m ρ) := by
  induction m with
  | pure a => intro ρ; exact fun i ↦ i.elim0
  | liftBind op c ih =>
    intro ρ
    show ρ ∈ prefixEqEvent (ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ))
    rw [mem_prefixEqEvent_cons]
    exact ⟨rfl, ih (ρ 0) (tailFlip ρ)⟩

/-- The tape that spells out a path starts with it. -/
lemma mem_prefixEqEvent_tapeOf (π : BoolSeq) : tapeOf π ∈ prefixEqEvent π := by
  intro i
  simp [tapeOf, List.getD_eq_getElem?_getD]

end ProbTree

/-- **Pruning.**  The programs a footprint's atoms run, with every atom that carries no mass
stopped: it gets a constant program instead, so that the run never refines it.  The constant
is what the program would report on the all-`false` tape, which prunes `pure x` to itself.

This is what makes the run from a reweighted footprint sit *below* the run from the
footprint it came from, which is what sequencing needs: without it, a fibre's run would
refine the atoms the fibre gives no mass, which the composite run refines differently. -/
noncomputable def prunePrograms {α : Type} (bfpsp : BoundedFootprintPsp) (valid : ✓bfpsp.psp)
    (programs : bfpsp.atoms → BernoulliM α) : bfpsp.atoms → BernoulliM α :=
  fun X ↦ if (ProbSpace.ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ X.1 = 0
    then .pure (ProbTree.runValue (programs X) (fun _ ↦ false)) else programs X

lemma prunePrograms_apply {α : Type} (bfpsp : BoundedFootprintPsp) (valid : ✓bfpsp.psp)
    (programs : bfpsp.atoms → BernoulliM α) (X : bfpsp.atoms) :
    prunePrograms bfpsp valid programs X
      = if (ProbSpace.ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ X.1 = 0
        then .pure (ProbTree.runValue (programs X) (fun _ ↦ false)) else programs X := by
  rfl

/-- `pure x` is pruned to itself. -/
lemma prunePrograms_pure {α : Type} (bfpsp : BoundedFootprintPsp) (valid : ✓bfpsp.psp)
    (x : α) : prunePrograms bfpsp valid (fun _ ↦ (.pure x : BernoulliM α)) = fun _ ↦ .pure x := by
  funext X
  unfold prunePrograms
  split_ifs <;> rfl

noncomputable def bigStep {α} [Inhabited α] (bfpsp : BoundedFootprintPsp)
                          (programs : bfpsp.atoms → BernoulliM α) :
                          (Σ bfpsp : BoundedFootprintPsp, bfpsp.atoms → α) :=
  if valid : ✓bfpsp.psp
  then
    let tree := toTree bfpsp (prunePrograms bfpsp valid programs)
    -- `(ValidPSpΩ.toPSpace ⟨bfpsp.psp, valid⟩).ms = tree.ms`
    let tree' := fixpoint ⟨tree, (ProbSpace.ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ.cast tree.ms⟩
    Sigma.mk
      (ofTree tree')
      (fun X ↦ (tree'.1.followTape ((ofTree tree').prefixes X)).get
        (followTape_isSome fixpoint_done (ofTree_prefixes_mem X)))
  else
    Sigma.mk bfpsp (fun _ ↦ default)

/-- **The global step.**  Run `t` in every atom of the current global view: the semantics
applied to the whole state, which is what `wp` quantifies over. -/
noncomputable def run {α : Type} [Inhabited α] {m : Type → Type} [BernoulliInterpretable m]
    (t : m α) (μ₀ : BoundedFootprintPsp) : Σ b : BoundedFootprintPsp, b.atoms → α :=
  bigStep μ₀ (fun _ ↦ BernoulliInterpretable.interp t)

lemma run_def {α : Type} [Inhabited α] {m : Type → Type} [BernoulliInterpretable m]
    (t : m α) (μ₀ : BoundedFootprintPsp) :
    run t μ₀ = bigStep μ₀ (fun _ ↦ BernoulliInterpretable.interp t) := by rfl

/-- Running a program on the unit footprint: nothing has been read yet, so this is the whole
interpretation of a closed program. -/
noncomputable def interp_psp {α : Type} [Inhabited α] (m : BernoulliM α) : (Σ bfpsp : BoundedFootprintPsp, bfpsp.atoms → α) :=
  run m 1

lemma interp_psp_def {α : Type} [Inhabited α] (m : BernoulliM α) :
    interp_psp m = bigStep 1 (fun _ ↦ m) := by rfl

/-- The value a finished interpretation reports, as a random variable: the value of the atom
the tape lands in. -/
noncomputable def result {α : Type} (out : Σ b : BoundedFootprintPsp, b.atoms → α) : RV α :=
  out.2 ∘ out.1.atomOf

lemma result_apply {α : Type} (out : Σ b : BoundedFootprintPsp, b.atoms → α) (ρ : Ω) :
    result out ρ = out.2 (out.1.atomOf ρ) := by
  rfl

/-- The space of outputs: push the footprint's space forward along the value the interpretation
gives to the atom each tape lands in. -/
noncomputable def outputPSp {α : Type} (input : Σ bfpsp : BoundedFootprintPsp, bfpsp.atoms → α) : PSp α :=
  PSp.map (result input) input.1.psp

/-! ## Reading off the distribution of a program

Everything below turns `outputPSp (interp_psp m) = ...` into three separable obligations:

* run `m`: exhibit the finished tree and measure `fixpoint` takes it to (`outputPSp_interp`);
* say what each root-to-leaf path reports (`ProbTree.Reports`);
* compute the mass of each atom, and compare point masses (`map_eq_of_singletons`).

`step'_leaf_liftBind`/`step'_node`/`fixpoint_of_done` do the running, `joinMeasure_apply_cons`
and `flipMeasure_apply_singleton` do the masses, and `oneFlipTree`/`twoFlipTree` package the
two shapes that come up in practice. -/

namespace ProbTree

section Reading

variable {α : Type}

/-! ### Equations for `step'` and `fixpoint` -/

/-- A finished leaf is left alone. -/
lemma step'_leaf_pure (path : BoolSeq) (a : α)
    (μ : Measure[(ProbTree.leaf (PFunctor.FreeM.pure a : BernoulliM α)).ms] Ω) :
    step' path ⟨.leaf (.pure a), μ⟩ = ⟨.leaf (.pure a), μ⟩ := by
  rw [step']

/-- A leaf that is about to flip becomes a node, and its mass is split between the two
branches by `flipMeasure`. -/
lemma step'_leaf_liftBind (path : BoolSeq) (a : BernoulliPFunctor.A)
    (c : BernoulliPFunctor.B a → BernoulliM α)
    (μ : Measure[(ProbTree.leaf (PFunctor.FreeM.liftBind a c)).ms] Ω) :
    step' path ⟨.leaf (.liftBind a c), μ⟩
      = ⟨.node (.leaf (c true)) (.leaf (c false)), μ Set.univ • flipMeasure _ a.1⟩ := by
  rw [step']

/-- A node hands each branch the mass of its half, steps both, and adds the two back up. -/
lemma step'_node (path : BoolSeq) {l r : ProbTree α} (μ : Measure[(ProbTree.node l r).ms] Ω) :
    step' path ⟨.node l r, μ⟩
      = ⟨.node (step' (path ++ [true]) ⟨l, branchMeasure true μ⟩).1
               (step' (path ++ [false]) ⟨r, branchMeasure false μ⟩).1,
         joinMeasure (step' (path ++ [true]) ⟨l, branchMeasure true μ⟩).2
                     (step' (path ++ [false]) ⟨r, branchMeasure false μ⟩).2⟩ := by
  rw [step']

lemma fixpoint_of_done {t : TreeWithMeasure α} (h : t.1.done = true) : fixpoint t = t := by
  rw [fixpoint, ite_eq_left h]

lemma fixpoint_of_not_done {t : TreeWithMeasure α} (h : t.1.done = false) :
    fixpoint t = fixpoint (step t) := by
  rw [fixpoint, ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-! ### Root-to-leaf paths -/

@[simp]
lemma mem_prefixes_leaf {m : BernoulliM α} {q : BoolSeq} :
    q ∈ (ProbTree.leaf m).prefixes ↔ q = [] := by
  simp [ProbTree.prefixes]

lemma mem_prefixes_node_iff {l r : ProbTree α} {q : BoolSeq} :
    q ∈ (ProbTree.node l r).prefixes ↔
      (∃ q' ∈ l.prefixes, q = true :: q') ∨ (∃ q' ∈ r.prefixes, q = false :: q') := by
  simp [ProbTree.prefixes, eq_comm]

/-- The two root-to-leaf paths of a split leaf. -/
lemma mem_prefixes_node_leaf {ml mr : BernoulliM α} {q : BoolSeq} :
    q ∈ (ProbTree.node (.leaf ml) (.leaf mr)).prefixes ↔ q = [true] ∨ q = [false] := by
  simp [ProbTree.prefixes]

lemma mem_prefixEqEvent_pair (ρ : Ω) (b₀ b₁ : Bool) :
    ρ ∈ prefixEqEvent [b₀, b₁] ↔ ρ 0 = b₀ ∧ ρ 1 = b₁ := by
  simp [prefixEqEvent, Fin.forall_fin_succ]

/-- Distinct root-to-leaf paths describe disjoint sets of tapes. -/
lemma disjoint_prefixEqEvent {t : ProbTree α} {q q' : BoolSeq} (hq : q ∈ t.prefixes)
    (hq' : q' ∈ t.prefixes) (hne : q ≠ q') :
    Disjoint (prefixEqEvent q) (prefixEqEvent q') := by
  refine Set.disjoint_left.mpr fun ρ h h' ↦ hne ?_
  rcases prefix_or_prefix_of_mem h h' with hp | hp
  · exact prefixFree t hq hq' hp
  · exact (prefixFree t hq' hq hp).symm

/-- Two atoms are disjoint, so their masses add. -/
lemma measure_union_atoms {t : ProbTree α} (μ : Measure[t.ms] Ω) {q q' : BoolSeq}
    (hq : q ∈ t.prefixes) (hq' : q' ∈ t.prefixes) (hne : q ≠ q') :
    μ (prefixEqEvent q ∪ prefixEqEvent q') = μ (prefixEqEvent q) + μ (prefixEqEvent q') :=
  measure_union (disjoint_prefixEqEvent hq hq' hne) (measurableSet_prefixEqEvent hq')

/-! ### What a finished tree reports -/

/-- `t` *reports* `g` if the value at the end of each root-to-leaf path is `g`'s value on the
tapes that follow it.  This is the shape the output of a finished tree always has, and it is
all `outputPSp_interp` needs to know about it. -/
def Reports (t : ProbTree α) (g : Ω → α) : Prop :=
  ∀ q ∈ t.prefixes, ∀ ρ ∈ prefixEqEvent q, t.followTape q = some (g ρ)

/-- A reported value depends only on which atom the tape lands in. -/
lemma Reports.const {t : ProbTree α} {g : Ω → α} (hg : Reports t g) {q : BoolSeq}
    (hq : q ∈ t.prefixes) {ρ ρ' : Ω} (hρ : ρ ∈ prefixEqEvent q) (hρ' : ρ' ∈ prefixEqEvent q) :
    g ρ = g ρ' :=
  Option.some_injective _ ((hg q hq ρ hρ).symm.trans (hg q hq ρ' hρ'))

/-- A reported value pulls every set back to a measurable one: the preimage is the union of
the finitely many atoms whose value lies in it. -/
lemma Reports.measurableSet_preimage {t : ProbTree α} {g : Ω → α} (hg : Reports t g)
    (S : Set α) : MeasurableSet[t.ms] (g ⁻¹' S) := by
  classical
  have hEq : g ⁻¹' S
      = ⋃ q ∈ t.prefixes.filter (fun q ↦ ∃ ρ ∈ prefixEqEvent q, g ρ ∈ S), prefixEqEvent q := by
    ext ρ
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    refine ⟨fun hρ ↦ ?_, ?_⟩
    · obtain ⟨q, hq, hρq⟩ := exists_prefix_mem t ρ
      exact ⟨q, ⟨hq, ρ, hρq, hρ⟩, hρq⟩
    · rintro ⟨q, ⟨hq, ρ', hρ'q, hρ'S⟩, hρq⟩
      rwa [hg.const hq hρq hρ'q]
  rw [hEq]
  exact Finset.measurableSet_biUnion _ fun q hq ↦
    measurableSet_prefixEqEvent (Finset.mem_filter.mp hq).1

/-! ### The mass of an atom -/

lemma map!_apply {m₁ m₂ : MeasurableSpace Ω} {f : Ω → Ω} (hf : Measurable[m₁, m₂] f)
    (ν : Measure[m₁] Ω) {S : Set Ω} (hS : MeasurableSet[m₂] S) :
    (Measure.map! m₁ m₂ f ν) S = ν (f ⁻¹' S) :=
  @Measure.map_apply Ω Ω m₁ m₂ ν f hf S hS

lemma preimage_consFlip_cons (b b' : Bool) (q : BoolSeq) :
    consFlip b ⁻¹' prefixEqEvent (b' :: q) = if b = b' then prefixEqEvent q else ∅ := by
  ext ρ
  by_cases h : b = b' <;> simp [h, mem_prefixEqEvent_cons]

/-- Joining puts each branch's atoms back where they came from, mass unchanged. -/
lemma joinMeasure_apply_cons {l r : ProbTree α} (μₗ : Measure[l.ms] Ω) (μᵣ : Measure[r.ms] Ω)
    (b : Bool) {q : BoolSeq} (hq : q ∈ (if b then l else r).prefixes) :
    joinMeasure μₗ μᵣ (prefixEqEvent (b :: q))
      = if b then μₗ (prefixEqEvent q) else μᵣ (prefixEqEvent q) := by
  have hm : MeasurableSet[(ProbTree.node l r).ms] (prefixEqEvent (b :: q)) :=
    measurableSet_prefixEqEvent (mem_prefixes_node b hq)
  rw [joinMeasure, add_apply,
    map!_apply (measurable_consFlip (l := l) (r := r) true) _ hm,
    map!_apply (measurable_consFlip (l := l) (r := r) false) _ hm,
    preimage_consFlip_cons, preimage_consFlip_cons]
  cases b <;> simp

/-- The weight a flip of bias `p` gives the outcome `b`. -/
noncomputable def flipWeight (p : I) (b : Bool) : ℝ≥0∞ :=
  if b then (unitInterval.toNNReal p) else 1 - unitInterval.toNNReal p

lemma flipWeight_def (p : I) (b : Bool) :
    flipWeight p b = if b then (unitInterval.toNNReal p : ℝ≥0∞) else 1 - unitInterval.toNNReal p := by
  rfl

lemma flipWeight_add (p : I) : flipWeight p true + flipWeight p false = 1 := by
  rw [flipWeight, flipWeight]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact add_tsub_cancel_of_le (by exact_mod_cast toNNReal_le_one p)

lemma flipMeasure_apply_singleton {m : MeasurableSpace Ω} (p : I) (b : Bool)
    (hm : MeasurableSet[m] (prefixEqEvent [b])) :
    flipMeasure m p (prefixEqEvent [b]) = flipWeight p b := by
  rw [flipMeasure_apply p hm, flipWeight]
  cases b <;> simp

/-! ### Tapes: `consFlip`, `shift`, `descend` -/

lemma descend_of_eq {b : Bool} {ρ : Ω} (h : ρ 0 = b) : descend b ρ = tailFlip ρ := ite_eq_left h

lemma consFlip_shift {b : Bool} {ρ : Ω} (h : ρ 0 = b) : consFlip b (tailFlip ρ) = ρ := by
  funext n
  cases n with
  | zero => exact h.symm
  | succ k => rfl

@[simp]
lemma shift_consFlip {b : Bool} {ρ : Ω} : tailFlip (consFlip b ρ) = ρ := by rfl

@[simp]
lemma mem_prefixEqEvent_consFlip (b : Bool) (ρ : Ω) : consFlip b ρ ∈ prefixEqEvent [b] := by
  rw [mem_prefixEqEvent_singleton]; rfl

/-- `MeasureTheory.Measure.ext` at an explicitly given σ-algebra: the ambient instance on
`Ω` is the product one, which is never the one a tree carries. -/
lemma measure_ext {m : MeasurableSpace Ω} {μ ν : Measure[m] Ω}
    (h : ∀ E, MeasurableSet[m] E → μ E = ν E) : μ = ν :=
  @MeasureTheory.Measure.ext Ω m μ ν h

/-! ### `branchMeasure` and `joinMeasure`, applied -/

lemma branchMeasure_apply' {l r : ProbTree α} (b : Bool) (ν : Measure[(ProbTree.node l r).ms] Ω)
    {S : Set Ω} (hS : MeasurableSet[(if b then l else r).ms] S) :
    branchMeasure b ν S = ν (descend b ⁻¹' S ∩ prefixEqEvent [b]) := by
  rw [branchMeasure, map!_apply (measurable_descend b) _ hS,
    Measure.restrict_apply (measurable_descend b hS)]

lemma joinMeasure_apply {l r : ProbTree α} (μₗ : Measure[l.ms] Ω) (μᵣ : Measure[r.ms] Ω)
    {E : Set Ω} (hE : MeasurableSet[(ProbTree.node l r).ms] E) :
    joinMeasure μₗ μᵣ E = μₗ (consFlip true ⁻¹' E) + μᵣ (consFlip false ⁻¹' E) := by
  rw [joinMeasure, add_apply,
    map!_apply (measurable_consFlip (l := l) (r := r) true) _ hE,
    map!_apply (measurable_consFlip (l := l) (r := r) false) _ hE]

lemma preimage_descend_consFlip (b : Bool) (E : Set Ω) :
    descend b ⁻¹' (consFlip b ⁻¹' E) ∩ prefixEqEvent [b] = E ∩ prefixEqEvent [b] := by
  ext ρ
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_prefixEqEvent_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    rw [descend_of_eq h2, consFlip_shift h2] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [descend_of_eq h2, consFlip_shift h2]
    exact h1

lemma preimage_consFlip_descend (b b' : Bool) (S : Set Ω) :
    consFlip b ⁻¹' (descend b' ⁻¹' S ∩ prefixEqEvent [b']) = if b = b' then S else ∅ := by
  ext ρ
  by_cases h : b = b'
  · subst h
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_prefixEqEvent_consFlip, and_true,
      ↓reduceIte]
    rw [descend_of_eq (show consFlip b ρ 0 = b from rfl), shift_consFlip]
  · simp only [Set.mem_preimage, Set.mem_inter_iff, mem_prefixEqEvent_singleton, h, ↓reduceIte,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    rw [show consFlip b ρ 0 = b from rfl]
    exact h

/-- Splitting a measure into its two halves and joining them back gives it back. -/
lemma joinMeasure_branchMeasure {l r : ProbTree α} (ν : Measure[(ProbTree.node l r).ms] Ω) :
    joinMeasure (branchMeasure true ν) (branchMeasure false ν) = ν := by
  refine measure_ext (fun E hE ↦ ?_)
  rw [joinMeasure_apply _ _ hE,
    branchMeasure_apply' true ν (measurable_consFlip (l := l) (r := r) true hE),
    branchMeasure_apply' false ν (measurable_consFlip (l := l) (r := r) false hE),
    preimage_descend_consFlip, preimage_descend_consFlip,
    show prefixEqEvent ([false] : BoolSeq) = (prefixEqEvent ([true] : BoolSeq))ᶜ by
      ext ρ; simp [mem_prefixEqEvent_singleton],
    ← Set.sdiff_eq]
  exact measure_inter_add_sdiff (μ := ν) E (measurableSet_prefixEqEvent_singleton true)

/-- Joining two measures and then taking the `true` half gives the first one back. -/
lemma branchMeasure_joinMeasure_true {l r : ProbTree α}
    (μₗ : Measure[l.ms] Ω) (μᵣ : Measure[r.ms] Ω) :
    branchMeasure (l := l) (r := r) true (joinMeasure μₗ μᵣ) = μₗ := by
  refine measure_ext (fun S hS ↦ ?_)
  rw [branchMeasure_apply' true _ hS,
    joinMeasure_apply _ _ ((measurable_descend (l := l) (r := r) true hS).inter
      (measurableSet_prefixEqEvent_singleton true)),
    preimage_consFlip_descend, preimage_consFlip_descend]
  simp

lemma branchMeasure_joinMeasure_false {l r : ProbTree α}
    (μₗ : Measure[l.ms] Ω) (μᵣ : Measure[r.ms] Ω) :
    branchMeasure (l := l) (r := r) false (joinMeasure μₗ μᵣ) = μᵣ := by
  refine measure_ext (fun S hS ↦ ?_)
  rw [branchMeasure_apply' false _ hS,
    joinMeasure_apply _ _ ((measurable_descend (l := l) (r := r) false hS).inter
      (measurableSet_prefixEqEvent_singleton false)),
    preimage_consFlip_descend, preimage_consFlip_descend]
  simp


/-! ### `step'` ignores its path, and fixes finished trees -/

lemma step'_path_irrel : ∀ (t : ProbTree α) (μ : Measure[t.ms] Ω) (p p' : BoolSeq),
    step' p ⟨t, μ⟩ = step' p' ⟨t, μ⟩ := by
  intro t
  induction t with
  | leaf m =>
    intro μ p p'
    cases m <;> rw [step', step']
  | node l r ihl ihr =>
    intro μ p p'
    rw [step', step', ihl _ (p ++ [true]) (p' ++ [true]), ihr _ (p ++ [false]) (p' ++ [false])]

lemma step'_of_done : ∀ (t : ProbTree α) (μ : Measure[t.ms] Ω) (p : BoolSeq), t.done = true →
    step' p ⟨t, μ⟩ = ⟨t, μ⟩ := by
  intro t
  induction t with
  | leaf m =>
    intro μ p h
    cases m with
    | pure a => rw [step']
    | liftBind a c => simp [done] at h
  | node l r ihl ihr =>
    intro μ p h
    simp only [done, Bool.and_eq_true] at h
    rw [step', ihl _ _ h.1, ihr _ _ h.2]
    simp only [joinMeasure_branchMeasure]

lemma step_of_done {t : TreeWithMeasure α} (h : t.1.done = true) : step t = t := by
  obtain ⟨t, μ⟩ := t
  exact step'_of_done t μ [] h

/-- `fixpoint` may always be unfolded by one `step`, finished or not. -/
lemma fixpoint_step (t : TreeWithMeasure α) : fixpoint t = fixpoint (step t) := by
  by_cases h : t.1.done = true
  · rw [step_of_done h]
  · exact fixpoint_of_not_done (by simpa using h)

lemma step_node {l r : ProbTree α} (ν : Measure[(ProbTree.node l r).ms] Ω) :
    step ⟨.node l r, ν⟩
      = ⟨.node (step ⟨l, branchMeasure true ν⟩).1 (step ⟨r, branchMeasure false ν⟩).1,
         joinMeasure (step ⟨l, branchMeasure true ν⟩).2
                     (step ⟨r, branchMeasure false ν⟩).2⟩ := by
  rw [step, step'_node, step'_path_irrel _ _ ([] ++ [true]) [],
    step'_path_irrel _ _ ([] ++ [false]) []]
  rfl

/-! ### `fixpoint` on a node, and under scaling -/

lemma done_of_depth_eq_zero : ∀ (t : ProbTree α), t.depth = 0 → t.done = true := by
  intro t
  induction t with
  | leaf m =>
    cases m with
    | pure a => intro _; rfl
    | liftBind a c => intro h; simp [depth, leafDepth] at h
  | node l r ihl ihr =>
    intro h
    simp only [depth, Nat.max_eq_zero_iff] at h
    simp [done, ihl h.1, ihr h.2]

lemma fixpoint_node_aux : ∀ (d : ℕ) (l r : ProbTree α) (ν : Measure[(ProbTree.node l r).ms] Ω),
    (ProbTree.node l r).depth ≤ d →
    fixpoint ⟨.node l r, ν⟩
      = ⟨.node (fixpoint ⟨l, branchMeasure true ν⟩).1 (fixpoint ⟨r, branchMeasure false ν⟩).1,
         joinMeasure (fixpoint ⟨l, branchMeasure true ν⟩).2
                     (fixpoint ⟨r, branchMeasure false ν⟩).2⟩ := by
  have hdoneCase : ∀ (l r : ProbTree α) (ν : Measure[(ProbTree.node l r).ms] Ω),
      (ProbTree.node l r).done = true →
      fixpoint ⟨.node l r, ν⟩
        = ⟨.node (fixpoint ⟨l, branchMeasure true ν⟩).1 (fixpoint ⟨r, branchMeasure false ν⟩).1,
           joinMeasure (fixpoint ⟨l, branchMeasure true ν⟩).2
                       (fixpoint ⟨r, branchMeasure false ν⟩).2⟩ := by
    intro l r ν hdone
    have h := hdone
    simp only [done, Bool.and_eq_true] at h
    rw [fixpoint_of_done hdone, fixpoint_of_done h.1, fixpoint_of_done h.2,
      joinMeasure_branchMeasure]
  intro d
  induction d with
  | zero =>
    intro l r ν hd
    exact hdoneCase l r ν (done_of_depth_eq_zero _ (Nat.le_zero.mp hd))
  | succ d ih =>
    intro l r ν hd
    by_cases hdone : (ProbTree.node l r).done = true
    · exact hdoneCase l r ν hdone
    · have hlt : (ProbTree.node (step ⟨l, branchMeasure true ν⟩).1
          (step ⟨r, branchMeasure false ν⟩).1).depth ≤ d := by
        have h1 : (step ⟨l, branchMeasure true ν⟩).1 = l.split := step_fst
        have h2 : (step ⟨r, branchMeasure false ν⟩).1 = r.split := step_fst
        have h3 := depth_split_lt (ProbTree.node l r) (by simpa using hdone)
        have h4 : ProbTree.node (step ⟨l, branchMeasure true ν⟩).1
            (step ⟨r, branchMeasure false ν⟩).1 = (ProbTree.node l r).split := by
          rw [h1, h2]; rfl
        rw [h4]
        omega
      rw [fixpoint_step ⟨.node l r, ν⟩, step_node, ih _ _ _ hlt,
        branchMeasure_joinMeasure_true, branchMeasure_joinMeasure_false,
        ← fixpoint_step ⟨l, branchMeasure true ν⟩, ← fixpoint_step ⟨r, branchMeasure false ν⟩]

/-- `fixpoint` on a node is the node of the `fixpoint`s of its two halves. -/
lemma fixpoint_node {l r : ProbTree α} (ν : Measure[(ProbTree.node l r).ms] Ω) :
    fixpoint ⟨.node l r, ν⟩
      = ⟨.node (fixpoint ⟨l, branchMeasure true ν⟩).1 (fixpoint ⟨r, branchMeasure false ν⟩).1,
         joinMeasure (fixpoint ⟨l, branchMeasure true ν⟩).2
                     (fixpoint ⟨r, branchMeasure false ν⟩).2⟩ :=
  fixpoint_node_aux _ l r ν le_rfl

lemma map!_smul {m₁ m₂ : MeasurableSpace Ω} (k : ℝ≥0∞) {f : Ω → Ω}
    (hf : Measurable[m₁, m₂] f) (μ : Measure[m₁] Ω) :
    Measure.map! m₁ m₂ f (k • μ) = k • Measure.map! m₁ m₂ f μ := by
  refine measure_ext (fun E hE ↦ ?_)
  rw [map!_apply hf _ hE, smul_apply, smul_apply, map!_apply hf _ hE]

lemma branchMeasure_smul {l r : ProbTree α} (b : Bool) (k : ℝ≥0∞)
    (ν : Measure[(ProbTree.node l r).ms] Ω) :
    branchMeasure b (k • ν) = k • branchMeasure b ν := by
  rw [branchMeasure, branchMeasure, Measure.restrict_smul, map!_smul k (measurable_descend b)]

lemma joinMeasure_smul {l r : ProbTree α} (k : ℝ≥0∞)
    (μₗ : Measure[l.ms] Ω) (μᵣ : Measure[r.ms] Ω) :
    joinMeasure (k • μₗ) (k • μᵣ) = k • joinMeasure μₗ μᵣ := by
  rw [joinMeasure, joinMeasure, map!_smul k (measurable_consFlip (l := l) (r := r) true),
    map!_smul k (measurable_consFlip (l := l) (r := r) false), smul_add]

lemma step'_smul (k : ℝ≥0∞) : ∀ (t : ProbTree α) (μ : Measure[t.ms] Ω) (p : BoolSeq),
    step' p ⟨t, k • μ⟩ = ⟨(step' p ⟨t, μ⟩).1, k • (step' p ⟨t, μ⟩).2⟩ := by
  intro t
  induction t with
  | leaf m =>
    intro μ p
    cases m with
    | pure a => rw [step', step']
    | liftBind a c =>
      rw [step', step']
      simp only [smul_apply, smul_eq_mul, smul_smul]
  | node l r ihl ihr =>
    intro μ p
    rw [step', step', branchMeasure_smul, branchMeasure_smul, ihl, ihr]
    simp only [joinMeasure_smul]

lemma step_smul (k : ℝ≥0∞) (t : ProbTree α) (μ : Measure[t.ms] Ω) :
    step ⟨t, k • μ⟩ = ⟨(step ⟨t, μ⟩).1, k • (step ⟨t, μ⟩).2⟩ :=
  step'_smul k t μ []

lemma fixpoint_smul_aux (k : ℝ≥0∞) : ∀ (d : ℕ) (t : ProbTree α) (μ : Measure[t.ms] Ω),
    t.depth ≤ d → fixpoint ⟨t, k • μ⟩ = ⟨(fixpoint ⟨t, μ⟩).1, k • (fixpoint ⟨t, μ⟩).2⟩ := by
  intro d
  induction d with
  | zero =>
    intro t μ hd
    have hdone : t.done = true := done_of_depth_eq_zero _ (Nat.le_zero.mp hd)
    rw [fixpoint_of_done hdone, fixpoint_of_done hdone]
  | succ d ih =>
    intro t μ hd
    by_cases hdone : t.done = true
    · rw [fixpoint_of_done hdone, fixpoint_of_done hdone]
    · have hlt : (step ⟨t, μ⟩).1.depth ≤ d := by
        have h1 : (step ⟨t, μ⟩).1 = t.split := step_fst
        have := depth_split_lt t (by simpa using hdone)
        rw [h1]; omega
      rw [fixpoint_step ⟨t, k • μ⟩, fixpoint_step ⟨t, μ⟩, step_smul, ih _ _ hlt]

/-- Scaling the measure a tree starts with scales the one it ends with. -/
lemma fixpoint_smul (k : ℝ≥0∞) {t : ProbTree α} (μ : Measure[t.ms] Ω) :
    fixpoint ⟨t, k • μ⟩ = ⟨(fixpoint ⟨t, μ⟩).1, k • (fixpoint ⟨t, μ⟩).2⟩ :=
  fixpoint_smul_aux k _ t μ le_rfl

/-- A leaf has read nothing, so a measure on it is pinned down by its total mass. -/
lemma measure_leaf_ext {m : BernoulliM α} {μ ν : Measure[(ProbTree.leaf m).ms] Ω}
    (h : μ Set.univ = ν Set.univ) : μ = ν := by
  refine measure_ext (fun E hE ↦ ?_)
  rw [ms_leaf] at hE
  rcases MeasurableSpace.measurableSet_bot_iff.mp hE with rfl | rfl
  · simp
  · exact h

/-! ### Composing `Reports` -/

lemma reports_node {l r : ProbTree α} {gt gf : Ω → α} (hl : Reports l gt) (hr : Reports r gf) :
    Reports (ProbTree.node l r) (fun ρ ↦ if ρ 0 then gt (tailFlip ρ) else gf (tailFlip ρ)) := by
  intro q hq ρ hρ
  rcases mem_prefixes_node_iff.mp hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
  · rw [mem_prefixEqEvent_cons] at hρ
    simp only [hρ.1, ↓reduceIte]
    exact hl q' hq' (tailFlip ρ) hρ.2
  · rw [mem_prefixEqEvent_cons] at hρ
    simp only [hρ.1, Bool.false_eq_true, ↓reduceIte]
    exact hr q' hq' (tailFlip ρ) hρ.2

lemma preimage_consFlip_ite (b : Bool) {β : Type} (gt gf : Ω → β) (S : Set β) :
    consFlip b ⁻¹' ((fun ρ ↦ if ρ 0 then gt (tailFlip ρ) else gf (tailFlip ρ)) ⁻¹' S)
      = (if b then gt else gf) ⁻¹' S := by
  ext ρ
  cases b <;> simp [Set.mem_preimage]

lemma joinMeasure_smul_preimage {l r : ProbTree α} {β : Type} (kt kf : ℝ≥0∞)
    (μₗ : Measure[l.ms] Ω) (μᵣ : Measure[r.ms] Ω) {g gt gf : Ω → β} {S : Set β}
    (hT : consFlip true ⁻¹' (g ⁻¹' S) = gt ⁻¹' S)
    (hF : consFlip false ⁻¹' (g ⁻¹' S) = gf ⁻¹' S)
    (hE : MeasurableSet[(ProbTree.node l r).ms] (g ⁻¹' S)) :
    joinMeasure (kt • μₗ) (kf • μᵣ) (g ⁻¹' S) = kt * μₗ (gt ⁻¹' S) + kf * μᵣ (gf ⁻¹' S) := by
  rw [joinMeasure_apply _ _ hE, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    hT, hF]

end Reading

end ProbTree

section Reading

open ProbTree

variable {α : Type}

/-- The atom a tape lands in is the event of the path it follows, so the path `ofTree` chose
for it is that path. -/
lemma choose_atomOf_eq {W : TreeWithMeasure α} [IsProbabilityMeasure W.2]
    {q : BoolSeq} (hq : q ∈ W.1.prefixes) {ρ : Ω} (hρ : ρ ∈ prefixEqEvent q) :
    (ofTree W).prefixes ((ofTree W).atomOf ρ) = q := by
  obtain ⟨q', hq0, hq1, hq2⟩ :
      ∃ q', (ofTree W).prefixes ((ofTree W).atomOf ρ) = q' ∧ q' ∈ W.1.prefixes
        ∧ prefixEqEvent q' = ((ofTree W).atomOf ρ).1 :=
    ⟨_, rfl, BoundedFootprintPsp.ofTree_prefixes_mem _,
      BoundedFootprintPsp.prefixEqEvent_ofTree_prefixes _⟩
  rw [hq0]
  have hρ' : ρ ∈ prefixEqEvent q' := by
    rw [hq2]; exact ProbSpace.BoundedFootprintPsp.mem_atomOf
  rcases prefix_or_prefix_of_mem hρ hρ' with h | h
  · exact (prefixFree W.1 hq hq1 h).symm
  · exact prefixFree W.1 hq1 hq h

/-- The unit footprint's one atom carries all the mass, so nothing is pruned. -/
lemma prunePrograms_one (programs : (1 : BoundedFootprintPsp).atoms → BernoulliM α) :
    prunePrograms 1 ProbSpace.BoundedFootprintPsp.valid_one programs = programs := by
  funext X
  unfold prunePrograms
  rw [ite_eq_right]
  have hX : X.1 = Set.univ := X.2
  rw [hX]
  rw [measure_univ]
  exact one_ne_zero

/-- The unit footprint has a single atom, read to depth `0`, so `toTree` stops at the root:
the whole program sits at a single leaf. -/
lemma toTree_one (m : BernoulliM α) :
    toTree (1 : BoundedFootprintPsp) (fun _ ↦ m) = ProbTree.leaf m := by
  rw [toTree, toTree.go]
  rw [dite_eq_left (⟨⟨Set.univ, rfl⟩, List.prefix_refl _⟩ :
    ∃ X : (1 : BoundedFootprintPsp).atoms, (1 : BoundedFootprintPsp).prefixes X <+: [])]

/-- The unit space's measure, moved onto a one-leaf tree's σ-algebra. -/
noncomputable def rootMeasure (m : BernoulliM α) : Measure[(ProbTree.leaf m).ms] Ω :=
  (ProbSpace.ValidPSp.toPSpace
    ⟨(1 : BoundedFootprintPsp).psp, ProbSpace.BoundedFootprintPsp.valid_one⟩).μ.cast
      (ProbTree.leaf m).ms

/-- The whole program at the root of a one-leaf tree, carrying the unit space's measure:
where `bigStep` starts from when the footprint is the unit, which is what `interp_psp`
passes it. -/
@[reducible, expose]
noncomputable def rootTree (m : BernoulliM α) : TreeWithMeasure α :=
  ⟨ProbTree.leaf m, rootMeasure m⟩

@[simp]
lemma rootTree_fst (m : BernoulliM α) : (rootTree m).1 = ProbTree.leaf m := by rfl

/-- A leaf has read nothing, so its σ-algebra is trivial and the cast off the unit space
keeps the total mass. -/
lemma rootTree_univ (m : BernoulliM α) : (rootTree m).2 Set.univ = 1 := by
  let P := ProbSpace.ValidPSp.toPSpace
    ⟨(1 : BoundedFootprintPsp).psp, ProbSpace.BoundedFootprintPsp.valid_one⟩
  have hf : Measurable[P.ms, (ProbTree.leaf m).ms] id := by
    rw [ProbTree.ms_leaf]
    exact measurable_iff_comap_le.2 (by rw [MeasurableSpace.comap_bot]; exact bot_le)
  exact (ProbTree.map!_univ hf P.μ).trans measure_univ

instance rootTree_isProbabilityMeasure (m : BernoulliM α) :
    IsProbabilityMeasure (rootTree m).2 :=
  ⟨rootTree_univ m⟩

/-- `outputPSp` on an explicit pair. -/
lemma outputPSp_mk {b : BoundedFootprintPsp} (f : b.atoms → α) :
    outputPSp ⟨b, f⟩ = PSp.map (fun ρ ↦ f (b.atomOf ρ)) b.psp := by rfl

/-- The body of `bigStep`, with the tree it ran to abstracted.  Stating it this way is what
lets `outputPSp_interp` rewrite `toTree` away: the tree appears in the type of `ofTree`'s
instance argument, so it cannot be rewritten in place. -/
lemma outputPSp_bigStep_body (W : TreeWithMeasure α) (hW : IsProbabilityMeasure W.2)
    (hd : W.1.done = true) {t : ProbTree α} {μ : Measure[t.ms] Ω} [hμ : IsProbabilityMeasure μ]
    (hWt : W = ⟨t, μ⟩) {g : Ω → α} (hg : ProbTree.Reports t g) :
    outputPSp (⟨@ofTree α W hW, fun X ↦ (W.1.followTape ((@ofTree α W hW).prefixes X)).get
        (followTape_isSome hd (BoundedFootprintPsp.ofTree_prefixes_mem X))⟩
        : Σ b : BoundedFootprintPsp, b.atoms → α)
      = .some (PSpace.map g (⟨⟨t.ms, μ⟩, hμ⟩ : PSpace Ω)) := by
  subst hWt
  have := hW
  have hval : ∀ ρ : Ω, ∀ h : (t.followTape ((@ofTree α ⟨t, μ⟩ hW).prefixes
        ((@ofTree α ⟨t, μ⟩ hW).atomOf ρ))).isSome,
      (t.followTape ((@ofTree α ⟨t, μ⟩ hW).prefixes
        ((@ofTree α ⟨t, μ⟩ hW).atomOf ρ))).get h = g ρ := by
    intro ρ h
    obtain ⟨q, hq, hρq⟩ := exists_prefix_mem t ρ
    apply Option.some_injective
    rw [Option.some_get, choose_atomOf_eq (W := ⟨t, μ⟩) hq hρq]
    exact hg q hq ρ hρq
  rw [outputPSp_mk]
  simp only [hval]
  exact PSp.map_some _ _

/-- **The interpretation of a program**, in terms of the finished tree it runs to: if
`fixpoint` takes `m` to `t` carrying `μ`, and `t` reports `g`, then `m`'s output space is
`μ` pushed forward along `g`. -/
lemma outputPSp_interp [Inhabited α] (m : BernoulliM α)
    {t : ProbTree α} {μ : Measure[t.ms] Ω} [hμ : IsProbabilityMeasure μ]
    (hW : fixpoint (rootTree m) = ⟨t, μ⟩) {g : Ω → α} (hg : ProbTree.Reports t g) :
    outputPSp (interp_psp m) = .some (PSpace.map g (⟨⟨t.ms, μ⟩, hμ⟩ : PSpace Ω)) := by
  rw [interp_psp_def, bigStep, dite_eq_left ProbSpace.BoundedFootprintPsp.valid_one]
  refine outputPSp_bigStep_body _ _ fixpoint_done ?_ hg
  rw [prunePrograms_one, toTree_one]
  exact hW

/-! ### Identifying the pushforward -/

/-- A reported value's pushforward is pinned down by its point masses. -/
lemma map_eq_of_singletons {β : Type} [Countable β] {t : ProbTree α} {μ : Measure[t.ms] Ω}
    [hμ : IsProbabilityMeasure μ] {g : Ω → β}
    (hmeas : ∀ S : Set β, MeasurableSet[t.ms] (g ⁻¹' S))
    {P : PSpace β} (hP : P.ms = ⊤) (h : ∀ a, μ (g ⁻¹' {a}) = P.μ {a}) :
    PSpace.map g (⟨⟨t.ms, μ⟩, hμ⟩ : PSpace Ω) = P := by
  have hms := PSpace.map_ms_eq_top (p := (⟨⟨t.ms, μ⟩, hμ⟩ : PSpace Ω)) (f := g)
    (fun S ↦ by rw [PSpace.ms_mk]; exact hmeas S)
  refine PSpace.ext_of_ms_top hms hP (fun a ↦ ?_)
  exact (PSpace.map_apply g _ (by rw [hms]; exact MeasurableSpace.measurableSet_top)).trans
    ((PSpace.μ_mk_apply _ _ _).trans (h a))

/-- Two programs are indistinguishable as soon as their point masses agree. -/
lemma map_eq_map_of_singletons {α' β : Type} [Countable β]
    {t : ProbTree α} {μ : Measure[t.ms] Ω} [hμ : IsProbabilityMeasure μ] {g : Ω → β}
    {t' : ProbTree α'} {μ' : Measure[t'.ms] Ω} [hμ' : IsProbabilityMeasure μ'] {g' : Ω → β}
    (hmeas : ∀ S : Set β, MeasurableSet[t.ms] (g ⁻¹' S))
    (hmeas' : ∀ S : Set β, MeasurableSet[t'.ms] (g' ⁻¹' S))
    (h : ∀ a, μ (g ⁻¹' {a}) = μ' (g' ⁻¹' {a})) :
    PSpace.map g (⟨⟨t.ms, μ⟩, hμ⟩ : PSpace Ω)
      = PSpace.map g' (⟨⟨t'.ms, μ'⟩, hμ'⟩ : PSpace Ω) := by
  have hms := PSpace.map_ms_eq_top (p := (⟨⟨t.ms, μ⟩, hμ⟩ : PSpace Ω)) (f := g)
    (fun S ↦ by rw [PSpace.ms_mk]; exact hmeas S)
  have hms' := PSpace.map_ms_eq_top (p := (⟨⟨t'.ms, μ'⟩, hμ'⟩ : PSpace Ω)) (f := g')
    (fun S ↦ by rw [PSpace.ms_mk]; exact hmeas' S)
  refine PSpace.ext_of_ms_top hms hms' (fun a ↦ ?_)
  exact (PSpace.map_apply g _ (S := {a})
      (by rw [hms]; exact MeasurableSpace.measurableSet_top)).trans
    ((PSpace.μ_mk_apply _ _ _).trans ((h a).trans ((PSpace.μ_mk_apply _ _ _).symm.trans
      (PSpace.map_apply g' _ (S := {a})
        (by rw [hms']; exact MeasurableSpace.measurableSet_top)).symm)))

lemma bernoulli_μ_singleton (p : I) (b : Bool) :
    (PSpace.bernoulli p).μ {b} = ProbTree.flipWeight p b := by
  cases b
  · exact PSpace.bernoulli_μ_false
  · exact PSpace.bernoulli_μ_true

lemma preimage_head (a : Bool) : (fun ρ : Ω ↦ ρ 0) ⁻¹' {a} = ProbTree.prefixEqEvent [a] := by
  ext ρ; simp [ProbTree.mem_prefixEqEvent_singleton]

lemma preimage_pair (x y : Bool) :
    (fun ρ : Ω ↦ (ρ 0, ρ 1)) ⁻¹' {(x, y)} = ProbTree.prefixEqEvent [x, y] := by
  ext ρ; simp [ProbTree.mem_prefixEqEvent_pair, Prod.ext_iff]

/-! ### One flip -/

/-- Peeling the first flip off the root. -/
lemma step_rootTree_liftBind (a : BernoulliPFunctor.A)
    (c : BernoulliPFunctor.B a → BernoulliM α) :
    step (rootTree (PFunctor.FreeM.liftBind a c))
      = ⟨.node (.leaf (c true)) (.leaf (c false)), flipMeasure _ a.1⟩ := by
  have h : step (rootTree (PFunctor.FreeM.liftBind a c))
      = ⟨.node (.leaf (c true)) (.leaf (c false)),
         (rootTree (PFunctor.FreeM.liftBind a c)).2 Set.univ • flipMeasure _ a.1⟩ :=
    ProbTree.step'_leaf_liftBind [] a c _
  rw [h, measure_univ, one_smul]

/-- The tree a single flip runs to, reporting `v b` on the `b` branch. -/
abbrev oneFlipTree (v : Bool → α) : ProbTree α :=
  .node (.leaf (.pure (v true))) (.leaf (.pure (v false)))

lemma fixpoint_oneFlip (v : Bool → α) (p : I) :
    fixpoint (rootTree (PFunctor.FreeM.liftBind (BernoulliOps.Flip p) (fun b ↦ .pure (v b))))
      = ⟨oneFlipTree v, flipMeasure (oneFlipTree v).ms p⟩ := by
  rw [ProbTree.fixpoint_of_not_done rfl, step_rootTree_liftBind, ProbTree.fixpoint_of_done rfl]

lemma reports_oneFlipTree (v : Bool → α) :
    ProbTree.Reports (oneFlipTree v) (fun ρ : Ω ↦ v (ρ 0)) := by
  intro q hq ρ hρ
  rcases ProbTree.mem_prefixes_node_leaf.mp hq with rfl | rfl <;>
    rw [ProbTree.mem_prefixEqEvent_singleton] at hρ <;> simp only [hρ] <;> rfl

/-! ### Two flips -/

/-- The tree two flips run to, reporting `v b₀ b₁`. -/
abbrev twoFlipTree (v : Bool → Bool → α) : ProbTree α :=
  .node (oneFlipTree (v true)) (oneFlipTree (v false))

/-- The measure for two flips, of biases `p` then `q`, put on that tree. -/
noncomputable def twoFlipMeasure (v : Bool → Bool → α) (p q : I) :
    Measure[(twoFlipTree v).ms] Ω :=
  joinMeasure (ProbTree.flipWeight p true • flipMeasure (oneFlipTree (v true)).ms q)
              (ProbTree.flipWeight p false • flipMeasure (oneFlipTree (v false)).ms q)

instance twoFlipMeasure_isProbabilityMeasure {v : Bool → Bool → α} {p q : I} :
    IsProbabilityMeasure (twoFlipMeasure v p q) where
  measure_univ := by
    rw [twoFlipMeasure, joinMeasure_univ, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ProbTree.flipWeight_add]

lemma fixpoint_twoFlips (v : Bool → Bool → α) (p q : I) :
    fixpoint (rootTree (PFunctor.FreeM.liftBind (BernoulliOps.Flip p)
        (fun b₀ ↦ PFunctor.FreeM.liftBind (BernoulliOps.Flip q) (fun b₁ ↦ .pure (v b₀ b₁)))))
      = ⟨twoFlipTree v, twoFlipMeasure v p q⟩ := by
  rw [ProbTree.fixpoint_of_not_done rfl, step_rootTree_liftBind,
    ProbTree.fixpoint_of_not_done rfl, step, ProbTree.step'_node,
    ProbTree.step'_leaf_liftBind _ (BernoulliOps.Flip q) _ _,
    ProbTree.step'_leaf_liftBind _ (BernoulliOps.Flip q) _ _, ProbTree.fixpoint_of_done rfl,
    branchMeasure_univ, branchMeasure_univ,
    ProbTree.flipMeasure_apply_singleton p true (measurableSet_prefixEqEvent_singleton true),
    ProbTree.flipMeasure_apply_singleton p false (measurableSet_prefixEqEvent_singleton false)]
  rfl

lemma reports_twoFlipTree (v : Bool → Bool → α) :
    ProbTree.Reports (twoFlipTree v) (fun ρ : Ω ↦ v (ρ 0) (ρ 1)) := by
  intro s hs ρ hρ
  rcases ProbTree.mem_prefixes_node_iff.mp hs with ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩ <;>
    rcases ProbTree.mem_prefixes_node_leaf.mp hs' with rfl | rfl <;>
    rw [ProbTree.mem_prefixEqEvent_pair] at hρ <;> simp only [hρ.1, hρ.2] <;> rfl

lemma mem_prefixes_twoFlipTree {v : Bool → Bool → α} {b₀ b₁ : Bool} :
    [b₀, b₁] ∈ (twoFlipTree v).prefixes := by
  rw [ProbTree.mem_prefixes_node_iff]
  cases b₀ <;> cases b₁ <;> simp [ProbTree.prefixes]

lemma twoFlipMeasure_apply (v : Bool → Bool → α) (p q : I) (b₀ b₁ : Bool) :
    twoFlipMeasure v p q (ProbTree.prefixEqEvent [b₀, b₁])
      = ProbTree.flipWeight p b₀ * ProbTree.flipWeight q b₁ := by
  rw [twoFlipMeasure,
    ProbTree.joinMeasure_apply_cons _ _ b₀ (q := [b₁])
      (by cases b₀ <;> cases b₁ <;> simp [ProbTree.prefixes])]
  cases b₀ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, smul_apply, smul_eq_mul] <;>
    rw [ProbTree.flipMeasure_apply_singleton q b₁ (measurableSet_prefixEqEvent_singleton b₁)]

/-! ### Peeling the first flip off a program

The equations above run a program of *known* shape.  To run one given by a recursion, the
tree has to be taken apart one flip at a time instead: `fixpoint_rootTree_liftBind` says the
whole run is the node of the two continuations' runs, each scaled by that flip's weight. -/

/-- The result of running a program is a probability measure. -/
lemma isProbabilityMeasure_of_fixpoint {m : BernoulliM α} {t : ProbTree α} {μ : Measure[t.ms] Ω}
    (h : fixpoint (rootTree m) = ⟨t, μ⟩) : IsProbabilityMeasure μ := by
  have hinst : IsProbabilityMeasure (fixpoint (rootTree m)).2 := inferInstance
  rw [h] at hinst
  exact hinst

lemma fixpoint_rootTree_pure (a : α) :
    fixpoint (rootTree (PFunctor.FreeM.pure a : BernoulliM α))
      = ⟨.leaf (.pure a), (rootTree (PFunctor.FreeM.pure a : BernoulliM α)).2⟩ :=
  fixpoint_of_done rfl

lemma reports_leaf_pure (a : α) :
    ProbTree.Reports (ProbTree.leaf (PFunctor.FreeM.pure a : BernoulliM α)) (fun _ ↦ a) := by
  intro q hq ρ _
  rw [ProbTree.mem_prefixes_leaf.mp hq]
  rfl

/-- A node whose two halves carry scaled measures: `fixpoint` scales right through. -/
lemma fixpoint_node_smul {lt rt : ProbTree α} (kt kf : ℝ≥0∞)
    {νt : Measure[lt.ms] Ω} {νf : Measure[rt.ms] Ω}
    (ν : Measure[(ProbTree.node lt rt).ms] Ω)
    (hT : branchMeasure (l := lt) (r := rt) true ν = kt • νt)
    (hF : branchMeasure (l := lt) (r := rt) false ν = kf • νf) :
    fixpoint ⟨.node lt rt, ν⟩
      = ⟨.node (fixpoint ⟨lt, νt⟩).1 (fixpoint ⟨rt, νf⟩).1,
         joinMeasure (kt • (fixpoint ⟨lt, νt⟩).2) (kf • (fixpoint ⟨rt, νf⟩).2)⟩ := by
  rw [fixpoint_node, hT, hF, fixpoint_smul, fixpoint_smul]

/-- **Peeling the first flip.**  A program that starts with a flip runs to the node of what
its two continuations run to, each branch scaled by that flip's weight. -/
lemma fixpoint_rootTree_liftBind (a : BernoulliPFunctor.A)
    (c : BernoulliPFunctor.B a → BernoulliM α) :
    fixpoint (rootTree (PFunctor.FreeM.liftBind a c))
      = ⟨.node (fixpoint (rootTree (c true))).1 (fixpoint (rootTree (c false))).1,
         joinMeasure (ProbTree.flipWeight a.1 true • (fixpoint (rootTree (c true))).2)
                     (ProbTree.flipWeight a.1 false • (fixpoint (rootTree (c false))).2)⟩ := by
  have hb : ∀ b : Bool,
      (ProbTree.flipWeight a.1 b • (rootTree (c b)).2) Set.univ = ProbTree.flipWeight a.1 b := by
    intro b
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hT : branchMeasure (l := ProbTree.leaf (c true)) (r := ProbTree.leaf (c false)) true
      (flipMeasure (ProbTree.node (ProbTree.leaf (c true)) (ProbTree.leaf (c false))).ms a.1)
      = ProbTree.flipWeight a.1 true • (rootTree (c true)).2 := by
    refine measure_leaf_ext ?_
    rw [branchMeasure_univ, ProbTree.flipMeasure_apply_singleton a.1 true
      (measurableSet_prefixEqEvent_singleton true)]
    exact (hb true).symm
  have hF : branchMeasure (l := ProbTree.leaf (c true)) (r := ProbTree.leaf (c false)) false
      (flipMeasure (ProbTree.node (ProbTree.leaf (c true)) (ProbTree.leaf (c false))).ms a.1)
      = ProbTree.flipWeight a.1 false • (rootTree (c false)).2 := by
    refine measure_leaf_ext ?_
    rw [branchMeasure_univ, ProbTree.flipMeasure_apply_singleton a.1 false
      (measurableSet_prefixEqEvent_singleton false)]
    exact (hb false).symm
  refine (fixpoint_step (rootTree _)).trans ?_
  rw [step_rootTree_liftBind]
  exact fixpoint_node_smul _ _ _ hT hF

/-- `fixpoint_rootTree_liftBind` with the two continuations named. -/
lemma fixpoint_rootTree_liftBind₂ (a : BernoulliPFunctor.A)
    (c : BernoulliPFunctor.B a → BernoulliM α) (ct cf : BernoulliM α)
    (hct : c true = ct) (hcf : c false = cf) :
    fixpoint (rootTree (PFunctor.FreeM.liftBind a c))
      = ⟨.node (fixpoint (rootTree ct)).1 (fixpoint (rootTree cf)).1,
         joinMeasure (ProbTree.flipWeight a.1 true • (fixpoint (rootTree ct)).2)
                     (ProbTree.flipWeight a.1 false • (fixpoint (rootTree cf)).2)⟩ := by
  subst hct
  subst hcf
  exact fixpoint_rootTree_liftBind a c

end Reading

/-! ## Running a program that reads nothing

`toTree` turns the footprint into a tree with a leaf per atom, so it neither loses nor
invents σ-algebra: `toTree_ms_eq`.  If on top of that the tree is already `done` -- which is
exactly the case for the constant program `pure x` -- `fixpoint` is the identity, so the run
hands the footprint's space straight back (`bigStep_psp_of_done`) and every atom reports `x`
(`result_bigStep_of_done`).  Together these are what `WP_PURE` needs. -/

section Pure

open ProbSpace MeasureTheory ProbTree BoundedFootprintPsp

variable {α : Type}

/-- Every atom's prefix really is a root-to-leaf path of the tree: `toTree.go` stops only
once it has reached one, and it does reach every one. -/
lemma toTree_go_mem_prefixes (bfpsp : BoundedFootprintPsp)
    (programs : bfpsp.atoms → BernoulliM α) (path : BoolSeq) (X : bfpsp.atoms) :
    path <+: bfpsp.prefixes X →
    (bfpsp.prefixes X).drop path.length ∈ (toTree.go bfpsp programs path).prefixes := by
  induction path using toTree.go.induct bfpsp with
  | case1 path leafy =>
    intro h
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    obtain ⟨Y, hY⟩ := leafy
    have hYX : Y = X := by
      by_contra hne
      exact bfpsp.pathInTreeValid Y X hne (hY.trans h)
    subst hYX
    have heq : path = bfpsp.prefixes Y :=
      h.eq_of_length (le_antisymm h.length_le hY.length_le)
    rw [← heq, List.drop_length]
    simp
  | case2 path leafy ihl ihr =>
    intro h
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    obtain ⟨t, ht⟩ := h
    have hne : t ≠ [] := by
      rintro rfl
      exact leafy ⟨X, by simp at ht; rw [← ht]⟩
    obtain ⟨b, t', rfl⟩ : ∃ b t', t = b :: t' := by
      cases t with
      | nil => exact absurd rfl hne
      | cons b t' => exact ⟨b, t', rfl⟩
    have hpre : path ++ [b] <+: bfpsp.prefixes X := ⟨t', by rw [← ht]; simp⟩
    have hdrop : (bfpsp.prefixes X).drop path.length = b :: t' := by rw [← ht]; simp
    have hdrop' : (bfpsp.prefixes X).drop (path ++ [b]).length = t' := by rw [← ht]; simp
    rw [hdrop]
    refine mem_prefixes_node b ?_
    cases b
    · simpa [← hdrop'] using ihr hpre
    · simpa [← hdrop'] using ihl hpre

lemma mem_prefixes_toTree (bfpsp : BoundedFootprintPsp)
    (programs : bfpsp.atoms → BernoulliM α) (X : bfpsp.atoms) :
    bfpsp.prefixes X ∈ (toTree bfpsp programs).prefixes := by
  rw [toTree]
  simpa using toTree_go_mem_prefixes bfpsp programs [] X List.nil_prefix

/-- The tree's σ-algebra is exactly the footprint's: `toTree_ms_le` is one inclusion, and
every atom is the event of its own prefix, which the tree has. -/
lemma toTree_ms_eq (bfpsp : BoundedFootprintPsp) (programs : bfpsp.atoms → BernoulliM α) :
    (toTree bfpsp programs).ms = MeasurableSpace.generateFrom bfpsp.atoms := by
  refine le_antisymm (toTree_ms_le bfpsp programs) (MeasurableSpace.generateFrom_le ?_)
  intro S hS
  rw [show S = _ from atom_eq_prefixEqEvent bfpsp ⟨S, hS⟩]
  exact measurableSet_prefixEqEvent (mem_prefixes_toTree bfpsp programs ⟨S, hS⟩)

/-- A tree whose every leaf is `pure x` has nothing left to run. -/
lemma toTree_go_pure_done (bfpsp : BoundedFootprintPsp) (x : α) (path : BoolSeq) :
    (toTree.go bfpsp (fun _ ↦ (.pure x : BernoulliM α)) path).done = true := by
  induction path using toTree.go.induct bfpsp with
  | case1 path leafy =>
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    rfl
  | case2 path leafy ihl ihr =>
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte, ProbTree.done, Bool.and_eq_true]
    exact ⟨ihl, ihr⟩

lemma toTree_pure_done (bfpsp : BoundedFootprintPsp) (x : α) :
    (toTree bfpsp (fun _ ↦ (.pure x : BernoulliM α))).done = true := by
  rw [toTree]; exact toTree_go_pure_done bfpsp x []

/-- Every root-to-leaf path of such a tree reports `x`. -/
lemma followTape_toTree_go_pure (bfpsp : BoundedFootprintPsp) (x : α) (path : BoolSeq) :
    ∀ q ∈ (toTree.go bfpsp (fun _ ↦ (.pure x : BernoulliM α)) path).prefixes,
      (toTree.go bfpsp (fun _ ↦ (.pure x : BernoulliM α)) path).followTape q = some x := by
  induction path using toTree.go.induct bfpsp with
  | case1 path leafy =>
    intro q _
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    rfl
  | case2 path leafy ihl ihr =>
    intro q hq
    rw [toTree.go] at hq ⊢
    simp only [leafy, ↓reduceDIte] at hq ⊢
    rcases ProbTree.mem_prefixes_node_iff.mp hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · exact ihl q' hq'
    · exact ihr q' hq'

lemma reports_toTree_pure (bfpsp : BoundedFootprintPsp) (x : α) :
    ProbTree.Reports (toTree bfpsp (fun _ ↦ (.pure x : BernoulliM α))) (fun _ ↦ x) := by
  intro q hq ρ _
  rw [toTree] at hq ⊢
  exact followTape_toTree_go_pure bfpsp x [] q hq

/-- `ofTree`'s space, with the tree it was built from named: the instance argument sits in
`W`'s type, so it cannot be rewritten in place. -/
lemma ofTree_psp [Inhabited α] (W : TreeWithMeasure α) (hW : IsProbabilityMeasure W.2)
    {t : ProbTree α} {μ : Measure[t.ms] Ω} [hμ : IsProbabilityMeasure μ] (hWt : W = ⟨t, μ⟩) :
    (@ofTree α W hW).psp = .some ⟨⟨t.ms, μ⟩, hμ⟩ := by
  subst hWt; rfl

/-- **Running a finished program leaves the footprint's space alone.** -/
lemma bigStep_psp_of_done [Inhabited α] (bfpsp : BoundedFootprintPsp)
    (programs : bfpsp.atoms → BernoulliM α) (valid : ✓bfpsp.psp)
    (hdone : (toTree bfpsp (prunePrograms bfpsp valid programs)).done = true) :
    (bigStep bfpsp programs).1.psp = bfpsp.psp := by
  set P : PSpace Ω := ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩ with hP
  have hms : (toTree bfpsp (prunePrograms bfpsp valid programs)).ms = P.ms := by
    rw [toTree_ms_eq, hP, bfpsp.sigmaAgrees valid]
  have hsome : bfpsp.psp = .some P := ValidPSp.eq_some_toPSpace valid
  rw [bigStep, dite_eq_left valid]
  refine Eq.trans (ofTree_psp _ _ (ProbTree.fixpoint_of_done hdone)) (Eq.trans ?_ hsome.symm)
  congr 1
  exact PSpace.ext_ms ((PSpace.ms_mk _ _).trans hms)
    (fun E hE ↦ (PSpace.μ_mk_apply _ _ _).trans
      (Measure.le_preserves_measure (h := le_of_eq hms) (μ := P.μ)
        (hu := by rwa [PSpace.ms_mk] at hE)))

/-- The value a finished run reports, with the tree it ran to named. -/
lemma result_bigStep_body [Inhabited α] (W : TreeWithMeasure α)
    (hW : IsProbabilityMeasure W.2) (hd : W.1.done = true) {g : Ω → α}
    (hg : ProbTree.Reports W.1 g) :
    result (⟨@ofTree α W hW, fun X ↦ (W.1.followTape ((@ofTree α W hW).prefixes X)).get
        (followTape_isSome hd (BoundedFootprintPsp.ofTree_prefixes_mem X))⟩
      : Σ b : BoundedFootprintPsp, b.atoms → α) = g := by
  funext ρ
  show (W.1.followTape ((@ofTree α W hW).prefixes ((@ofTree α W hW).atomOf ρ))).get _ = g ρ
  obtain ⟨q, hq, hρq⟩ := ProbTree.exists_prefix_mem W.1 ρ
  apply Option.some_injective
  rw [Option.some_get, @choose_atomOf_eq α W hW q hq ρ hρq]
  exact hg q hq ρ hρq

lemma result_bigStep_of_done [Inhabited α] (bfpsp : BoundedFootprintPsp)
    (programs : bfpsp.atoms → BernoulliM α) (valid : ✓bfpsp.psp)
    (hdone : (toTree bfpsp (prunePrograms bfpsp valid programs)).done = true) {g : Ω → α}
    (hg : ProbTree.Reports (toTree bfpsp (prunePrograms bfpsp valid programs)) g) :
    result (bigStep bfpsp programs) = g := by
  rw [bigStep, dite_eq_left valid]
  refine result_bigStep_body _ _ ProbTree.fixpoint_done ?_
  rwa [congrArg Sigma.fst (ProbTree.fixpoint_of_done hdone)]

/-- `pure x` does not touch the footprint. -/
lemma run_pure_psp [Inhabited α] {m : Type → Type} [Monad m] [LawfulBernoulliInterpretable m]
    (x : α) (μ₀ : BoundedFootprintPsp) (valid : ✓μ₀.psp) :
    (run (pure x : m α) μ₀).1.psp = μ₀.psp := by
  rw [run]
  simp only [LawfulBernoulliInterpretable.interp_pure]
  exact bigStep_psp_of_done μ₀ _ valid
    (by rw [prunePrograms_pure]; exact toTree_pure_done μ₀ x)

/-- `pure x` reports `x`, whatever the tape. -/
lemma result_run_pure [Inhabited α] {m : Type → Type} [Monad m]
    [LawfulBernoulliInterpretable m] (x : α) (μ₀ : BoundedFootprintPsp) (valid : ✓μ₀.psp) :
    result (run (pure x : m α) μ₀) = fun _ ↦ x := by
  rw [run]
  simp only [LawfulBernoulliInterpretable.interp_pure]
  exact result_bigStep_of_done μ₀ _ valid
    (by rw [prunePrograms_pure]; exact toTree_pure_done μ₀ x)
    (by rw [prunePrograms_pure]; exact reports_toTree_pure μ₀ x)

/-- The value a run reports is constant on the atoms of the space it lands in, so its
preimages are measurable there: each is a union of atoms, and there are finitely many. -/
lemma result_measurableSet (W : TreeWithMeasure α) (hW : IsProbabilityMeasure W.2)
    (f : (@ofTree α W hW).atoms → α) (S : Set α) :
    MeasurableSet[W.1.ms]
      (result (⟨@ofTree α W hW, f⟩ : Σ b : BoundedFootprintPsp, b.atoms → α) ⁻¹' S) := by
  have hEq : result (⟨@ofTree α W hW, f⟩ : Σ b : BoundedFootprintPsp, b.atoms → α) ⁻¹' S
      = ⋃ (X : (@ofTree α W hW).atoms) (_ : f X ∈ S), X.1 := by
    ext ρ
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      exact ⟨(@ofTree α W hW).atomOf ρ, h, mem_atomOf⟩
    · rintro ⟨X, hX, hρ⟩
      show f ((@ofTree α W hW).atomOf ρ) ∈ S
      rw [atomOf_eq]
      exact hX
      assumption
  have hfin : (@ofTree α W hW).atoms.Finite :=
    Set.Finite.image _ (Finset.finite_toSet W.1.prefixes)
  have : Countable (@ofTree α W hW).atoms := hfin.countable.to_subtype
  rw [hEq]
  exact MeasurableSet.iUnion fun X ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSpace.measurableSet_generateFrom X.2

end Pure

/-! ## Running a program from an arbitrary footprint

`flip_dist` and friends run a program from the *unit* footprint, which is all `interp_psp`
needs.  `wp` quantifies over every footprint, so what is needed here is a program run from an
arbitrary one.

`toTree` puts a copy of the program at each atom that carries mass (`prunePrograms`), so what
the run produces is, at each such atom, the same tree carrying the same law.  `run_const`
records the consequences: the output space refines the input (`ms_le_fixpoint`) and leaves
its measure alone (`fixpoint_preserves`), the value reported is `leafValue`, and that value is
distributed as the program's own law **independently of everything the footprint could
already measure** (`fixpoint_pruned_inter`).  The last is what lets a program's result be
owned alongside a frame. -/

namespace ProbTree

section Program

open ProbSpace MeasureTheory unitInterval BoundedFootprintPsp

noncomputable section

variable {α : Type}

/-- Tapes agreeing with a longer prefix agree with a shorter one. -/
lemma prefixEqEvent_mono {q q' : BoolSeq} (h : q <+: q') :
    prefixEqEvent q' ⊆ prefixEqEvent q := by
  intro ρ hρ i
  have hi : i.1 < q'.length := lt_of_lt_of_le i.2 h.length_le
  rw [hρ ⟨i.1, hi⟩]
  exact (h.getElem i.2).symm

/-- A path splits into its two one-bit extensions. -/
lemma prefixEqEvent_split (q : BoolSeq) :
    prefixEqEvent q = prefixEqEvent (q ++ [true]) ∪ prefixEqEvent (q ++ [false]) := by
  refine Set.Subset.antisymm (fun ρ hρ ↦ ?_) (Set.union_subset
    (prefixEqEvent_mono (List.prefix_append _ _)) (prefixEqEvent_mono (List.prefix_append _ _)))
  have hmem : ∀ b : Bool, ρ q.length = b → ρ ∈ prefixEqEvent (q ++ [b]) := by
    intro b hb i
    rcases lt_or_ge i.1 q.length with hi | hi
    · rw [hρ ⟨i.1, hi⟩]
      simp [List.getElem_append_left hi]
    · have hlen : i.1 = q.length := by have := i.2; simp at this; omega
      have hval : (q ++ [b])[i] = b := by simp [Fin.getElem_fin, hlen]
      rw [hval, hlen]
      exact hb
  cases hb : ρ q.length
  · exact Or.inr (hmem false hb)
  · exact Or.inl (hmem true hb)

/-- Equal trees-with-measure assign equal mass; stated so that `step'`'s and `fixpoint`'s
equations can be used without rewriting under the measure's dependent type. -/
lemma measure_congr_tree {α : Type} {W W' : TreeWithMeasure α} (h : W = W') (G : Set Ω) :
    W.2 G = W'.2 G :=
  congrArg (fun V : TreeWithMeasure α ↦ V.2 G) h

/-- `ofTree`'s space, read off directly. -/
lemma ofTree_psp' {α : Type} [Inhabited α] (W : TreeWithMeasure α)
    (hW : IsProbabilityMeasure W.2) :
    (@ofTree α W hW).psp = .some ⟨⟨W.1.ms, W.2⟩, hW⟩ := by rfl

/-- A step from a valid footprint lands in a defined space. -/
lemma bigStep_valid {α : Type} [Inhabited α] (bfpsp : BoundedFootprintPsp)
    (programs : bfpsp.atoms → BernoulliM α) (valid : ✓bfpsp.psp) :
    ✓(bigStep bfpsp programs).1.psp := by
  rw [bigStep, dite_eq_left valid, ofTree_psp']
  exact Option.some_ne_none _

/-- The flip weights are the Bernoulli weights. -/
lemma flipWeight_eq_bernoulliWeights (p : I) (b : Bool) :
    flipWeight p b = bernoulliWeights p b := by
  rw [bernoulliWeights_apply, flipWeight]
  cases b <;> rfl

/-- Running a program from a leaf reports `runValue`. -/
lemma reports_fixpoint_rootTree (m : BernoulliM α) :
    Reports (fixpoint (rootTree m)).1 (runValue m) := by
  induction m with
  | pure a =>
    rw [fixpoint_rootTree_pure]
    exact reports_leaf_pure a
  | liftBind op c ih =>
    rw [fixpoint_rootTree_liftBind op c]
    have h := reports_node (ih true) (ih false)
    refine fun q hq ρ hρ ↦ ?_
    have := h q hq ρ hρ
    rw [this]
    cases h0 : ρ 0 <;> simp [runValue, h0]

/-- **The closed run.**  The run of `m` from the unit footprint has the space of the fixpoint
of `m`'s root tree, and reports `runValue m`. -/
lemma run_one_spec [Inhabited α] (m : BernoulliM α) :
    ∃ (W : TreeWithMeasure α) (hW : IsProbabilityMeasure W.2), W = fixpoint (rootTree m) ∧
      (bigStep 1 (fun _ ↦ m)).1.psp = .some ⟨⟨W.1.ms, W.2⟩, hW⟩ ∧
      ∀ ρ, result (bigStep 1 (fun _ ↦ m)) ρ = runValue m ρ := by
  rw [bigStep, dite_eq_left ProbSpace.BoundedFootprintPsp.valid_one]
  refine ⟨_, _, ?h, rfl, congrFun (result_bigStep_body _ _ fixpoint_done ?hg)⟩
  case h =>
    rw [prunePrograms_one, toTree_one]
    rfl
  case hg =>
    rw [prunePrograms_one, toTree_one]
    exact reports_fixpoint_rootTree m

/-- A leaf carries a measure pinned down by its total mass, so running it is running the
program from the unit footprint, scaled. -/
lemma fixpoint_leaf (m : BernoulliM α) (ν : Measure[(ProbTree.leaf m).ms] Ω) :
    fixpoint ⟨ProbTree.leaf m, ν⟩
      = ⟨(fixpoint (rootTree m)).1, ν Set.univ • (fixpoint (rootTree m)).2⟩ := by
  have hν : ν = ν Set.univ • (rootTree m).2 := by
    refine measure_leaf_ext ?_
    rw [smul_apply, smul_eq_mul, rootTree_univ, mul_one]
  rw [show (⟨ProbTree.leaf m, ν⟩ : TreeWithMeasure α)
      = ⟨ProbTree.leaf m, ν Set.univ • (rootTree m).2⟩ from by rw [← hν],
    show (⟨ProbTree.leaf m, ν Set.univ • (rootTree m).2⟩ : TreeWithMeasure α)
      = ⟨(rootTree m).1, ν Set.univ • (rootTree m).2⟩ from rfl,
    fixpoint_smul]

/-- Splitting either leaves a path alone (at a finished leaf) or extends it by one bit. -/
lemma mem_prefixes_split_or :
    ∀ {t : ProbTree α} {q : BoolSeq}, q ∈ t.prefixes →
      q ∈ t.split.prefixes ∨ ∀ b : Bool, q ++ [b] ∈ t.split.prefixes := by
  intro t
  induction t with
  | leaf n =>
    intro q hq
    rw [mem_prefixes_leaf.mp hq]
    cases n with
    | pure a => exact Or.inl (by simp [ProbTree.split])
    | liftBind op c =>
      refine Or.inr fun b ↦ ?_
      simpa [ProbTree.split] using mem_prefixes_node_leaf.mpr (by cases b <;> simp)
  | node l r ihl ihr =>
    intro q hq
    rcases mem_prefixes_node_iff.mp hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
    · rcases ihl hq' with h | h
      · exact Or.inl (mem_prefixes_node true (by simpa using h))
      · exact Or.inr fun b ↦ mem_prefixes_node true (by simpa using h b)
    · rcases ihr hq' with h | h
      · exact Or.inl (mem_prefixes_node false (by simpa using h))
      · exact Or.inr fun b ↦ mem_prefixes_node false (by simpa using h b)

/-- Splitting only refines. -/
lemma ms_le_split (t : ProbTree α) : t.ms ≤ t.split.ms := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨q, hq, rfl⟩
  rcases mem_prefixes_split_or hq with h | h
  · exact measurableSet_prefixEqEvent h
  · rw [prefixEqEvent_split q]
    exact (measurableSet_prefixEqEvent (h true)).union (measurableSet_prefixEqEvent (h false))

/-- Running only refines. -/
lemma ms_le_fixpoint : ∀ (d : ℕ) (t : ProbTree α) (ν : Measure[t.ms] Ω), t.depth ≤ d →
    t.ms ≤ (fixpoint ⟨t, ν⟩).1.ms := by
  intro d
  induction d with
  | zero =>
    intro t ν hd
    rw [fixpoint_of_done (done_of_depth_eq_zero _ (Nat.le_zero.mp hd))]
  | succ d ih =>
    intro t ν hd
    by_cases hdone : t.done = true
    · rw [fixpoint_of_done hdone]
    · have hlt : (step ⟨t, ν⟩).1.depth ≤ d := by
        have h1 : (step ⟨t, ν⟩).1 = t.split := step_fst
        have := depth_split_lt t (by simpa using hdone)
        rw [h1]; omega
      rw [fixpoint_step ⟨t, ν⟩]
      refine le_trans (ms_le_split t) ?_
      rw [← show (step (⟨t, ν⟩ : TreeWithMeasure α)).1 = t.split from step_fst]
      exact ih (step ⟨t, ν⟩).1 (step ⟨t, ν⟩).2 hlt

lemma ms_le_fixpoint' (t : ProbTree α) (ν : Measure[t.ms] Ω) :
    t.ms ≤ (fixpoint ⟨t, ν⟩).1.ms :=
  ms_le_fixpoint t.depth t ν le_rfl

/-! ### Running does not disturb what was already known -/

lemma step'_preserves : ∀ (t : ProbTree α) (ν : Measure[t.ms] Ω) (path : BoolSeq)
    (E : Set Ω), MeasurableSet[t.ms] E → (step' path ⟨t, ν⟩).2 E = ν E := by
  intro t
  induction t with
  | leaf n =>
    intro ν path E hE
    rw [ms_leaf] at hE
    cases n with
    | pure a => exact measure_congr_tree (step'_leaf_pure path a ν) E
    | liftBind op c =>
      refine Eq.trans (measure_congr_tree (step'_leaf_liftBind path op c ν) E) ?_
      rcases MeasurableSpace.measurableSet_bot_iff.mp hE with rfl | rfl
      · show (ν Set.univ • flipMeasure _ op.1) _ = _
        simp
      · show (ν Set.univ • flipMeasure _ op.1) _ = _
        simp
  | node l r ihl ihr =>
    intro ν path E hE
    have hE' : MeasurableSet[(ProbTree.node (step' (path ++ [true])
        (⟨l, branchMeasure true ν⟩ : TreeWithMeasure α)).1
        (step' (path ++ [false]) (⟨r, branchMeasure false ν⟩ : TreeWithMeasure α)).1).ms] E := by
      rw [show ProbTree.node (step' (path ++ [true])
            (⟨l, branchMeasure true ν⟩ : TreeWithMeasure α)).1
          (step' (path ++ [false]) (⟨r, branchMeasure false ν⟩ : TreeWithMeasure α)).1
          = (ProbTree.node l r).split from by rw [step'_fst, step'_fst]; rfl]
      exact ms_le_split (ProbTree.node l r) E hE
    refine Eq.trans (measure_congr_tree (step'_node path ν) E) ?_
    show joinMeasure _ _ _ = _
    rw [joinMeasure_apply _ _ hE',
      ihl _ _ _ (by simpa using measurable_consFlip (l := l) (r := r) true hE),
      ihr _ _ _ (by simpa using measurable_consFlip (l := l) (r := r) false hE),
      ← joinMeasure_apply _ _ hE, joinMeasure_branchMeasure]

lemma fixpoint_preserves : ∀ (d : ℕ) (t : ProbTree α) (ν : Measure[t.ms] Ω), t.depth ≤ d →
    ∀ (E : Set Ω), MeasurableSet[t.ms] E → (fixpoint ⟨t, ν⟩).2 E = ν E := by
  intro d
  induction d with
  | zero =>
    intro t ν hd E hE
    rw [measure_congr_tree (fixpoint_of_done (done_of_depth_eq_zero _ (Nat.le_zero.mp hd))) E]
  | succ d ih =>
    intro t ν hd E hE
    by_cases hdone : t.done = true
    · rw [measure_congr_tree (fixpoint_of_done hdone) E]
    · have hlt : (step ⟨t, ν⟩).1.depth ≤ d := by
        have h1 : (step ⟨t, ν⟩).1 = t.split := step_fst
        have := depth_split_lt t (by simpa using hdone)
        rw [h1]; omega
      have hEs : MeasurableSet[(step (⟨t, ν⟩ : TreeWithMeasure α)).1.ms] E := by
        rw [show (step (⟨t, ν⟩ : TreeWithMeasure α)).1 = t.split from step_fst]
        exact ms_le_split t E hE
      rw [measure_congr_tree (fixpoint_step (⟨t, ν⟩ : TreeWithMeasure α)) E,
        ih (step ⟨t, ν⟩).1 (step ⟨t, ν⟩).2 hlt E hEs]
      exact step'_preserves t ν [] E hE

lemma fixpoint_preserves' {t : ProbTree α} (ν : Measure[t.ms] Ω) {E : Set Ω}
    (hE : MeasurableSet[t.ms] E) : (fixpoint ⟨t, ν⟩).2 E = ν E :=
  fixpoint_preserves t.depth t ν le_rfl E hE

/-! ### The law of a program -/

/-- **The law of a program**: the mass its own run puts on each value. -/
def lawOf (t : BernoulliM α) (a : α) : ℝ≥0∞ :=
  (fixpoint (rootTree t)).2 (runValue t ⁻¹' {a})

lemma lawOf_def (t : BernoulliM α) (a : α) :
    lawOf t a = (fixpoint (rootTree t)).2 (runValue t ⁻¹' {a}) := by
  rfl


lemma lawOf_pure (a a' : α) :
    lawOf (PFunctor.FreeM.pure a : BernoulliM α) a' = if a' = a then 1 else 0 := by
  unfold lawOf
  refine Eq.trans (measure_congr_tree (fixpoint_rootTree_pure a) _) ?_
  show (rootTree (PFunctor.FreeM.pure a : BernoulliM α)).2 _ = _
  by_cases h : a' = a
  · rw [show runValue (PFunctor.FreeM.pure a : BernoulliM α) ⁻¹' {a'} = Set.univ from by
      ext ρ; simp [runValue, h], rootTree_univ]
    simp [h]
  · rw [show runValue (PFunctor.FreeM.pure a : BernoulliM α) ⁻¹' {a'} = ∅ from by
      ext ρ; simp [runValue]; exact fun hh ↦ h hh.symm, measure_empty]
    simp [h]

/-- Peeling the first flip off a program's law. -/
lemma lawOf_liftBind (op : BernoulliPFunctor.A) (c : BernoulliPFunctor.B op → BernoulliM α)
    (b : α) :
    lawOf (PFunctor.FreeM.liftBind op c) b
      = flipWeight op.1 true * lawOf (c true) b
        + flipWeight op.1 false * lawOf (c false) b := by
  have hE : MeasurableSet[(ProbTree.node (fixpoint (rootTree (c true))).1
      (fixpoint (rootTree (c false))).1).ms]
      (runValue (PFunctor.FreeM.liftBind op c) ⁻¹' {b}) := by
    have h := (reports_fixpoint_rootTree
      (PFunctor.FreeM.liftBind op c)).measurableSet_preimage {b}
    rw [congrArg Sigma.fst (fixpoint_rootTree_liftBind op c)] at h
    exact h
  unfold lawOf
  refine Eq.trans (measure_congr_tree (fixpoint_rootTree_liftBind op c) _) ?_
  show joinMeasure (flipWeight op.1 true • _) (flipWeight op.1 false • _) _ = _
  exact joinMeasure_smul_preimage _ _ _ _
    (by ext ρ; simp [runValue]) (by ext ρ; simp [runValue]) hE

/-- **The law of a bind** is the bind of the laws. -/
lemma lawOf_bind : ∀ (t : BernoulliM α) (f : α → BernoulliM β) (b : β),
    lawOf (t >>= f) b = ∑' a, lawOf t a * lawOf (f a) b := by
  intro t
  induction t with
  | pure a =>
    intro f b
    rw [show ((PFunctor.FreeM.pure a : BernoulliM α) >>= f) = f a from rfl]
    rw [show (∑' a' : α, lawOf (PFunctor.FreeM.pure a : BernoulliM α) a' * lawOf (f a') b)
        = ∑' a' : α, if a' = a then lawOf (f a') b else 0 from
      tsum_congr fun a' ↦ by rw [lawOf_pure]; split <;> simp_all,
      tsum_ite_eq a (fun a' ↦ lawOf (f a') b)]
  | liftBind op c ih =>
    intro f b
    rw [show ((PFunctor.FreeM.liftBind op c : BernoulliM α) >>= f)
        = PFunctor.FreeM.liftBind op (fun u ↦ c u >>= f) from rfl,
      lawOf_liftBind, ih true f b, ih false f b, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun a ↦ ?_
    rw [lawOf_liftBind, add_mul, ← mul_assoc, ← mul_assoc]

/-- The tree a run ends at does not depend on the measure it carried.  Stated over two
(propositionally equal) trees so that the step case can be applied to `step`'s output. -/
lemma fixpoint_fst_congr : ∀ (d : ℕ) (t t' : ProbTree α), t = t' →
    ∀ (μ : Measure[t.ms] Ω) (ν : Measure[t'.ms] Ω), t.depth ≤ d →
      (fixpoint ⟨t, μ⟩).1 = (fixpoint ⟨t', ν⟩).1 := by
  intro d
  induction d with
  | zero =>
    rintro t t' rfl μ ν hd
    rw [fixpoint_of_done (done_of_depth_eq_zero _ (Nat.le_zero.mp hd)),
      fixpoint_of_done (done_of_depth_eq_zero _ (Nat.le_zero.mp hd))]
  | succ d ih =>
    rintro t t' rfl μ ν hd
    by_cases hdone : t.done = true
    · rw [fixpoint_of_done hdone, fixpoint_of_done hdone]
    · have hlt : (step (⟨t, μ⟩ : TreeWithMeasure α)).1.depth ≤ d := by
        have h1 : (step (⟨t, μ⟩ : TreeWithMeasure α)).1 = t.split := step_fst
        have := depth_split_lt t (by simpa using hdone)
        rw [h1]; omega
      rw [fixpoint_step (⟨t, μ⟩ : TreeWithMeasure α), fixpoint_step (⟨t, ν⟩ : TreeWithMeasure α)]
      exact ih (step (⟨t, μ⟩ : TreeWithMeasure α)).1 (step (⟨t, ν⟩ : TreeWithMeasure α)).1
        ((step_fst (tree := (⟨t, μ⟩ : TreeWithMeasure α))).trans
          (step_fst (tree := (⟨t, ν⟩ : TreeWithMeasure α))).symm)
        (step (⟨t, μ⟩ : TreeWithMeasure α)).2
        (step (⟨t, ν⟩ : TreeWithMeasure α)).2 hlt

lemma fixpoint_fst_congr' {t : ProbTree α} (μ ν : Measure[t.ms] Ω) :
    (fixpoint ⟨t, μ⟩).1 = (fixpoint ⟨t, ν⟩).1 :=
  fixpoint_fst_congr t.depth t t rfl μ ν le_rfl

/-! ### Running is linear in the measure

Stated with the mixture given pointwise rather than as a `Measure.sum`, so that the
induction can be structural: `fixpoint_leaf` and `fixpoint_node` land the sub-runs at
σ-algebras that do not depend on the measure, which is what keeps the families in scope
well-typed. -/

lemma fixpoint_sum {ι : Type} :
    ∀ (t : ProbTree α) (ν : Measure[t.ms] Ω) (f : ι → Measure[t.ms] Ω),
      (∀ E, MeasurableSet[t.ms] E → ν E = ∑' i, f i E) →
      ∀ (E : Set Ω), MeasurableSet[(fixpoint ⟨t, ν⟩).1.ms] E →
        (fixpoint ⟨t, ν⟩).2 E = ∑' i, (fixpoint ⟨t, f i⟩).2 E := by
  intro t
  induction t with
  | leaf n =>
    intro ν f hf E hE
    refine Eq.trans (measure_congr_tree (fixpoint_leaf n ν) E) ?_
    show (ν Set.univ • (fixpoint (rootTree n)).2) E = _
    rw [smul_apply, smul_eq_mul,
      hf Set.univ (by rw [ms_leaf]; exact MeasurableSet.univ), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun i ↦ ?_
    refine Eq.trans ?_ (measure_congr_tree (fixpoint_leaf n (f i)) E).symm
    show _ = ((f i) Set.univ • (fixpoint (rootTree n)).2) E
    rw [smul_apply, smul_eq_mul]
  | node l r ihl ihr =>
    intro ν f hf E hE
    have hbr : ∀ (b : Bool) (E' : Set Ω), MeasurableSet[(if b then l else r).ms] E' →
        branchMeasure b ν E' = ∑' i, branchMeasure b (f i) E' := by
      intro b E' hE'
      rw [branchMeasure_apply' b ν hE',
        hf _ ((measurable_descend b hE').inter (measurableSet_prefixEqEvent_singleton b))]
      exact tsum_congr fun i ↦ (branchMeasure_apply' b (f i) hE').symm
    have hsplit : ∀ ρ : Measure[(ProbTree.node l r).ms] Ω,
        MeasurableSet[(fixpoint (⟨ProbTree.node l r, ρ⟩ : TreeWithMeasure α)).1.ms] E →
        (fixpoint (⟨ProbTree.node l r, ρ⟩ : TreeWithMeasure α)).2 E
          = (fixpoint ⟨l, branchMeasure true ρ⟩).2 (consFlip true ⁻¹' E)
            + (fixpoint ⟨r, branchMeasure false ρ⟩).2 (consFlip false ⁻¹' E) := by
      intro ρ hρ
      rw [congrArg Sigma.fst (fixpoint_node ρ)] at hρ
      refine Eq.trans (measure_congr_tree (fixpoint_node ρ) E) ?_
      show joinMeasure _ _ _ = _
      rw [joinMeasure_apply _ _ hρ]
    have hEν := hE
    rw [congrArg Sigma.fst (fixpoint_node ν)] at hEν
    have hT : MeasurableSet[(fixpoint (⟨l, branchMeasure true ν⟩ : TreeWithMeasure α)).1.ms]
        (consFlip true ⁻¹' E) := by
      simpa using measurable_consFlip
        (l := (fixpoint (⟨l, branchMeasure true ν⟩ : TreeWithMeasure α)).1)
        (r := (fixpoint (⟨r, branchMeasure false ν⟩ : TreeWithMeasure α)).1) true hEν
    have hF : MeasurableSet[(fixpoint (⟨r, branchMeasure false ν⟩ : TreeWithMeasure α)).1.ms]
        (consFlip false ⁻¹' E) := by
      simpa using measurable_consFlip
        (l := (fixpoint (⟨l, branchMeasure true ν⟩ : TreeWithMeasure α)).1)
        (r := (fixpoint (⟨r, branchMeasure false ν⟩ : TreeWithMeasure α)).1) false hEν
    rw [hsplit ν hE,
      ihl (branchMeasure true ν) (fun i ↦ branchMeasure true (f i)) (hbr true) _ hT,
      ihr (branchMeasure false ν) (fun i ↦ branchMeasure false (f i)) (hbr false) _ hF,
      ← tsum_add]
    refine tsum_congr fun i ↦ ?_
    refine (hsplit (f i) ?_).symm
    have h := hE
    rw [fixpoint_fst_congr' ν (f i)] at h
    exact h

lemma fixpoint_sum' {ι : Type} {t : ProbTree α} (ν : Measure[t.ms] Ω)
    (f : ι → Measure[t.ms] Ω) (hf : ∀ E, MeasurableSet[t.ms] E → ν E = ∑' i, f i E)
    {E : Set Ω} (hE : MeasurableSet[(fixpoint ⟨t, ν⟩).1.ms] E) :
    (fixpoint ⟨t, ν⟩).2 E = ∑' i, (fixpoint ⟨t, f i⟩).2 E :=
  fixpoint_sum t ν f hf E hE

/-- Drop the first `n` bits of a tape. -/
def shiftBy (n : ℕ) (ρ : Ω) : Ω := fun i ↦ ρ (i + n)

@[simp] lemma shiftBy_zero {ρ : Ω} : shiftBy 0 ρ = ρ := by rfl

lemma shiftBy_succ (n : ℕ) (ρ : Ω) : shiftBy (n + 1) ρ = tailFlip (shiftBy n ρ) := by
  funext i
  show ρ (i + (n + 1)) = ρ (i + 1 + n)
  congr 1
  omega

lemma shift_shiftBy (n : ℕ) (ρ : Ω) : tailFlip (shiftBy n ρ) = shiftBy (n + 1) ρ :=
  (shiftBy_succ n ρ).symm

/-- A tape extending `p` extends `p ++ [b]` exactly when its next bit is `b`. -/
lemma shiftBy_shift (n : ℕ) (ρ : Ω) : shiftBy n (tailFlip ρ) = shiftBy (n + 1) ρ := by rfl

lemma shiftBy_shiftBy (n k : ℕ) (ρ : Ω) : shiftBy n (shiftBy k ρ) = shiftBy (k + n) ρ := by
  funext i
  show ρ (i + n + k) = ρ (i + (k + n))
  congr 1
  omega

/-- The value of a sequenced program: run the first, then the continuation on the tape left
after the bits the first one read. -/
lemma runValue_bind {β : Type} (q : α → BernoulliM β) :
    ∀ (p : BernoulliM α) (ρ : Ω), runValue (p >>= q) ρ
      = runValue (q (runValue p ρ)) (shiftBy (runPath p ρ).length ρ) := by
  intro p
  induction p with
  | pure a => intro ρ; rfl
  | liftBind op c ih =>
    intro ρ
    show runValue ((c (ρ 0)) >>= q) (tailFlip ρ) = _
    rw [ih (ρ 0) (tailFlip ρ)]
    show _ = runValue (q (runValue (c (ρ 0)) (tailFlip ρ)))
      (shiftBy ((ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ)).length) ρ)
    rw [List.length_cons, shiftBy_shift]

/-- The path of a sequenced program: the first program's path, then the continuation's. -/
lemma runPath_bind {β : Type} (q : α → BernoulliM β) :
    ∀ (p : BernoulliM α) (ρ : Ω), runPath (p >>= q) ρ
      = runPath p ρ ++ runPath (q (runValue p ρ)) (shiftBy (runPath p ρ).length ρ) := by
  intro p
  induction p with
  | pure a => intro ρ; rfl
  | liftBind op c ih =>
    intro ρ
    show ρ 0 :: runPath ((c (ρ 0)) >>= q) (tailFlip ρ) = _
    rw [ih (ρ 0) (tailFlip ρ)]
    show _ = (ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ)) ++
      runPath (q (runValue (c (ρ 0)) (tailFlip ρ)))
        (shiftBy ((ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ)).length) ρ)
    rw [List.cons_append, List.length_cons, shiftBy_shift]

lemma mem_prefixEqEvent_append (q : BoolSeq) {ρ : Ω} (hρ : ρ ∈ prefixEqEvent q) (b : Bool)
    (hb : ρ q.length = b) : ρ ∈ prefixEqEvent (q ++ [b]) := by
  intro i
  rcases lt_or_ge i.1 q.length with hi | hi
  · rw [hρ ⟨i.1, hi⟩]
    simp [List.getElem_append_left hi]
  · have hlen : i.1 = q.length := by have := i.2; simp at this; omega
    have hval : (q ++ [b])[i] = b := by simp [Fin.getElem_fin, hlen]
    rw [hval, hlen]
    exact hb

/-! ### Pruned trees

`bigStep` runs `m` at the atoms that carry mass and a constant at the rest.  What such a tree
reports is the *leaf's own* program on the rest of the tape, `leafValue`, and the massless
leaves contribute nothing to any measure, which is all the fresh-randomness argument
(`fixpoint_pruned_inter`) ever needs from a leaf. -/

/-- The value a tree reports: the path through the tree, then the leaf's own program on what
is left of the tape. -/
def leafValue : ProbTree α → Ω → α
  | .leaf n, ρ => runValue n ρ
  | .node l r, ρ => if ρ 0 then leafValue l (tailFlip ρ) else leafValue r (tailFlip ρ)

/-- Running any tree reports `leafValue`. -/
lemma reports_fixpoint_leafValue : ∀ (t : ProbTree α) (ν : Measure[t.ms] Ω),
    Reports (fixpoint ⟨t, ν⟩).1 (leafValue t) := by
  intro t
  induction t with
  | leaf n =>
    intro ν
    rw [congrArg Sigma.fst (fixpoint_leaf n ν)]
    exact reports_fixpoint_rootTree n
  | node l r ihl ihr =>
    intro ν
    rw [congrArg Sigma.fst (fixpoint_node ν)]
    exact reports_node (ihl _) (ihr _)

/-- The leaf value of `toTree.go`, at a tape through its path: the atom's own program on the
tape left after the atom's prefix. -/
lemma leafValue_toTree_go (bfpsp : BoundedFootprintPsp) (programs : bfpsp.atoms → BernoulliM α) :
    ∀ (p : BoolSeq), (∀ X : bfpsp.atoms, bfpsp.prefixes X <+: p → bfpsp.prefixes X = p) →
      ∀ ρ : Ω, ρ ∈ prefixEqEvent p →
        leafValue (toTree.go bfpsp programs p) (shiftBy p.length ρ)
          = runValue (programs (bfpsp.atomOf ρ))
              (shiftBy (bfpsp.prefixes (bfpsp.atomOf ρ)).length ρ) := by
  intro p
  induction p using toTree.go.induct bfpsp with
  | case1 p leafy =>
    intro hp ρ hρ
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    have hpC : bfpsp.prefixes leafy.choose = p := hp _ leafy.choose_spec
    have hρC : ρ ∈ leafy.choose.1 := by
      rw [atom_eq_prefixEqEvent bfpsp leafy.choose, hpC]; exact hρ
    rw [show bfpsp.atomOf ρ = leafy.choose from atomOf_eq hρC, hpC]
    rfl
  | case2 p leafy ihl ihr =>
    intro hp ρ hρ
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    have hstep : ∀ b : Bool, ∀ X : bfpsp.atoms,
        bfpsp.prefixes X <+: p ++ [b] → bfpsp.prefixes X = p ++ [b] := by
      intro b X hX
      by_cases hle : (bfpsp.prefixes X).length ≤ p.length
      · exact absurd ⟨X, List.prefix_of_prefix_length_le hX (List.prefix_append _ _) hle⟩ leafy
      · exact hX.eq_of_length (by have := hX.length_le; simp at this ⊢; omega)
    have hlen : ∀ b : Bool, (p ++ [b]).length = p.length + 1 := by simp
    show (if (shiftBy p.length ρ) 0 then _ else _) = _
    have h0 : (shiftBy p.length ρ) 0 = ρ p.length := by
      show ρ (0 + p.length) = _
      congr 1
      omega
    rw [h0]
    cases hb : ρ p.length
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [shift_shiftBy, ← hlen false]
      exact ihr (hstep false) ρ (mem_prefixEqEvent_append p hρ false hb)
    · simp only [↓reduceIte]
      rw [shift_shiftBy, ← hlen true]
      exact ihl (hstep true) ρ (mem_prefixEqEvent_append p hρ true hb)

lemma leafValue_toTree (bfpsp : BoundedFootprintPsp) (programs : bfpsp.atoms → BernoulliM α)
    (ρ : Ω) :
    leafValue (toTree bfpsp programs) ρ
      = runValue (programs (bfpsp.atomOf ρ))
          (shiftBy (bfpsp.prefixes (bfpsp.atomOf ρ)).length ρ) := by
  rw [toTree]
  simpa using leafValue_toTree_go bfpsp programs [] (fun _ h ↦ List.prefix_nil.mp h) ρ (by simp)

/-- What a run reports, as the leaf value of the pruned tree it unfolds. -/
lemma result_run_eq_leafValue [Inhabited α] (b : BoundedFootprintPsp) (m : BernoulliM α)
    (h : ✓b.psp) :
    result (run m b) = leafValue (toTree b (prunePrograms b h (fun _ ↦ m))) := by
  rw [run, interp_bernoulliM, bigStep, dite_eq_left h]
  exact result_bigStep_body _ _ fixpoint_done (reports_fixpoint_leafValue _ _)

/-- A tree is `m` at the leaves that carry mass and `pure c` at the rest. -/
def IsPruned (m : BernoulliM α) (c : α) : (t : ProbTree α) → Measure[t.ms] Ω → Prop
  | .leaf n, ν => n = m ∨ (n = .pure c ∧ ν Set.univ = 0)
  | .node l r, ν =>
    IsPruned m c l (branchMeasure true ν) ∧ IsPruned m c r (branchMeasure false ν)

/-- **Fresh randomness, from a pruned tree.**  As `fixpoint_constTree_inter`; a massless
leaf contributes nothing on either side. -/
lemma fixpoint_pruned_inter {m : BernoulliM α} {c : α} :
    ∀ {t : ProbTree α} (ν : Measure[t.ms] Ω), IsPruned m c t ν → ∀ (a : α)
      {E : Set Ω}, MeasurableSet[t.ms] E →
      (fixpoint ⟨t, ν⟩).2 (leafValue t ⁻¹' {a} ∩ E) = lawOf m a * ν E := by
  intro t
  induction t with
  | leaf n =>
    intro ν hp a E hE
    rw [ms_leaf] at hE
    simp only [IsPruned] at hp
    rcases hp with rfl | ⟨rfl, h0⟩
    · refine Eq.trans (measure_congr_tree (fixpoint_leaf _ ν) _) ?_
      rcases MeasurableSpace.measurableSet_bot_iff.mp hE with rfl | rfl
      · show (ν Set.univ • (fixpoint (rootTree _)).2) _ = _
        simp
      · show (ν Set.univ • (fixpoint (rootTree _)).2) _ = _
        rw [Set.inter_univ, smul_apply, smul_eq_mul, mul_comm]
        rfl
    · rw [measure_congr_tree (fixpoint_of_done (t := ⟨.leaf (.pure c), ν⟩) rfl) _]
      show ν _ = _
      rw [measure_mono_null (Set.subset_univ _) h0, measure_mono_null (Set.subset_univ _) h0,
        mul_zero]
  | node l r ihl ihr =>
    intro ν hp a E hE
    simp only [IsPruned] at hp
    have hGm : MeasurableSet[(fixpoint (⟨ProbTree.node l r, ν⟩ : TreeWithMeasure α)).1.ms]
        (leafValue (ProbTree.node l r) ⁻¹' {a} ∩ E) :=
      ((reports_fixpoint_leafValue (ProbTree.node l r) ν).measurableSet_preimage {a}).inter
        (ms_le_fixpoint' (ProbTree.node l r) ν E hE)
    rw [congrArg Sigma.fst (fixpoint_node ν)] at hGm
    refine Eq.trans (measure_congr_tree (fixpoint_node ν) _) ?_
    show joinMeasure _ _ _ = _
    rw [joinMeasure_apply _ _ hGm, Set.preimage_inter, Set.preimage_inter]
    simp only [leafValue, preimage_consFlip_ite, Bool.false_eq_true, ↓reduceIte]
    rw [ihl _ hp.1 a (by simpa using measurable_consFlip (l := l) (r := r) true hE),
      ihr _ hp.2 a (by simpa using measurable_consFlip (l := l) (r := r) false hE),
      ← mul_add, ← joinMeasure_apply _ _ hE, joinMeasure_branchMeasure]

/-- The branch measure of a cylinder of the branch is the measure of the cylinder with the
branch's bit in front. -/
lemma branchMeasure_prefixEqEvent {l r : ProbTree α} (b : Bool)
    (ν : Measure[(ProbTree.node l r).ms] Ω) {q : BoolSeq}
    (hq : q ∈ (if b then l else r).prefixes) :
    branchMeasure b ν (prefixEqEvent q) = ν (prefixEqEvent (b :: q)) := by
  rw [branchMeasure_apply' b ν (measurableSet_prefixEqEvent hq)]
  congr 1
  ext ρ
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_prefixEqEvent_cons, prefixEqEvent_nil,
    Set.mem_univ, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    rw [descend_of_eq h2] at h1
    exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩
    rw [descend_of_eq h2]
    exact ⟨h1, h2⟩

/-- What `bigStep` builds is pruned: `m` where the footprint's atom carries mass and the
constant elsewhere.  Stated for `toTree.go` at every path, with the measure handed down the
tree as `step'` hands it: a cylinder of the subtree weighs what the cylinder with the path
in front weighs in the footprint. -/
lemma isPruned_toTree_go (bfpsp : BoundedFootprintPsp) (valid : ✓bfpsp.psp)
    (m : BernoulliM α) :
    ∀ (p : BoolSeq), (∀ X : bfpsp.atoms, bfpsp.prefixes X <+: p → bfpsp.prefixes X = p) →
      ∀ W : TreeWithMeasure α,
        W.1 = toTree.go bfpsp (prunePrograms bfpsp valid (fun _ ↦ m)) p →
        (∀ q ∈ W.1.prefixes, W.2 (prefixEqEvent q)
          = (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ (prefixEqEvent (p ++ q))) →
        IsPruned m (runValue m (fun _ ↦ false)) W.1 W.2 := by
  intro p
  induction p using toTree.go.induct bfpsp with
  | case1 p leafy =>
    rintro hp ⟨t, ν⟩ hW hν
    rw [toTree.go] at hW
    simp only [leafy, ↓reduceDIte] at hW
    subst hW
    have hpC : bfpsp.prefixes leafy.choose = p := hp _ leafy.choose_spec
    have hC : leafy.choose.1 = prefixEqEvent p := by
      rw [atom_eq_prefixEqEvent bfpsp leafy.choose, hpC]
    have hmass : ν Set.univ = (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ leafy.choose.1 := by
      rw [hC, ← prefixEqEvent_nil, hν [] (by simp), List.append_nil]
    simp only [IsPruned, prunePrograms]
    split_ifs with h0
    · exact Or.inr ⟨rfl, hmass.trans h0⟩
    · exact Or.inl rfl
  | case2 p leafy ihl ihr =>
    rintro hp ⟨t, ν⟩ hW hν
    rw [toTree.go] at hW
    simp only [leafy, ↓reduceDIte] at hW
    subst hW
    have hstep : ∀ b : Bool, ∀ X : bfpsp.atoms,
        bfpsp.prefixes X <+: p ++ [b] → bfpsp.prefixes X = p ++ [b] := by
      intro b X hX
      by_cases hle : (bfpsp.prefixes X).length ≤ p.length
      · exact absurd ⟨X, List.prefix_of_prefix_length_le hX (List.prefix_append _ _) hle⟩ leafy
      · exact hX.eq_of_length (by have := hX.length_le; simp at this ⊢; omega)
    simp only [IsPruned]
    constructor
    · refine ihl (hstep true) ⟨_, branchMeasure true ν⟩ rfl fun q hq ↦ ?_
      rw [branchMeasure_prefixEqEvent true ν hq, hν (true :: q) (mem_prefixes_node true hq)]
      simp
    · refine ihr (hstep false) ⟨_, branchMeasure false ν⟩ rfl fun q hq ↦ ?_
      rw [branchMeasure_prefixEqEvent false ν hq, hν (false :: q) (mem_prefixes_node false hq)]
      simp

lemma isPruned_toTree (bfpsp : BoundedFootprintPsp) (valid : ✓bfpsp.psp) (m : BernoulliM α) :
    IsPruned m (runValue m (fun _ ↦ false))
      (toTree bfpsp (prunePrograms bfpsp valid (fun _ ↦ m)))
      ((ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ.cast
        (toTree bfpsp (prunePrograms bfpsp valid (fun _ ↦ m))).ms) := by
  have hms : (toTree bfpsp (prunePrograms bfpsp valid (fun _ ↦ m))).ms
      = (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).ms := by
    rw [toTree_ms_eq, bfpsp.sigmaAgrees valid]
  refine isPruned_toTree_go bfpsp valid m [] (fun _ h ↦ List.prefix_nil.mp h)
    ⟨toTree bfpsp (prunePrograms bfpsp valid (fun _ ↦ m)), _⟩ rfl fun q hq ↦ ?_
  rw [List.nil_append]
  exact Measure.le_preserves_measure (h := le_of_eq hms)
    (μ := (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ) (hu := measurableSet_prefixEqEvent hq)

set_option linter.style.haveILetI false in
/-- **Running a program from an arbitrary footprint.**  The output space refines the input
and leaves its measure alone, the value reported is measurable in it, and that value is
distributed as the program's own law, *independently of everything the footprint could
already measure*.

The tree the run unfolds is `m` at the atoms that carry mass and a constant at the rest, so
the value reported is `m`'s own value only on the former; the clauses are therefore stated
for `result` itself. -/
lemma run_const [Inhabited α] (bfpsp : BoundedFootprintPsp) (m : BernoulliM α)
    (valid : ✓bfpsp.psp) :
    ∃ S : PSpace Ω,
      (run m bfpsp).1.psp = .some S ∧
      (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).ms ≤ S.ms ∧
      (∀ a : α, MeasurableSet[S.ms] (result (run m bfpsp) ⁻¹' {a})) ∧
      (∀ {E : Set Ω}, MeasurableSet[(ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).ms] E →
        S.μ E = (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ E) ∧
      (∀ (a : α) {E : Set Ω}, MeasurableSet[(ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).ms] E →
        S.μ (result (run m bfpsp) ⁻¹' {a} ∩ E)
          = lawOf m a * (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ E) := by
  set T := toTree bfpsp (prunePrograms bfpsp valid (fun _ ↦ m)) with hT
  have hms : T.ms = (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).ms := by
    rw [hT, toTree_ms_eq, bfpsp.sigmaAgrees valid]
  have hcast : ∀ {E : Set Ω}, MeasurableSet[T.ms] E →
      ((ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ.cast T.ms) E
        = (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ E := fun hE ↦
    Measure.le_preserves_measure (h := le_of_eq hms)
      (μ := (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ) (hu := hE)
  set W := fixpoint (⟨T, (ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).μ.cast T.ms⟩ :
    TreeWithMeasure α) with hW
  let S : PSpace Ω := ⟨⟨W.1.ms, W.2⟩, inferInstance⟩
  have hSms : S.ms = W.1.ms := PSpace.ms_mk _ _
  have hSμ : ∀ E, S.μ E = W.2 E := PSpace.μ_mk_apply _ _
  have hpsp : (run m bfpsp).1.psp = .some S := by
    rw [run, interp_bernoulliM, bigStep, dite_eq_left valid]
    exact ofTree_psp' _ _
  refine ⟨S, hpsp, ?_, ?_, ?_, ?_⟩
  · rw [hSms]
    exact le_trans (le_of_eq hms.symm) (ms_le_fixpoint' T _)
  · intro a
    rw [hSms, run, interp_bernoulliM, bigStep, dite_eq_left valid]
    exact result_measurableSet _ _ _ {a}
  · intro E hE
    rw [hSμ]
    rw [← hms] at hE
    exact (fixpoint_preserves' _ hE).trans (hcast hE)
  · intro a E hE
    rw [hSμ]
    rw [← hms] at hE
    rw [result_run_eq_leafValue bfpsp m valid]
    exact (fixpoint_pruned_inter _ (isPruned_toTree bfpsp valid m) a hE).trans
      (by rw [hcast hE])

/-! ### Atoms, as the fibres of `atomOf`

A footprint's σ-algebra is generated by its atoms, which partition the tapes, so a set it
measures is a union of atoms: `ms_le_comap_atomOf`.  Conversely a union of atoms is
measurable, the atoms being countable (their prefixes are distinct lists of bits). -/

instance countable_atoms (b : BoundedFootprintPsp) : Countable b.atoms :=
  b.prefixes_injective.countable

lemma preimage_atomOf_eq (b : BoundedFootprintPsp) (Q : Set b.atoms) :
    b.atomOf ⁻¹' Q = ⋃ X ∈ Q, X.1 := by
  ext ρ
  simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
  refine ⟨fun h ↦ ⟨_, h, b.mem_atomOf (ρ := ρ)⟩, ?_⟩
  rintro ⟨X, hX, hρ⟩
  rw [b.atomOf_eq hρ]
  exact hX

lemma measurableSet_preimage_atomOf (b : BoundedFootprintPsp) (h : ✓b.psp) (Q : Set b.atoms) :
    MeasurableSet[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] (b.atomOf ⁻¹' Q) := by
  rw [preimage_atomOf_eq]
  exact MeasurableSet.biUnion Q.to_countable fun X _ ↦ b.measurable X.1 X.2 h

lemma measure_preimage_atomOf_null' (b : BoundedFootprintPsp) (h : ✓b.psp)
    (ν : Measure[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] Ω) (Q : Set b.atoms)
    (hQ : ∀ X ∈ Q, ν X.1 = 0) : ν (b.atomOf ⁻¹' Q) = 0 := by
  rw [preimage_atomOf_eq]
  exact (measure_biUnion_null_iff Q.to_countable).2 hQ

lemma measure_preimage_atomOf_null (b : BoundedFootprintPsp) (h : ✓b.psp) (Q : Set b.atoms)
    (hQ : ∀ X ∈ Q, (ValidPSp.toPSpace ⟨b.psp, h⟩).μ X.1 = 0) :
    (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (b.atomOf ⁻¹' Q) = 0 :=
  measure_preimage_atomOf_null' b h _ Q hQ

/-- Every set the footprint measures is a union of atoms. -/
lemma ms_le_comap_atomOf (b : BoundedFootprintPsp) (h : ✓b.psp) :
    (ValidPSp.toPSpace ⟨b.psp, h⟩).ms ≤ MeasurableSpace.comap b.atomOf ⊤ := by
  rw [b.sigmaAgrees h]
  refine MeasurableSpace.generateFrom_le fun X hX ↦
    ⟨{⟨X, hX⟩}, MeasurableSpace.measurableSet_top, b.preimage_atomOf (X := ⟨X, hX⟩)⟩

/-- A measurable set that contains a tape contains its whole atom. -/
lemma atom_subset_of_mem (b : BoundedFootprintPsp) (h : ✓b.psp) {E : Set Ω}
    (hE : MeasurableSet[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] E) {ρ : Ω} (hρ : ρ ∈ E) :
    (b.atomOf ρ).1 ⊆ E := by
  obtain ⟨Q, -, rfl⟩ := ms_le_comap_atomOf b h E hE
  intro ρ' hρ'
  show b.atomOf ρ' ∈ Q
  rw [b.atomOf_eq hρ']
  exact hρ

/-! ### The path a run ends at

`fullPath t ρ` is the root-to-leaf path of the finished tree that the tape `ρ` lands in:
the path through `t`, then the leaf's own path.  It names the atoms of the footprint a run
produces (`ofTree`), which is what sequencing needs. -/

/-- The root-to-leaf path a tape ends at once a tree is run. -/
def fullPath : ProbTree α → Ω → BoolSeq
  | .leaf n, ρ => runPath n ρ
  | .node l r, ρ => ρ 0 :: (if ρ 0 then fullPath l (tailFlip ρ) else fullPath r (tailFlip ρ))

lemma runPath_mem_prefixes_fixpoint_rootTree (m : BernoulliM α) :
    ∀ ρ : Ω, runPath m ρ ∈ (fixpoint (rootTree m)).1.prefixes := by
  induction m with
  | pure a =>
    intro ρ
    rw [fixpoint_rootTree_pure]
    exact mem_prefixes_leaf.mpr rfl
  | liftBind op c ih =>
    intro ρ
    rw [fixpoint_rootTree_liftBind op c]
    show ρ 0 :: runPath (c (ρ 0)) (tailFlip ρ) ∈ (ProbTree.node _ _).prefixes
    cases h0 : ρ 0
    · exact mem_prefixes_node false (by simpa using ih false (tailFlip ρ))
    · exact mem_prefixes_node true (by simpa using ih true (tailFlip ρ))

lemma fullPath_mem_prefixes_fixpoint : ∀ (t : ProbTree α) (ν : Measure[t.ms] Ω) (ρ : Ω),
    fullPath t ρ ∈ (fixpoint ⟨t, ν⟩).1.prefixes := by
  intro t
  induction t with
  | leaf n =>
    intro ν ρ
    rw [congrArg Sigma.fst (fixpoint_leaf n ν)]
    exact runPath_mem_prefixes_fixpoint_rootTree n ρ
  | node l r ihl ihr =>
    intro ν ρ
    rw [congrArg Sigma.fst (fixpoint_node ν)]
    show ρ 0 :: (if ρ 0 then fullPath l (tailFlip ρ) else fullPath r (tailFlip ρ))
      ∈ (ProbTree.node _ _).prefixes
    cases h0 : ρ 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact mem_prefixes_node false (by simpa using ihr _ (tailFlip ρ))
    · simp only [↓reduceIte]
      exact mem_prefixes_node true (by simpa using ihl _ (tailFlip ρ))

lemma mem_prefixEqEvent_fullPath : ∀ (t : ProbTree α) (ρ : Ω),
    ρ ∈ prefixEqEvent (fullPath t ρ) := by
  intro t
  induction t with
  | leaf n => intro ρ; exact mem_prefixEqEvent_runPath n ρ
  | node l r ihl ihr =>
    intro ρ
    show ρ ∈ prefixEqEvent (ρ 0 :: (if ρ 0 then fullPath l (tailFlip ρ) else fullPath r (tailFlip ρ)))
    rw [mem_prefixEqEvent_cons]
    refine ⟨rfl, ?_⟩
    cases h0 : ρ 0
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihr (tailFlip ρ)
    · simp only [↓reduceIte]; exact ihl (tailFlip ρ)

/-- The atom a run lands a tape in is the event of the path the tape ends at. -/
lemma prefixes_ofTree_atomOf (W : TreeWithMeasure α) [IsProbabilityMeasure W.2]
    {t : ProbTree α} {ν : Measure[t.ms] Ω} (hW : W = fixpoint ⟨t, ν⟩) (ρ : Ω) :
    (ofTree W).prefixes ((ofTree W).atomOf ρ) = fullPath t ρ := by
  subst hW
  exact choose_atomOf_eq (fullPath_mem_prefixes_fixpoint t ν ρ) (mem_prefixEqEvent_fullPath t ρ)

/-- The path a footprint's tree ends at: the atom's prefix, then the atom's program's path on
the tape left after it. -/
lemma fullPath_toTree_go (bfpsp : BoundedFootprintPsp) (programs : bfpsp.atoms → BernoulliM α) :
    ∀ (p : BoolSeq), (∀ X : bfpsp.atoms, bfpsp.prefixes X <+: p → bfpsp.prefixes X = p) →
      ∀ ρ : Ω, ρ ∈ prefixEqEvent p →
        p ++ fullPath (toTree.go bfpsp programs p) (shiftBy p.length ρ)
          = bfpsp.prefixes (bfpsp.atomOf ρ)
            ++ runPath (programs (bfpsp.atomOf ρ))
              (shiftBy (bfpsp.prefixes (bfpsp.atomOf ρ)).length ρ) := by
  intro p
  induction p using toTree.go.induct bfpsp with
  | case1 p leafy =>
    intro hp ρ hρ
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    have hpC : bfpsp.prefixes leafy.choose = p := hp _ leafy.choose_spec
    have hρC : ρ ∈ leafy.choose.1 := by
      rw [atom_eq_prefixEqEvent bfpsp leafy.choose, hpC]; exact hρ
    rw [show bfpsp.atomOf ρ = leafy.choose from atomOf_eq (b := bfpsp) hρC, hpC]
    rfl
  | case2 p leafy ihl ihr =>
    intro hp ρ hρ
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    have hstep : ∀ b : Bool, ∀ X : bfpsp.atoms,
        bfpsp.prefixes X <+: p ++ [b] → bfpsp.prefixes X = p ++ [b] := by
      intro b X hX
      by_cases hle : (bfpsp.prefixes X).length ≤ p.length
      · exact absurd ⟨X, List.prefix_of_prefix_length_le hX (List.prefix_append _ _) hle⟩ leafy
      · exact hX.eq_of_length (by have := hX.length_le; simp at this ⊢; omega)
    have hlen : ∀ b : Bool, (p ++ [b]).length = p.length + 1 := by simp
    show p ++ ((shiftBy p.length ρ) 0 :: (if (shiftBy p.length ρ) 0 then _ else _)) = _
    have h0 : (shiftBy p.length ρ) 0 = ρ p.length := by
      show ρ (0 + p.length) = _
      congr 1
      omega
    rw [h0]
    cases hb : ρ p.length
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [shift_shiftBy, ← hlen false, List.append_cons]
      exact ihr (hstep false) ρ (mem_prefixEqEvent_append p hρ false hb)
    · simp only [↓reduceIte]
      rw [shift_shiftBy, ← hlen true, List.append_cons]
      exact ihl (hstep true) ρ (mem_prefixEqEvent_append p hρ true hb)

lemma fullPath_toTree (bfpsp : BoundedFootprintPsp) (programs : bfpsp.atoms → BernoulliM α)
    (ρ : Ω) :
    fullPath (toTree bfpsp programs) ρ
      = bfpsp.prefixes (bfpsp.atomOf ρ)
        ++ runPath (programs (bfpsp.atomOf ρ))
          (shiftBy (bfpsp.prefixes (bfpsp.atomOf ρ)).length ρ) := by
  rw [toTree]
  simpa using fullPath_toTree_go bfpsp programs [] (fun _ h ↦ List.prefix_nil.mp h) ρ (by simp)

/-- The path a tree reads past its own: the leaf's own path on what is left of the tape. -/
def leafPath : ProbTree α → Ω → BoolSeq
  | .leaf n, ρ => runPath n ρ
  | .node l r, ρ => if ρ 0 then leafPath l (tailFlip ρ) else leafPath r (tailFlip ρ)

lemma leafPath_toTree_go (bfpsp : BoundedFootprintPsp) (programs : bfpsp.atoms → BernoulliM α) :
    ∀ (p : BoolSeq), (∀ X : bfpsp.atoms, bfpsp.prefixes X <+: p → bfpsp.prefixes X = p) →
      ∀ ρ : Ω, ρ ∈ prefixEqEvent p →
        leafPath (toTree.go bfpsp programs p) (shiftBy p.length ρ)
          = runPath (programs (bfpsp.atomOf ρ))
              (shiftBy (bfpsp.prefixes (bfpsp.atomOf ρ)).length ρ) := by
  intro p
  induction p using toTree.go.induct bfpsp with
  | case1 p leafy =>
    intro hp ρ hρ
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    have hpC : bfpsp.prefixes leafy.choose = p := hp _ leafy.choose_spec
    have hρC : ρ ∈ leafy.choose.1 := by
      rw [atom_eq_prefixEqEvent bfpsp leafy.choose, hpC]; exact hρ
    rw [show bfpsp.atomOf ρ = leafy.choose from atomOf_eq (b := bfpsp) hρC, hpC]
    rfl
  | case2 p leafy ihl ihr =>
    intro hp ρ hρ
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    have hstep : ∀ b : Bool, ∀ X : bfpsp.atoms,
        bfpsp.prefixes X <+: p ++ [b] → bfpsp.prefixes X = p ++ [b] := by
      intro b X hX
      by_cases hle : (bfpsp.prefixes X).length ≤ p.length
      · exact absurd ⟨X, List.prefix_of_prefix_length_le hX (List.prefix_append _ _) hle⟩ leafy
      · exact hX.eq_of_length (by have := hX.length_le; simp at this ⊢; omega)
    have hlen : ∀ b : Bool, (p ++ [b]).length = p.length + 1 := by simp
    show (if (shiftBy p.length ρ) 0 then _ else _) = _
    have h0 : (shiftBy p.length ρ) 0 = ρ p.length := by
      show ρ (0 + p.length) = _
      congr 1
      omega
    rw [h0]
    cases hb : ρ p.length
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [shift_shiftBy, ← hlen false]
      exact ihr (hstep false) ρ (mem_prefixEqEvent_append p hρ false hb)
    · simp only [↓reduceIte]
      rw [shift_shiftBy, ← hlen true]
      exact ihl (hstep true) ρ (mem_prefixEqEvent_append p hρ true hb)

lemma leafPath_toTree (bfpsp : BoundedFootprintPsp) (programs : bfpsp.atoms → BernoulliM α)
    (ρ : Ω) :
    leafPath (toTree bfpsp programs) ρ
      = runPath (programs (bfpsp.atomOf ρ))
          (shiftBy (bfpsp.prefixes (bfpsp.atomOf ρ)).length ρ) := by
  rw [toTree]
  simpa using leafPath_toTree_go bfpsp programs [] (fun _ h ↦ List.prefix_nil.mp h) ρ (by simp)

/-! ### Continuing a tree

`bindLeaves f t` continues every leaf of `t` with `f`.  Running it is running `t` and then
continuing each leaf the run ends at (`fixpoint_bindLeaves`), which is the big-step shape of
sequencing. -/

/-- Continue every leaf with `f`. -/
def bindLeaves {β : Type} (f : α → BernoulliM β) : ProbTree α → ProbTree β
  | .leaf n => .leaf (n >>= f)
  | .node l r => .node (bindLeaves f l) (bindLeaves f r)

lemma prefixes_bindLeaves {β : Type} (f : α → BernoulliM β) :
    ∀ t : ProbTree α, (bindLeaves f t).prefixes = t.prefixes
  | .leaf _ => rfl
  | .node l r => by
    simp only [bindLeaves, prefixes, prefixes_bindLeaves f l, prefixes_bindLeaves f r]

lemma ms_bindLeaves {β : Type} (f : α → BernoulliM β) (t : ProbTree α) :
    (bindLeaves f t).ms = t.ms := by
  show MeasurableSpace.generateFrom _ = MeasurableSpace.generateFrom _
  rw [events, events, prefixes_bindLeaves]

/-- Relabel every leaf by the root-to-leaf path that reaches it, read from `p`. -/
def mapLeavesAt {β : Type} (g : BoolSeq → BernoulliM β) : ProbTree α → BoolSeq → ProbTree β
  | .leaf _, p => .leaf (g p)
  | .node l r, p => .node (mapLeavesAt g l (p ++ [true])) (mapLeavesAt g r (p ++ [false]))

/-- A path of a subtree, with its branch bit in front, is a path of the node. -/
lemma cons_mem_prefixes_node {l r : ProbTree α} (b : Bool) (q : BoolSeq) :
    b :: q ∈ (ProbTree.node l r).prefixes ↔ q ∈ (if b then l else r).prefixes := by
  rw [mem_prefixes_node_iff]
  cases b <;> simp

/-- `toTree` over a footprint whose atoms below `p` are the leaves of a tree `t` is `t`
relabelled: the footprint's prefixes below `p` are exactly `p ++ q` for the paths `q` of `t`,
and no atom's prefix is a proper prefix of `p`. -/
lemma toTree_go_eq {β γ : Type} (bfpsp : BoundedFootprintPsp)
    (programs : bfpsp.atoms → BernoulliM β) :
    ∀ (t : ProbTree γ) (p : BoolSeq),
      (∀ X : bfpsp.atoms, bfpsp.prefixes X <+: p → bfpsp.prefixes X = p) →
      (∀ q, (∃ X : bfpsp.atoms, bfpsp.prefixes X = p ++ q) ↔ q ∈ t.prefixes) →
      toTree.go bfpsp programs p
        = mapLeavesAt (fun q ↦ programs (bfpsp.atomOf (tapeOf q))) t p := by
  intro t
  induction t with
  | leaf n =>
    intro p hp hq
    have leafy : ∃ X : bfpsp.atoms, bfpsp.prefixes X <+: p := by
      obtain ⟨X, hX⟩ := (hq []).mpr (mem_prefixes_leaf.mpr rfl)
      exact ⟨X, by rw [hX, List.append_nil]⟩
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    show ProbTree.leaf _ = ProbTree.leaf (programs (bfpsp.atomOf (tapeOf p)))
    have hpC : bfpsp.prefixes leafy.choose = p := hp _ leafy.choose_spec
    have hC : bfpsp.atomOf (tapeOf p) = leafy.choose := by
      refine atomOf_eq (b := bfpsp) ?_
      rw [atom_eq_prefixEqEvent bfpsp leafy.choose, hpC]
      exact mem_prefixEqEvent_tapeOf p
    rw [hC]
  | node l r ihl ihr =>
    intro p hp hq
    have leafy : ¬ ∃ X : bfpsp.atoms, bfpsp.prefixes X <+: p := by
      rintro ⟨X, hX⟩
      have h := (hq []).mp ⟨X, by rw [List.append_nil]; exact hp X hX⟩
      rw [mem_prefixes_node_iff] at h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    have hstep : ∀ b : Bool, ∀ X : bfpsp.atoms,
        bfpsp.prefixes X <+: p ++ [b] → bfpsp.prefixes X = p ++ [b] := by
      intro b X hX
      by_cases hle : (bfpsp.prefixes X).length ≤ p.length
      · exact absurd ⟨X, List.prefix_of_prefix_length_le hX (List.prefix_append _ _) hle⟩ leafy
      · exact hX.eq_of_length (by have := hX.length_le; simp at this ⊢; omega)
    have hq' : ∀ b : Bool, ∀ q, (∃ X : bfpsp.atoms, bfpsp.prefixes X = p ++ [b] ++ q)
        ↔ q ∈ (if b then l else r).prefixes := by
      intro b q
      rw [List.append_assoc, List.singleton_append, hq (b :: q), cons_mem_prefixes_node]
    show ProbTree.node _ _ = ProbTree.node _ _
    rw [ihl (p ++ [true]) (hstep true) (hq' true), ihr (p ++ [false]) (hstep false) (hq' false)]

/-- The atoms of `ofTree W` are exactly the leaves of `W`. -/
lemma exists_prefixes_ofTree_iff (W : TreeWithMeasure α) [IsProbabilityMeasure W.2]
    (q : BoolSeq) :
    (∃ X : (ofTree W).atoms, (ofTree W).prefixes X = q) ↔ q ∈ W.1.prefixes := by
  constructor
  · rintro ⟨X, rfl⟩
    exact BoundedFootprintPsp.ofTree_prefixes_mem X
  · intro hq
    exact ⟨(ofTree W).atomOf (tapeOf q), choose_atomOf_eq hq (mem_prefixEqEvent_tapeOf q)⟩

/-- `toTree` over the footprint a run produces is the finished tree, relabelled at its
leaves. -/
lemma toTree_ofTree {β : Type} (W : TreeWithMeasure α) [IsProbabilityMeasure W.2]
    (programs : (ofTree W).atoms → BernoulliM β) :
    toTree (ofTree W) programs
      = mapLeavesAt (fun q ↦ programs ((ofTree W).atomOf (tapeOf q))) W.1 [] := by
  rw [toTree]
  exact toTree_go_eq (ofTree W) programs W.1 [] (fun _ h ↦ List.prefix_nil.mp h)
    (fun q ↦ by rw [List.nil_append]; exact exists_prefixes_ofTree_iff W q)

/-! ### Trees that agree off null leaves -/

/-- Two trees of the same shape whose leaves agree wherever the measure has mass. -/
def AgreeOffNull : (t t' : ProbTree α) → Measure[t.ms] Ω → Prop
  | .leaf n, .leaf n', ν => n = n' ∨ ν Set.univ = 0
  | .node l r, .node l' r', ν =>
    AgreeOffNull l l' (branchMeasure true ν) ∧ AgreeOffNull r r' (branchMeasure false ν)
  | .leaf _, .node _ _, _ => False
  | .node _ _, .leaf _, _ => False

lemma AgreeOffNull.prefixes_eq : ∀ {t t' : ProbTree α} {ν : Measure[t.ms] Ω},
    AgreeOffNull t t' ν → t.prefixes = t'.prefixes
  | .leaf _, .leaf _, _, _ => rfl
  | .node l r, .node l' r', ν, h => by
    simp only [AgreeOffNull] at h
    simp only [prefixes, h.1.prefixes_eq, h.2.prefixes_eq]
  | .leaf _, .node _ _, _, h => h.elim
  | .node _ _, .leaf _, _, h => h.elim

lemma AgreeOffNull.ms_eq {t t' : ProbTree α} {ν : Measure[t.ms] Ω} (h : AgreeOffNull t t' ν) :
    t.ms = t'.ms := by
  show MeasurableSpace.generateFrom _ = MeasurableSpace.generateFrom _
  rw [events, events, h.prefixes_eq]

/-- Two trees that agree off null leaves run to the same measure, on every set both runs
measure: a leaf without mass contributes nothing however it is continued. -/
lemma fixpoint_agreeOffNull :
    ∀ {t t' : ProbTree α} (ν : Measure[t.ms] Ω) (ν' : Measure[t'.ms] Ω),
      AgreeOffNull t t' ν → (∀ E, MeasurableSet[t.ms] E → ν E = ν' E) →
      ∀ E, MeasurableSet[(fixpoint ⟨t, ν⟩).1.ms] E →
        MeasurableSet[(fixpoint ⟨t', ν'⟩).1.ms] E →
        (fixpoint ⟨t, ν⟩).2 E = (fixpoint ⟨t', ν'⟩).2 E := by
  intro t
  induction t with
  | leaf n =>
    intro t' ν ν' hag hν E _ _
    cases t' with
    | leaf n' =>
      simp only [AgreeOffNull] at hag
      have huniv : ν Set.univ = ν' Set.univ :=
        hν _ (by rw [ms_leaf]; exact @MeasurableSet.univ _ ⊥)
      rw [measure_congr_tree (fixpoint_leaf n ν) E, measure_congr_tree (fixpoint_leaf n' ν') E]
      show (ν Set.univ • (fixpoint (rootTree n)).2) E
        = (ν' Set.univ • (fixpoint (rootTree n')).2) E
      rcases hag with rfl | h0
      · rw [huniv]
      · rw [smul_apply, smul_apply, ← huniv, h0, zero_smul, zero_smul]
    | node l' r' => exact hag.elim
  | node l r ihl ihr =>
    intro t' ν ν' hag hν E hE hE'
    cases t' with
    | leaf n' => exact hag.elim
    | node l' r' =>
      simp only [AgreeOffNull] at hag
      have hbr : ∀ b : Bool, ∀ S, MeasurableSet[(if b then l else r).ms] S →
          branchMeasure b ν S = branchMeasure b ν' S := by
        intro b S hS
        have hS' : MeasurableSet[(if b then l' else r').ms] S := by
          cases b
          · show MeasurableSet[r'.ms] S
            rw [← hag.2.ms_eq]; exact hS
          · show MeasurableSet[l'.ms] S
            rw [← hag.1.ms_eq]; exact hS
        rw [branchMeasure_apply' b ν hS, branchMeasure_apply' b ν' hS']
        exact hν _ ((measurable_descend b hS).inter (measurableSet_prefixEqEvent_singleton b))
      rw [congrArg Sigma.fst (fixpoint_node ν)] at hE
      rw [congrArg Sigma.fst (fixpoint_node ν')] at hE'
      rw [measure_congr_tree (fixpoint_node ν) E, measure_congr_tree (fixpoint_node ν') E]
      show joinMeasure _ _ E = joinMeasure _ _ E
      rw [joinMeasure_apply _ _ hE, joinMeasure_apply _ _ hE']
      have hT : MeasurableSet[(fixpoint ⟨l, branchMeasure true ν⟩).1.ms]
          (consFlip true ⁻¹' E) := by
        simpa using measurable_consFlip (l := (fixpoint ⟨l, branchMeasure true ν⟩).1)
          (r := (fixpoint ⟨r, branchMeasure false ν⟩).1) true hE
      have hT' : MeasurableSet[(fixpoint ⟨l', branchMeasure true ν'⟩).1.ms]
          (consFlip true ⁻¹' E) := by
        simpa using measurable_consFlip (l := (fixpoint ⟨l', branchMeasure true ν'⟩).1)
          (r := (fixpoint ⟨r', branchMeasure false ν'⟩).1) true hE'
      have hF : MeasurableSet[(fixpoint ⟨r, branchMeasure false ν⟩).1.ms]
          (consFlip false ⁻¹' E) := by
        simpa using measurable_consFlip (l := (fixpoint ⟨l, branchMeasure true ν⟩).1)
          (r := (fixpoint ⟨r, branchMeasure false ν⟩).1) false hE
      have hF' : MeasurableSet[(fixpoint ⟨r', branchMeasure false ν'⟩).1.ms]
          (consFlip false ⁻¹' E) := by
        simpa using measurable_consFlip (l := (fixpoint ⟨l', branchMeasure true ν'⟩).1)
          (r := (fixpoint ⟨r', branchMeasure false ν'⟩).1) false hE'
      rw [ihl (t' := l') (branchMeasure true ν) (branchMeasure true ν') hag.1 (hbr true) _ hT hT',
        ihr (t' := r') (branchMeasure false ν) (branchMeasure false ν') hag.2 (hbr false) _ hF hF']

/-- Two `toTree`s over the same footprint agree off null leaves when their programs agree at
the atoms that carry mass. -/
lemma agreeOffNull_toTree_go (bfpsp : BoundedFootprintPsp) (valid : ✓bfpsp.psp)
    (P₁ P₂ : bfpsp.atoms → BernoulliM α)
    (ν : Measure[(ValidPSp.toPSpace ⟨bfpsp.psp, valid⟩).ms] Ω)
    (hP : ∀ X : bfpsp.atoms, ν X.1 ≠ 0 → P₁ X = P₂ X) :
    ∀ (p : BoolSeq), (∀ X : bfpsp.atoms, bfpsp.prefixes X <+: p → bfpsp.prefixes X = p) →
      ∀ W : TreeWithMeasure α, W.1 = toTree.go bfpsp P₁ p →
        (∀ q ∈ W.1.prefixes, W.2 (prefixEqEvent q) = ν (prefixEqEvent (p ++ q))) →
        AgreeOffNull W.1 (toTree.go bfpsp P₂ p) W.2 := by
  intro p
  induction p using toTree.go.induct bfpsp with
  | case1 p leafy =>
    rintro hp ⟨t, μ⟩ hW hμ
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    rw [toTree.go] at hW
    simp only [leafy, ↓reduceDIte] at hW
    subst hW
    have hpC : bfpsp.prefixes leafy.choose = p := hp _ leafy.choose_spec
    have hC : leafy.choose.1 = prefixEqEvent p := by
      rw [atom_eq_prefixEqEvent bfpsp leafy.choose, hpC]
    have hmass : μ Set.univ = ν leafy.choose.1 := by
      rw [hC, ← prefixEqEvent_nil, hμ [] (by simp), List.append_nil]
    simp only [AgreeOffNull]
    by_cases h0 : ν leafy.choose.1 = 0
    · exact Or.inr (hmass.trans h0)
    · exact Or.inl (hP _ h0)
  | case2 p leafy ihl ihr =>
    rintro hp ⟨t, μ⟩ hW hμ
    rw [toTree.go]
    simp only [leafy, ↓reduceDIte]
    rw [toTree.go] at hW
    simp only [leafy, ↓reduceDIte] at hW
    subst hW
    have hstep : ∀ b : Bool, ∀ X : bfpsp.atoms,
        bfpsp.prefixes X <+: p ++ [b] → bfpsp.prefixes X = p ++ [b] := by
      intro b X hX
      by_cases hle : (bfpsp.prefixes X).length ≤ p.length
      · exact absurd ⟨X, List.prefix_of_prefix_length_le hX (List.prefix_append _ _) hle⟩ leafy
      · exact hX.eq_of_length (by have := hX.length_le; simp at this ⊢; omega)
    simp only [AgreeOffNull]
    constructor
    · refine ihl (hstep true) ⟨_, branchMeasure true μ⟩ rfl fun q hq ↦ ?_
      rw [branchMeasure_prefixEqEvent true μ hq, hμ (true :: q) (mem_prefixes_node true hq)]
      simp
    · refine ihr (hstep false) ⟨_, branchMeasure false μ⟩ rfl fun q hq ↦ ?_
      rw [branchMeasure_prefixEqEvent false μ hq, hμ (false :: q) (mem_prefixes_node false hq)]
      simp

/-! ### Running a tree, then continuing it -/

lemma fixpoint_congr {t t' : ProbTree α} (ht : t = t') (μ : Measure[t.ms] Ω)
    (μ' : Measure[t'.ms] Ω) (hμ : ∀ E, MeasurableSet[t.ms] E → μ E = μ' E) :
    fixpoint ⟨t, μ⟩ = fixpoint ⟨t', μ'⟩ := by
  subst ht
  rw [measure_ext hμ]

/-- `fixpoint_node`, at a measure given only through its values. -/
lemma fixpoint_node_of_agree {l r : ProbTree α} (ν : Measure[(ProbTree.node l r).ms] Ω)
    (μₗ : Measure[l.ms] Ω) (μᵣ : Measure[r.ms] Ω)
    (hν : ∀ E, MeasurableSet[(ProbTree.node l r).ms] E → ν E = joinMeasure μₗ μᵣ E) :
    fixpoint ⟨.node l r, ν⟩
      = ⟨.node (fixpoint ⟨l, μₗ⟩).1 (fixpoint ⟨r, μᵣ⟩).1,
         joinMeasure (fixpoint ⟨l, μₗ⟩).2 (fixpoint ⟨r, μᵣ⟩).2⟩ := by
  rw [measure_ext hν, fixpoint_node, branchMeasure_joinMeasure_true,
    branchMeasure_joinMeasure_false]

/-- A measure on a tree, moved to a tree of the same σ-algebra.  The trees may carry
different value types: a continued tree has the σ-algebra of the tree it continues. -/
lemma cast_apply_of_ms_eq {β : Type} {t : ProbTree α} {t' : ProbTree β} (h : t'.ms = t.ms)
    (μ : Measure[t.ms] Ω) {E : Set Ω} (hE : MeasurableSet[t'.ms] E) :
    (μ.cast t'.ms) E = μ E :=
  Measure.le_preserves_measure (h := le_of_eq h) (μ := μ) (hu := hE)

/-- Running `n >>= f` from the root is running `n`, then continuing every leaf with `f`. -/
lemma fixpoint_rootTree_bind {β : Type} (f : α → BernoulliM β) :
    ∀ (n : BernoulliM α) (ν : Measure[(bindLeaves f (fixpoint (rootTree n)).1).ms] Ω),
      (∀ E, MeasurableSet[(fixpoint (rootTree n)).1.ms] E → ν E = (fixpoint (rootTree n)).2 E) →
      fixpoint (rootTree (n >>= f)) = fixpoint ⟨bindLeaves f (fixpoint (rootTree n)).1, ν⟩ := by
  intro n
  induction n with
  | pure a =>
    intro ν hν
    rw [show ((PFunctor.FreeM.pure a : BernoulliM α) >>= f) = f a from rfl]
    refine fixpoint_congr ?_ (rootTree (f a)).2 ν fun E hE ↦ ?_
    · rw [congrArg Sigma.fst (fixpoint_rootTree_pure a)]
      rfl
    · rw [ms_leaf] at hE
      rcases MeasurableSpace.measurableSet_bot_iff.mp hE with rfl | rfl
      · simp
      · rw [rootTree_univ, hν Set.univ (@MeasurableSet.univ Ω _),
          measure_congr_tree (fixpoint_rootTree_pure a) Set.univ]
        exact (rootTree_univ _).symm
  | liftBind op c ih =>
    intro ν hν
    rw [show ((PFunctor.FreeM.liftBind op c : BernoulliM α) >>= f)
        = PFunctor.FreeM.liftBind op (fun u ↦ c u >>= f) from rfl,
      fixpoint_rootTree_liftBind op (fun u ↦ c u >>= f)]
    have hfst : (fixpoint (rootTree (PFunctor.FreeM.liftBind op c))).1
        = ProbTree.node (fixpoint (rootTree (c true))).1 (fixpoint (rootTree (c false))).1 :=
      congrArg Sigma.fst (fixpoint_rootTree_liftBind op c)
    have hsnd : ∀ G, (fixpoint (rootTree (PFunctor.FreeM.liftBind op c))).2 G
        = joinMeasure (flipWeight op.1 true • (fixpoint (rootTree (c true))).2)
            (flipWeight op.1 false • (fixpoint (rootTree (c false))).2) G :=
      fun G ↦ measure_congr_tree (fixpoint_rootTree_liftBind op c) G
    have ht : bindLeaves f (fixpoint (rootTree (PFunctor.FreeM.liftBind op c))).1
        = ProbTree.node (bindLeaves f (fixpoint (rootTree (c true))).1)
            (bindLeaves f (fixpoint (rootTree (c false))).1) := by
      rw [hfst]; rfl
    have hmsL := ms_bindLeaves f (fixpoint (rootTree (c true))).1
    have hmsR := ms_bindLeaves f (fixpoint (rootTree (c false))).1
    have hmsN : (ProbTree.node (bindLeaves f (fixpoint (rootTree (c true))).1)
        (bindLeaves f (fixpoint (rootTree (c false))).1)).ms
        = (bindLeaves f (fixpoint (rootTree (PFunctor.FreeM.liftBind op c))).1).ms := by
      rw [ht]
    have hmsN' : (ProbTree.node (bindLeaves f (fixpoint (rootTree (c true))).1)
        (bindLeaves f (fixpoint (rootTree (c false))).1)).ms
        = (ProbTree.node (fixpoint (rootTree (c true))).1 (fixpoint (rootTree (c false))).1).ms := by
      show MeasurableSpace.generateFrom _ = MeasurableSpace.generateFrom _
      rw [events, events]
      simp only [prefixes, prefixes_bindLeaves]
    -- the continued first runs, at measures that agree with the first runs'
    have hcL : ∀ E, MeasurableSet[(fixpoint (rootTree (c true))).1.ms] E →
        ((fixpoint (rootTree (c true))).2.cast
          (bindLeaves f (fixpoint (rootTree (c true))).1).ms) E
          = (fixpoint (rootTree (c true))).2 E := by
      intro E hE
      exact cast_apply_of_ms_eq hmsL _ (by rw [hmsL]; exact hE)
    have hcR : ∀ E, MeasurableSet[(fixpoint (rootTree (c false))).1.ms] E →
        ((fixpoint (rootTree (c false))).2.cast
          (bindLeaves f (fixpoint (rootTree (c false))).1).ms) E
          = (fixpoint (rootTree (c false))).2 E := by
      intro E hE
      exact cast_apply_of_ms_eq hmsR _ (by rw [hmsR]; exact hE)
    have ihT := ih true _ hcL
    have ihF := ih false _ hcR
    -- the measure on the node, as the join of the scaled continued first runs
    have hjoin : ∀ E, MeasurableSet[(ProbTree.node (bindLeaves f (fixpoint (rootTree (c true))).1)
        (bindLeaves f (fixpoint (rootTree (c false))).1)).ms] E →
        (ν.cast (ProbTree.node (bindLeaves f (fixpoint (rootTree (c true))).1)
          (bindLeaves f (fixpoint (rootTree (c false))).1)).ms) E
        = joinMeasure
            (flipWeight op.1 true • (fixpoint (rootTree (c true))).2.cast
              (bindLeaves f (fixpoint (rootTree (c true))).1).ms)
            (flipWeight op.1 false • (fixpoint (rootTree (c false))).2.cast
              (bindLeaves f (fixpoint (rootTree (c false))).1).ms) E := by
      intro E hE
      have hE'' : MeasurableSet[(ProbTree.node (fixpoint (rootTree (c true))).1
          (fixpoint (rootTree (c false))).1).ms] E := by
        rw [← hmsN']; exact hE
      have hT : MeasurableSet[(bindLeaves f (fixpoint (rootTree (c true))).1).ms]
          (consFlip true ⁻¹' E) := by
        simpa using measurable_consFlip (l := bindLeaves f (fixpoint (rootTree (c true))).1)
          (r := bindLeaves f (fixpoint (rootTree (c false))).1) true hE
      have hF : MeasurableSet[(bindLeaves f (fixpoint (rootTree (c false))).1).ms]
          (consFlip false ⁻¹' E) := by
        simpa using measurable_consFlip (l := bindLeaves f (fixpoint (rootTree (c true))).1)
          (r := bindLeaves f (fixpoint (rootTree (c false))).1) false hE
      rw [cast_apply_of_ms_eq hmsN ν hE, hν E (by rw [hfst]; exact hE''), hsnd,
        joinMeasure_apply _ _ hE'', joinMeasure_apply _ _ hE, smul_apply,
        smul_apply, smul_apply, smul_apply,
        cast_apply_of_ms_eq hmsL (fixpoint (rootTree (c true))).2 hT,
        cast_apply_of_ms_eq hmsR (fixpoint (rootTree (c false))).2 hF]
    rw [fixpoint_congr ht ν (ν.cast _)
        (fun E hE ↦ (cast_apply_of_ms_eq hmsN ν (by rw [hmsN]; exact hE)).symm),
      fixpoint_node_of_agree _ _ _ hjoin,
      fixpoint_smul (flipWeight op.1 true) ((fixpoint (rootTree (c true))).2.cast
        (bindLeaves f (fixpoint (rootTree (c true))).1).ms),
      fixpoint_smul (flipWeight op.1 false) ((fixpoint (rootTree (c false))).2.cast
        (bindLeaves f (fixpoint (rootTree (c false))).1).ms),
      ihT, ihF]

/-- **Running, then continuing.**  Running a tree continued by `f` is running the tree and
then continuing every leaf the run ends at with `f`. -/
lemma fixpoint_bindLeaves {β : Type} (f : α → BernoulliM β) :
    ∀ (t : ProbTree α) (ν : Measure[t.ms] Ω) (ν' : Measure[(bindLeaves f t).ms] Ω),
      (∀ E, MeasurableSet[t.ms] E → ν' E = ν E) →
      ∀ (ν'' : Measure[(bindLeaves f (fixpoint ⟨t, ν⟩).1).ms] Ω),
        (∀ E, MeasurableSet[(fixpoint ⟨t, ν⟩).1.ms] E → ν'' E = (fixpoint ⟨t, ν⟩).2 E) →
        fixpoint ⟨bindLeaves f t, ν'⟩ = fixpoint ⟨bindLeaves f (fixpoint ⟨t, ν⟩).1, ν''⟩ := by
  intro t
  induction t with
  | leaf n =>
    intro ν ν' hν' ν'' hν''
    have hfst : (fixpoint ⟨ProbTree.leaf n, ν⟩).1 = (fixpoint (rootTree n)).1 := by
      rw [fixpoint_leaf n ν]
    have hsnd : ∀ G, (fixpoint ⟨ProbTree.leaf n, ν⟩).2 G = ν Set.univ * (fixpoint (rootTree n)).2 G :=
      fun G ↦ (measure_congr_tree (fixpoint_leaf n ν) G).trans (by
        show (ν Set.univ • (fixpoint (rootTree n)).2) G = _
        rw [smul_apply, smul_eq_mul])
    have huniv : ν' Set.univ = ν Set.univ := hν' _ (by rw [ms_leaf]; exact @MeasurableSet.univ _ ⊥)
    have hms := ms_bindLeaves f (fixpoint (rootTree n)).1
    have ht : bindLeaves f (fixpoint ⟨ProbTree.leaf n, ν⟩).1 = bindLeaves f (fixpoint (rootTree n)).1 := by
      rw [hfst]
    have hmsN : (bindLeaves f (fixpoint (rootTree n)).1).ms
        = (bindLeaves f (fixpoint ⟨ProbTree.leaf n, ν⟩).1).ms := by rw [ht]
    have hcn : ∀ E, MeasurableSet[(fixpoint (rootTree n)).1.ms] E →
        ((fixpoint (rootTree n)).2.cast (bindLeaves f (fixpoint (rootTree n)).1).ms) E
          = (fixpoint (rootTree n)).2 E := by
      intro E hE
      exact cast_apply_of_ms_eq hms _ (by rw [hms]; exact hE)
    have hbind := fixpoint_rootTree_bind f n _ hcn
    have hagree : ∀ E, MeasurableSet[(bindLeaves f (fixpoint ⟨ProbTree.leaf n, ν⟩).1).ms] E →
        ν'' E = (ν Set.univ • (fixpoint (rootTree n)).2.cast
          (bindLeaves f (fixpoint (rootTree n)).1).ms) E := by
      intro E hE
      have hE' : MeasurableSet[(bindLeaves f (fixpoint (rootTree n)).1).ms] E := by
        rw [hmsN]; exact hE
      have hE'' : MeasurableSet[(fixpoint (rootTree n)).1.ms] E := by
        rw [← hms]; exact hE'
      rw [hν'' E (by rw [hfst]; exact hE''), hsnd, smul_apply, smul_eq_mul,
        cast_apply_of_ms_eq hms (fixpoint (rootTree n)).2 hE']
    rw [fixpoint_congr ht ν'' _ hagree,
      fixpoint_smul (ν Set.univ) ((fixpoint (rootTree n)).2.cast
        (bindLeaves f (fixpoint (rootTree n)).1).ms),
      ← hbind]
    show fixpoint ⟨ProbTree.leaf (n >>= f), ν'⟩ = _
    rw [fixpoint_leaf (n >>= f) ν']
    exact congrArg (fun k : ℝ≥0∞ ↦ (⟨(fixpoint (rootTree (n >>= f))).1,
      k • (fixpoint (rootTree (n >>= f))).2⟩ : TreeWithMeasure β)) huniv
  | node l r ihl ihr =>
    intro ν ν' hν' ν'' hν''
    have hfst : (fixpoint ⟨ProbTree.node l r, ν⟩).1
        = ProbTree.node (fixpoint ⟨l, branchMeasure true ν⟩).1 (fixpoint ⟨r, branchMeasure false ν⟩).1 :=
      congrArg Sigma.fst (fixpoint_node ν)
    have hsnd : ∀ G, (fixpoint ⟨ProbTree.node l r, ν⟩).2 G
        = joinMeasure (fixpoint ⟨l, branchMeasure true ν⟩).2 (fixpoint ⟨r, branchMeasure false ν⟩).2 G :=
      fun G ↦ measure_congr_tree (fixpoint_node ν) G
    have ht : bindLeaves f (fixpoint ⟨ProbTree.node l r, ν⟩).1
        = ProbTree.node (bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1)
            (bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1) := by
      rw [hfst]; rfl
    have hmsL := ms_bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1
    have hmsR := ms_bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1
    have hmsN : (ProbTree.node (bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1)
        (bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1)).ms
        = (bindLeaves f (fixpoint ⟨ProbTree.node l r, ν⟩).1).ms := by rw [ht]
    have hmsN' : (ProbTree.node (bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1)
        (bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1)).ms
        = (ProbTree.node (fixpoint ⟨l, branchMeasure true ν⟩).1
            (fixpoint ⟨r, branchMeasure false ν⟩).1).ms := by
      show MeasurableSpace.generateFrom _ = MeasurableSpace.generateFrom _
      rw [events, events]
      simp only [prefixes, prefixes_bindLeaves]
    -- the branch measures of `ν'` agree with those of `ν`
    have hbr : ∀ b : Bool, ∀ S, MeasurableSet[(if b then l else r).ms] S →
        branchMeasure (l := bindLeaves f l) (r := bindLeaves f r) b ν' S = branchMeasure b ν S := by
      intro b S hS
      have hS' : MeasurableSet[(if b then bindLeaves f l else bindLeaves f r).ms] S := by
        cases b
        · show MeasurableSet[(bindLeaves f r).ms] S
          rw [ms_bindLeaves]; exact hS
        · show MeasurableSet[(bindLeaves f l).ms] S
          rw [ms_bindLeaves]; exact hS
      rw [branchMeasure_apply' b ν' hS', branchMeasure_apply' b ν hS]
      exact hν' _ ((measurable_descend b hS).inter (measurableSet_prefixEqEvent_singleton b))
    -- the continued sub-runs, at measures that agree with the sub-runs'
    have hcL : ∀ E, MeasurableSet[(fixpoint ⟨l, branchMeasure true ν⟩).1.ms] E →
        ((fixpoint ⟨l, branchMeasure true ν⟩).2.cast
          (bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1).ms) E
          = (fixpoint ⟨l, branchMeasure true ν⟩).2 E := by
      intro E hE
      exact cast_apply_of_ms_eq hmsL _ (by rw [hmsL]; exact hE)
    have hcR : ∀ E, MeasurableSet[(fixpoint ⟨r, branchMeasure false ν⟩).1.ms] E →
        ((fixpoint ⟨r, branchMeasure false ν⟩).2.cast
          (bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1).ms) E
          = (fixpoint ⟨r, branchMeasure false ν⟩).2 E := by
      intro E hE
      exact cast_apply_of_ms_eq hmsR _ (by rw [hmsR]; exact hE)
    have ihT := ihl (branchMeasure true ν) (branchMeasure true ν') (hbr true) _ hcL
    have ihF := ihr (branchMeasure false ν) (branchMeasure false ν') (hbr false) _ hcR
    -- the measure on the node, as the join of the continued sub-runs
    have hjoin : ∀ E, MeasurableSet[(ProbTree.node (bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1)
        (bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1)).ms] E →
        (ν''.cast (ProbTree.node (bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1)
          (bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1)).ms) E
        = joinMeasure
            ((fixpoint ⟨l, branchMeasure true ν⟩).2.cast
              (bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1).ms)
            ((fixpoint ⟨r, branchMeasure false ν⟩).2.cast
              (bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1).ms) E := by
      intro E hE
      have hE'' : MeasurableSet[(ProbTree.node (fixpoint ⟨l, branchMeasure true ν⟩).1
          (fixpoint ⟨r, branchMeasure false ν⟩).1).ms] E := by
        rw [← hmsN']; exact hE
      have hT : MeasurableSet[(bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1).ms]
          (consFlip true ⁻¹' E) := by
        simpa using measurable_consFlip (l := bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1)
          (r := bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1) true hE
      have hF : MeasurableSet[(bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1).ms]
          (consFlip false ⁻¹' E) := by
        simpa using measurable_consFlip (l := bindLeaves f (fixpoint ⟨l, branchMeasure true ν⟩).1)
          (r := bindLeaves f (fixpoint ⟨r, branchMeasure false ν⟩).1) false hE
      rw [cast_apply_of_ms_eq hmsN ν'' hE, hν'' E (by rw [hfst]; exact hE''), hsnd,
        joinMeasure_apply _ _ hE'', joinMeasure_apply _ _ hE,
        cast_apply_of_ms_eq hmsL (fixpoint ⟨l, branchMeasure true ν⟩).2 hT,
        cast_apply_of_ms_eq hmsR (fixpoint ⟨r, branchMeasure false ν⟩).2 hF]
    show fixpoint ⟨ProbTree.node (bindLeaves f l) (bindLeaves f r), ν'⟩ = _
    rw [fixpoint_node ν', ihT, ihF,
      fixpoint_congr ht ν'' (ν''.cast _)
        (fun E hE ↦ (cast_apply_of_ms_eq hmsN ν'' (by rw [hmsN]; exact hE)).symm),
      fixpoint_node_of_agree _ _ _ hjoin]

/-! ### Reweighting a footprint

Changing a footprint's measure while keeping its atoms and prefixes.  `toTree` is then
invariant (`toTree_reweight`), and so is everything read off the atoms and prefixes alone;
what changes is which atoms the run prunes. -/

/-- A footprint with its measure replaced. -/
@[expose]
def BoundedFootprintPsp.reweight (b : BoundedFootprintPsp) (h : ✓b.psp)
    (ν : Measure[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] Ω) (hν : IsProbabilityMeasure ν) :
    BoundedFootprintPsp where
  psp := .some ⟨⟨(ValidPSp.toPSpace ⟨b.psp, h⟩).ms, ν⟩, hν⟩
  atoms := b.atoms
  measurable := fun X hX h' ↦ by
    rw [ValidPSp.toPSpace_eq h' rfl, PSpace.ms_mk]
    exact b.measurable X hX h
  sigmaAgrees := fun h' ↦ by
    rw [ValidPSp.toPSpace_eq h' rfl, PSpace.ms_mk]
    exact b.sigmaAgrees h
  disjoint := b.disjoint
  prefixes := b.prefixes
  agreeOnPrefix := b.agreeOnPrefix
  determinedByPrefix := b.determinedByPrefix
  pathInTreeValid := b.pathInTreeValid
  complete := b.complete

lemma reweight_valid {b : BoundedFootprintPsp} {h : ✓b.psp}
    {ν : Measure[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] Ω} {hν : IsProbabilityMeasure ν} :
    ✓(BoundedFootprintPsp.reweight b h ν hν).psp := Option.some_ne_none _

/-- A reweighted footprint's measure is the new measure. -/
lemma reweight_μ_apply {b : BoundedFootprintPsp} {h : ✓b.psp}
    {ν : Measure[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] Ω} {hν : IsProbabilityMeasure ν}
    (s : Set Ω) :
    (ValidPSp.toPSpace ⟨(BoundedFootprintPsp.reweight b h ν hν).psp, reweight_valid⟩).μ s
      = ν s := by
  rw [ValidPSp.toPSpace_eq reweight_valid rfl]
  exact PSpace.μ_mk_apply _ _ _

/-- Reweighting keeps the atoms, so a tape lands in the same atom. -/
lemma reweight_atomOf {b : BoundedFootprintPsp} {h : ✓b.psp}
    {ν : Measure[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] Ω} {hν : IsProbabilityMeasure ν} (ρ : Ω) :
    (BoundedFootprintPsp.reweight b h ν hν).atomOf ρ = b.atomOf ρ :=
  ProbSpace.BoundedFootprintPsp.atomOf_eq (b := BoundedFootprintPsp.reweight b h ν hν)
    (X := b.atomOf ρ) ProbSpace.BoundedFootprintPsp.mem_atomOf

/-! ### The space a run lands in -/

/-- The space a run lands in, with the tree spelled out. -/
lemma run_psp_eq [Inhabited α] (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) :
    (run m b).1.psp
      = .some ⟨⟨(fixpoint (⟨toTree b (prunePrograms b h (fun _ ↦ m)),
            (ValidPSp.toPSpace ⟨b.psp, h⟩).μ.cast
              (toTree b (prunePrograms b h (fun _ ↦ m))).ms⟩ : TreeWithMeasure α)).1.ms,
          (fixpoint (⟨toTree b (prunePrograms b h (fun _ ↦ m)),
            (ValidPSp.toPSpace ⟨b.psp, h⟩).μ.cast
              (toTree b (prunePrograms b h (fun _ ↦ m))).ms⟩ : TreeWithMeasure α)).2⟩,
          inferInstance⟩ := by
  rw [run, interp_bernoulliM, bigStep, dite_eq_left h]
  exact ofTree_psp' _ _

/-! ### The randomness a run adds

`runValue` records what a program reports; `runPath` records *how it got there* -- the bits
it actually read.  The σ-algebra that generates is the randomness the run contributes on top
of the footprint it started from. -/

/-- The path a run takes from a footprint: the program's own path on the tape left after the
tape's atom prefix.  This reads only the atoms and their prefixes. -/
def footprintPath (b : BoundedFootprintPsp) (m : BernoulliM α) : Ω → BoolSeq :=
  fun ρ ↦ runPath m (shiftBy (b.prefixes (b.atomOf ρ)).length ρ)

/-- The tapes in the atoms a footprint gives no mass: the ones a run from it does not touch. -/
def deadAtoms (b : BoundedFootprintPsp) (h : ✓b.psp) : Set Ω :=
  {ρ | (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (b.atomOf ρ).1 = 0}

lemma mem_deadAtoms {b : BoundedFootprintPsp} {h : ✓b.psp} {ρ : Ω} :
    ρ ∈ deadAtoms b h ↔ (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (b.atomOf ρ).1 = 0 := by
  rfl

/-- The dead atoms of a reweighted footprint are the atoms the new measure gives no mass. -/
lemma mem_deadAtoms_reweight {b : BoundedFootprintPsp} {h : ✓b.psp}
    {ν : Measure[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] Ω} {hν : IsProbabilityMeasure ν} {ρ : Ω} :
    ρ ∈ deadAtoms (BoundedFootprintPsp.reweight b h ν hν) reweight_valid
      ↔ ν (b.atomOf ρ).1 = 0 := by
  simp only [deadAtoms, Set.mem_ofPred_eq, reweight_μ_apply, reweight_atomOf]

lemma deadAtoms_measurableSet (b : BoundedFootprintPsp) (h : ✓b.psp) :
    MeasurableSet[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] (deadAtoms b h) :=
  measurableSet_preimage_atomOf b h {X | (ValidPSp.toPSpace ⟨b.psp, h⟩).μ X.1 = 0}

lemma deadAtoms_null (b : BoundedFootprintPsp) (h : ✓b.psp) :
    (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (deadAtoms b h) = 0 :=
  measure_preimage_atomOf_null b h {X | (ValidPSp.toPSpace ⟨b.psp, h⟩).μ X.1 = 0} fun _ hX ↦ hX

/-- The path a *pruned* run takes from a footprint: `none` on the atoms that carry no mass,
which the run does not refine, and the program's own path on the rest.  Recording the dead
atoms as `none` rather than as an empty path keeps them measurable for the run, which is what
lets a fibre's run, which prunes more, be compared with the run it came from. -/
noncomputable def prunedPath (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) :
    Ω → Option BoolSeq :=
  fun ρ ↦ if ρ ∈ deadAtoms b h then none else some (footprintPath b m ρ)

/-- The randomness a run adds, as a σ-algebra: the pruned path.  On a footprint that is not a
probability space nothing runs, and nothing is fresh. -/
@[instance_reducible]
noncomputable def freshMs (b : BoundedFootprintPsp) (m : BernoulliM α) : MeasurableSpace Ω :=
  if h : ✓b.psp then MeasurableSpace.comap (prunedPath b h m) ⊤ else ⊥

lemma freshMs_of_valid (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) :
    freshMs b m = MeasurableSpace.comap (prunedPath b h m) ⊤ := by
  rw [freshMs, dite_eq_left h]

/-- The pruned path, read off the pruned tree. -/
lemma prunedPath_eq_leafPath (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) :
    prunedPath b h m = fun ρ ↦ if ρ ∈ deadAtoms b h then none
      else some (leafPath (toTree b (prunePrograms b h (fun _ ↦ m))) ρ) := by
  funext ρ
  unfold prunedPath
  split_ifs with h0
  · rfl
  · rw [leafPath_toTree]
    have h0' : ¬ (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (b.atomOf ρ).1 = 0 := h0
    unfold prunePrograms
    rw [ite_eq_right h0']
    rfl

/-- The preimage under a function that is constant on `N` and `g` elsewhere. -/
lemma preimage_ite_mem {β : Type} (N : Set Ω) (c : β) (g : Ω → β) (O : Set β) :
    (fun ρ ↦ if ρ ∈ N then c else g ρ) ⁻¹' O
      = (N ∩ {_ρ | c ∈ O}) ∪ (Nᶜ ∩ g ⁻¹' O) := by
  ext ρ
  by_cases hρ : ρ ∈ N <;> simp [hρ]

/-- A function that is constant where `p` holds and `g` elsewhere generates no more than
`{p}` and `g` do.  The decidability of `p` is left to unification, so that this applies to an
`if` however its decidability was found. -/
lemma comap_ite_le {β : Type} (p : Ω → Prop) {_ : DecidablePred p} (c : β) (g : Ω → β) :
    MeasurableSpace.comap (fun ρ ↦ if p ρ then c else g ρ) ⊤
      ≤ MeasurableSpace.generateFrom {{ρ | p ρ}} ⊔ MeasurableSpace.comap g ⊤ := by
  rintro _ ⟨O, -, rfl⟩
  have hN : MeasurableSet[MeasurableSpace.generateFrom {{ρ | p ρ}} ⊔ MeasurableSpace.comap g ⊤]
      {ρ | p ρ} :=
    (le_sup_left : MeasurableSpace.generateFrom {{ρ | p ρ}} ≤ _) _
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _))
  have hg : MeasurableSet[MeasurableSpace.generateFrom {{ρ | p ρ}} ⊔ MeasurableSpace.comap g ⊤]
      (g ⁻¹' O) :=
    (le_sup_right : MeasurableSpace.comap g ⊤ ≤ _) _ ⟨O, MeasurableSpace.measurableSet_top, rfl⟩
  have hpre : (fun ρ ↦ if p ρ then c else g ρ) ⁻¹' O
      = ({ρ | p ρ} ∩ {_ρ | c ∈ O}) ∪ ({ρ | p ρ}ᶜ ∩ g ⁻¹' O) := by
    ext ρ
    by_cases hρ : p ρ <;> simp [hρ]
  rw [hpre]
  refine MeasurableSet.union (MeasurableSet.inter hN ?_) (MeasurableSet.inter hN.compl hg)
  by_cases hc : c ∈ O
  · simp only [hc, Set.ofPred_true]
    exact @MeasurableSet.univ Ω (MeasurableSpace.generateFrom {{ρ | p ρ}} ⊔ MeasurableSpace.comap g ⊤)
  · simp only [hc, Set.ofPred_false]
    exact @MeasurableSet.empty Ω (MeasurableSpace.generateFrom {{ρ | p ρ}} ⊔ MeasurableSpace.comap g ⊤)

/-- The value a run reports is part of the randomness it adds: on an atom that carries mass
it is the program's value along the path read, and on the rest it is a constant, as is the
path.  Needed for the locality clause of `wp` in `WP_SAMP`. -/
lemma comap_result_le_freshMs [Inhabited α] (b : BoundedFootprintPsp) (m : BernoulliM α) :
    MeasurableSpace.comap (result (run m b)) ⊤ ≤ freshMs b m := by
  unfold freshMs
  split_ifs with h
  · -- the value reported is the program run on the tape that spells out the pruned path
    have hres : result (run m b) = fun ρ ↦ (prunedPath b h m ρ).elim
        (runValue m (fun _ ↦ false)) (fun π ↦ runValue m (tapeOf π)) := by
      rw [result_run_eq_leafValue b m h]
      funext ρ
      rw [leafValue_toTree]
      by_cases h0 : ρ ∈ deadAtoms b h
      · have h0' : (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (b.atomOf ρ).1 = 0 := h0
        simp only [prunePrograms, prunedPath, h0, h0', ↓reduceIte]
        rfl
      · have h0' : ¬ (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (b.atomOf ρ).1 = 0 := h0
        simp only [prunePrograms, prunedPath, h0, h0', ↓reduceIte]
        exact runValue_eq_of_runPath_eq m (runPath_tapeOf m _).symm
    rw [hres]
    rintro _ ⟨T, -, rfl⟩
    exact ⟨(fun o : Option BoolSeq ↦ o.elim (runValue m (fun _ ↦ false))
      (fun π ↦ runValue m (tapeOf π))) ⁻¹' T, MeasurableSpace.measurableSet_top, rfl⟩
  · -- nothing runs, and a constant measures nothing
    classical
    have hres : result (run m b) = fun _ ↦ default := by
      rw [run, interp_bernoulliM, bigStep, dite_eq_right h]
      rfl
    rw [hres]
    rintro _ ⟨T, -, rfl⟩
    rw [Set.preimage_const]
    split_ifs
    · exact @MeasurableSet.univ Ω ⊥
    · exact @MeasurableSet.empty Ω ⊥

/-- The dead atoms are measurable for the randomness a run adds: they are where the pruned
path is `none`. -/
lemma deadAtoms_measurableSet_freshMs (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) :
    MeasurableSet[freshMs b m] (deadAtoms b h) := by
  rw [freshMs_of_valid b h m]
  refine ⟨{none}, MeasurableSpace.measurableSet_top, ?_⟩
  ext ρ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, prunedPath]
  by_cases hd : ρ ∈ deadAtoms b h
  · simp [hd]
  · simp [hd]

/-- Reweighting a footprint prunes at the atoms the new measure gives no mass, and nowhere
else differs from the original run's pruned path, as long as the new measure is absolutely
continuous w.r.t. the old one on the atoms. -/
lemma prunedPath_reweight (b : BoundedFootprintPsp) (h : ✓b.psp)
    (ν : Measure[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] Ω) (hν : IsProbabilityMeasure ν)
    (m : BernoulliM α)
    (hac : ∀ ρ, (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (b.atomOf ρ).1 = 0 → ν (b.atomOf ρ).1 = 0) :
    prunedPath (BoundedFootprintPsp.reweight b h ν hν) reweight_valid m
      = fun ρ ↦ if ν (b.atomOf ρ).1 = 0 then none else prunedPath b h m ρ := by
  funext ρ
  unfold prunedPath
  by_cases hρ : ν (b.atomOf ρ).1 = 0
  · have h1 : ρ ∈ deadAtoms (BoundedFootprintPsp.reweight b h ν hν) reweight_valid :=
      mem_deadAtoms_reweight.2 hρ
    rw [ite_eq_left h1, ite_eq_left hρ]
  · have h1 : ρ ∉ deadAtoms (BoundedFootprintPsp.reweight b h ν hν) reweight_valid :=
      mt mem_deadAtoms_reweight.1 hρ
    have hdead : ρ ∉ deadAtoms b h := fun hd ↦ hρ (hac ρ hd)
    rw [ite_eq_right h1, ite_eq_right hρ, ite_eq_right hdead]
    simp only [footprintPath]
    rw [reweight_atomOf]
    rfl

/-- Reweighting a footprint changes what a run from it reports only on the atoms that one of
the two measures gives no mass: there the pruned programs differ. -/
lemma result_run_reweight [Inhabited α] {b : BoundedFootprintPsp} {h : ✓b.psp}
    {ν : Measure[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] Ω} {hν : IsProbabilityMeasure ν}
    (m : BernoulliM α) {ρ : Ω}
    (hρ : (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (b.atomOf ρ).1 ≠ 0) (hρ' : ν (b.atomOf ρ).1 ≠ 0) :
    result (run m (BoundedFootprintPsp.reweight b h ν hν)) ρ = result (run m b) ρ := by
  rw [result_run_eq_leafValue _ m reweight_valid, result_run_eq_leafValue b m h,
    leafValue_toTree, leafValue_toTree, reweight_atomOf]
  simp only [prunePrograms, reweight_μ_apply]
  split_ifs with h1 <;> first | rfl | exact absurd h1 hρ'

/-! ### The randomness a run adds is fresh

`fixpoint_pruned_inter`, for the path a program reads rather than the value it reports: the
bits a run reads past the footprint are independent of everything the footprint could
already measure. -/

/-- `g` is constant on each atom of `t`. -/
def ConstOnAtoms {γ : Type} (t : ProbTree α) (g : Ω → γ) : Prop :=
  ∀ q ∈ t.prefixes, ∀ ρ ∈ prefixEqEvent q, ∀ ρ' ∈ prefixEqEvent q, g ρ = g ρ'

/-- A function constant on atoms pulls every set back to a measurable one. -/
lemma ConstOnAtoms.measurableSet_preimage {γ : Type} {t : ProbTree α} {g : Ω → γ}
    (hg : ConstOnAtoms t g) (S : Set γ) : MeasurableSet[t.ms] (g ⁻¹' S) := by
  classical
  have hEq : g ⁻¹' S
      = ⋃ q ∈ t.prefixes.filter (fun q ↦ ∃ ρ ∈ prefixEqEvent q, g ρ ∈ S), prefixEqEvent q := by
    ext ρ
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    refine ⟨fun hρ ↦ ?_, ?_⟩
    · obtain ⟨q, hq, hρq⟩ := exists_prefix_mem t ρ
      exact ⟨q, ⟨hq, ρ, hρq, hρ⟩, hρq⟩
    · rintro ⟨q, ⟨hq, ρ', hρ'q, hρ'S⟩, hρq⟩
      rwa [hg q hq ρ hρq ρ' hρ'q]
  rw [hEq]
  exact Finset.measurableSet_biUnion _ fun q hq ↦
    measurableSet_prefixEqEvent (Finset.mem_filter.mp hq).1

lemma constOnAtoms_node {γ : Type} {l r : ProbTree α} {gt gf : Ω → γ}
    (hl : ConstOnAtoms l gt) (hr : ConstOnAtoms r gf) :
    ConstOnAtoms (ProbTree.node l r) (fun ρ ↦ if ρ 0 then gt (tailFlip ρ) else gf (tailFlip ρ)) := by
  intro q hq ρ hρ ρ' hρ'
  rcases mem_prefixes_node_iff.mp hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
  · rw [mem_prefixEqEvent_cons] at hρ hρ'
    simp only [hρ.1, hρ'.1, ↓reduceIte]
    exact hl q' hq' _ hρ.2 _ hρ'.2
  · rw [mem_prefixEqEvent_cons] at hρ hρ'
    simp only [hρ.1, hρ'.1, Bool.false_eq_true, ↓reduceIte]
    exact hr q' hq' _ hρ.2 _ hρ'.2

/-- A program's own run is finished exactly along the paths it reads. -/
lemma constOnAtoms_fixpoint_rootTree (m : BernoulliM α) :
    ConstOnAtoms (fixpoint (rootTree m)).1 (runPath m) := by
  induction m with
  | pure a =>
    rw [fixpoint_rootTree_pure]
    intro _ _ _ _ _ _
    rfl
  | liftBind op c ih =>
    rw [fixpoint_rootTree_liftBind op c]
    have heq : runPath (PFunctor.FreeM.liftBind op c)
        = fun ρ ↦ if ρ 0 then (fun ρ ↦ true :: runPath (c true) ρ) (tailFlip ρ)
          else (fun ρ ↦ false :: runPath (c false) ρ) (tailFlip ρ) := by
      funext ρ
      cases h0 : ρ 0 <;> simp [runPath, h0]
    rw [heq]
    exact constOnAtoms_node (l := (fixpoint (rootTree (c true))).1)
      (r := (fixpoint (rootTree (c false))).1)
      (gt := fun ρ ↦ true :: runPath (c true) ρ) (gf := fun ρ ↦ false :: runPath (c false) ρ)
      (fun q hq ρ hρ ρ' hρ' ↦ congrArg (true :: ·) (ih true q hq ρ hρ ρ' hρ'))
      (fun q hq ρ hρ ρ' hρ' ↦ congrArg (false :: ·) (ih false q hq ρ hρ ρ' hρ'))

/-- Running any tree reads a path that is constant on the atoms it ends at. -/
lemma constOnAtoms_fixpoint_leafPath : ∀ (t : ProbTree α) (ν : Measure[t.ms] Ω),
    ConstOnAtoms (fixpoint ⟨t, ν⟩).1 (leafPath t) := by
  intro t
  induction t with
  | leaf n =>
    intro ν
    rw [congrArg Sigma.fst (fixpoint_leaf n ν)]
    exact constOnAtoms_fixpoint_rootTree n
  | node l r ihl ihr =>
    intro ν
    rw [congrArg Sigma.fst (fixpoint_node ν)]
    exact constOnAtoms_node (ihl _) (ihr _)

/-- The law of the path a program reads. -/
def lawPath (m : BernoulliM α) (S : Set BoolSeq) : ℝ≥0∞ :=
  (fixpoint (rootTree m)).2 (runPath m ⁻¹' S)

/-- **Fresh paths, from a pruned tree.**  As `fixpoint_pruned_inter`, for the path read. -/
lemma fixpoint_pruned_inter_path {m : BernoulliM α} {c : α} :
    ∀ {t : ProbTree α} (ν : Measure[t.ms] Ω), IsPruned m c t ν → ∀ (S : Set BoolSeq)
      {E : Set Ω}, MeasurableSet[t.ms] E →
      (fixpoint ⟨t, ν⟩).2 (leafPath t ⁻¹' S ∩ E) = lawPath m S * ν E := by
  intro t
  induction t with
  | leaf n =>
    intro ν hp S E hE
    rw [ms_leaf] at hE
    simp only [IsPruned] at hp
    rcases hp with rfl | ⟨rfl, h0⟩
    · refine Eq.trans (measure_congr_tree (fixpoint_leaf _ ν) _) ?_
      rcases MeasurableSpace.measurableSet_bot_iff.mp hE with rfl | rfl
      · show (ν Set.univ • (fixpoint (rootTree _)).2) _ = _
        simp
      · show (ν Set.univ • (fixpoint (rootTree _)).2) _ = _
        rw [Set.inter_univ, smul_apply, smul_eq_mul, mul_comm]
        rfl
    · rw [measure_congr_tree (fixpoint_of_done (t := ⟨.leaf (.pure c), ν⟩) rfl) _]
      show ν _ = _
      rw [measure_mono_null (Set.subset_univ _) h0, measure_mono_null (Set.subset_univ _) h0,
        mul_zero]
  | node l r ihl ihr =>
    intro ν hp S E hE
    simp only [IsPruned] at hp
    have hGm : MeasurableSet[(fixpoint (⟨ProbTree.node l r, ν⟩ : TreeWithMeasure α)).1.ms]
        (leafPath (ProbTree.node l r) ⁻¹' S ∩ E) :=
      ((constOnAtoms_fixpoint_leafPath (ProbTree.node l r) ν).measurableSet_preimage S).inter
        (ms_le_fixpoint' (ProbTree.node l r) ν E hE)
    rw [congrArg Sigma.fst (fixpoint_node ν)] at hGm
    refine Eq.trans (measure_congr_tree (fixpoint_node ν) _) ?_
    show joinMeasure _ _ _ = _
    rw [joinMeasure_apply _ _ hGm, Set.preimage_inter, Set.preimage_inter]
    simp only [leafPath, preimage_consFlip_ite, Bool.false_eq_true, ↓reduceIte]
    rw [ihl _ hp.1 S (by simpa using measurable_consFlip (l := l) (r := r) true hE),
      ihr _ hp.2 S (by simpa using measurable_consFlip (l := l) (r := r) false hE),
      ← mul_add, ← joinMeasure_apply _ _ hE, joinMeasure_branchMeasure]

/-- **The randomness a run adds is fresh.**  The run's space measures it, and it is
independent of everything the footprint could already measure. -/
lemma run_fresh [Inhabited α] (b : BoundedFootprintPsp) (m : BernoulliM α) (h : ✓b.psp)
    {S : PSpace Ω} (hS : (run m b).1.psp = .some S) :
    freshMs b m ≤ S.ms ∧
      ∀ {F : Set Ω}, MeasurableSet[freshMs b m] F → ∀ {E : Set Ω},
        MeasurableSet[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] E →
          S.μ (F ∩ E) = S.μ F * (ValidPSp.toPSpace ⟨b.psp, h⟩).μ E := by
  set P := ValidPSp.toPSpace ⟨b.psp, h⟩ with hP
  set T := toTree b (prunePrograms b h (fun _ ↦ m)) with hT
  have hms : T.ms = P.ms := by rw [hT, toTree_ms_eq, b.sigmaAgrees h]
  set W : TreeWithMeasure α := fixpoint ⟨T, P.μ.cast T.ms⟩ with hW
  have hcast : ∀ {E : Set Ω}, MeasurableSet[T.ms] E → (P.μ.cast T.ms) E = P.μ E := fun hE ↦
    Measure.le_preserves_measure (h := le_of_eq hms) (μ := P.μ) (hu := hE)
  have hval := Option.some_injective _ ((run_psp_eq b h m).symm.trans hS)
  have hSms : S.ms = W.1.ms := by rw [← hval]; exact PSpace.ms_mk _ _
  have hSμ : ∀ G, S.μ G = W.2 G := fun G ↦ by rw [← hval]; exact PSpace.μ_mk_apply _ _ _
  have hTS : T.ms ≤ W.1.ms := ms_le_fixpoint' T _
  have hDT : MeasurableSet[T.ms] (deadAtoms b h) := by
    rw [hms]; exact deadAtoms_measurableSet b h
  have hDW : W.2 (deadAtoms b h) = 0 := by
    rw [hW, fixpoint_preserves' _ hDT, hcast hDT]; exact deadAtoms_null b h
  have hpp := prunedPath_eq_leafPath b h m
  have hsome : ∀ O : Set (Option BoolSeq),
      (fun ρ ↦ some (leafPath T ρ)) ⁻¹' O = leafPath T ⁻¹' (some ⁻¹' O) := fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [freshMs_of_valid b h m, hSms]
    rintro _ ⟨O, -, rfl⟩
    rw [hpp, preimage_ite_mem, hsome]
    refine MeasurableSet.union (MeasurableSet.inter (hTS _ hDT) ?_)
      (MeasurableSet.inter (hTS _ hDT).compl
        ((constOnAtoms_fixpoint_leafPath T _).measurableSet_preimage _))
    by_cases hc : (none : Option BoolSeq) ∈ O
    · simp only [hc, Set.ofPred_true]; exact @MeasurableSet.univ Ω W.1.ms
    · simp only [hc, Set.ofPred_false]; exact @MeasurableSet.empty Ω W.1.ms
  · intro F hF E hE
    rw [freshMs_of_valid b h m] at hF
    obtain ⟨O, -, rfl⟩ := hF
    rw [hpp, preimage_ite_mem, hsome]
    -- the dead atoms contribute nothing
    have hkill : ∀ G : Set Ω,
        W.2 (((deadAtoms b h ∩ {_ρ | (none : Option BoolSeq) ∈ O})
          ∪ ((deadAtoms b h)ᶜ ∩ leafPath T ⁻¹' (some ⁻¹' O))) ∩ G)
        = W.2 (leafPath T ⁻¹' (some ⁻¹' O) ∩ ((deadAtoms b h)ᶜ ∩ G)) := by
      intro G
      refine le_antisymm ?_ (measure_mono fun ρ ⟨h1, h2, h3⟩ ↦ ⟨Or.inr ⟨h2, h1⟩, h3⟩)
      calc W.2 (((deadAtoms b h ∩ {_ρ | (none : Option BoolSeq) ∈ O})
              ∪ ((deadAtoms b h)ᶜ ∩ leafPath T ⁻¹' (some ⁻¹' O))) ∩ G)
          ≤ W.2 (deadAtoms b h ∪ (leafPath T ⁻¹' (some ⁻¹' O) ∩ ((deadAtoms b h)ᶜ ∩ G))) :=
            measure_mono (by
              rintro ρ ⟨h1 | h1, hG⟩
              · exact Or.inl h1.1
              · exact Or.inr ⟨h1.2, h1.1, hG⟩)
        _ ≤ W.2 (deadAtoms b h) + W.2 (leafPath T ⁻¹' (some ⁻¹' O) ∩ ((deadAtoms b h)ᶜ ∩ G)) :=
            measure_union_le _ _
        _ = W.2 (leafPath T ⁻¹' (some ⁻¹' O) ∩ ((deadAtoms b h)ᶜ ∩ G)) := by
            rw [hDW, zero_add]
    have hE' : MeasurableSet[T.ms] E := by rw [hms]; exact hE
    have h1 := hkill E
    have h2 := hkill Set.univ
    simp only [Set.inter_univ] at h2
    rw [hSμ, hSμ, h1, h2, hW,
      fixpoint_pruned_inter_path _ (isPruned_toTree b h m) _ (hDT.compl.inter hE'),
      fixpoint_pruned_inter_path _ (isPruned_toTree b h m) _ hDT.compl,
      hcast (hDT.compl.inter hE'), hcast hDT.compl]
    have hDc : P.μ (deadAtoms b h)ᶜ = 1 := by
      have := P.2
      rw [prob_compl_eq_one_sub (deadAtoms_measurableSet b h), deadAtoms_null, tsub_zero]
    have hDE : P.μ ((deadAtoms b h)ᶜ ∩ E) = P.μ E := by
      rw [← Set.sdiff_eq_compl_inter]; exact measure_sdiff_null (deadAtoms_null b h)
    rw [hDE, hDc, mul_one]

/-! ### Finished trees, leaf by leaf -/

lemma done_leaf_iff {n : BernoulliM α} :
    (ProbTree.leaf n).done = true ↔ ∃ a, n = PFunctor.FreeM.pure a := by
  cases n with
  | pure a => simp [done]
  | liftBind op c =>
    constructor
    · intro h
      simp [done] at h
    · rintro ⟨a, h⟩
      cases h

lemma done_node_iff {l r : ProbTree α} :
    (ProbTree.node l r).done = true ↔ l.done = true ∧ r.done = true := by
  simp [done]

/-- A finished tree, relabelled at each leaf by `f` of the value the leaf reports, is the
tree continued with `f`. -/
lemma mapLeavesAt_eq_bindLeaves {β : Type} (f : α → BernoulliM β) (g : Ω → α) :
    ∀ (t : ProbTree α) (p : BoolSeq), t.done = true →
      (∀ q ∈ t.prefixes, t.followTape q = some (g (tapeOf (p ++ q)))) →
      mapLeavesAt (fun q ↦ f (g (tapeOf q))) t p = bindLeaves f t := by
  intro t
  induction t with
  | leaf n =>
    intro p hd hg
    obtain ⟨a, rfl⟩ := done_leaf_iff.mp hd
    have h := hg [] (mem_prefixes_leaf.mpr rfl)
    rw [List.append_nil] at h
    simp only [followTape, Option.some.injEq] at h
    show ProbTree.leaf (f (g (tapeOf p))) = ProbTree.leaf (PFunctor.FreeM.pure a >>= f)
    rw [← h]
    rfl
  | node l r ihl ihr =>
    intro p hd hg
    obtain ⟨hdl, hdr⟩ := done_node_iff.mp hd
    have hgl : ∀ q ∈ l.prefixes, l.followTape q = some (g (tapeOf (p ++ [true] ++ q))) := by
      intro q hq
      have := hg (true :: q) (mem_prefixes_node true (by simpa using hq))
      rw [List.append_assoc, List.singleton_append]
      exact this
    have hgr : ∀ q ∈ r.prefixes, r.followTape q = some (g (tapeOf (p ++ [false] ++ q))) := by
      intro q hq
      have := hg (false :: q) (mem_prefixes_node false (by simpa using hq))
      rw [List.append_assoc, List.singleton_append]
      exact this
    show ProbTree.node _ _ = ProbTree.node _ _
    rw [ihl (p ++ [true]) hdl hgl, ihr (p ++ [false]) hdr hgr]

/-- `toTree.go`, unfolded once, with its arguments named so that a rewrite can target one
occurrence. -/
lemma toTree_go_unfold (bfpsp : BoundedFootprintPsp) (programs : bfpsp.atoms → BernoulliM α)
    (p : BoolSeq) :
    toTree.go bfpsp programs p
      = if leafy : ∃ X : bfpsp.atoms, bfpsp.prefixes X <+: p then
          ProbTree.leaf (programs leafy.choose)
        else ProbTree.node (toTree.go bfpsp programs (p ++ [true]))
          (toTree.go bfpsp programs (p ++ [false])) := by
  rw [toTree.go]

/-- Continuing a footprint's tree is continuing its programs. -/
lemma bindLeaves_toTree_go {β : Type} (bfpsp : BoundedFootprintPsp)
    (programs : bfpsp.atoms → BernoulliM α) (f : α → BernoulliM β) :
    ∀ p, bindLeaves f (toTree.go bfpsp programs p)
      = toTree.go bfpsp (fun X ↦ programs X >>= f) p := by
  intro p
  induction p using toTree.go.induct bfpsp with
  | case1 p leafy =>
    rw [toTree_go_unfold bfpsp programs p, toTree_go_unfold bfpsp (fun X ↦ programs X >>= f) p]
    simp only [leafy, ↓reduceDIte]
    rfl
  | case2 p leafy ihl ihr =>
    rw [toTree_go_unfold bfpsp programs p, toTree_go_unfold bfpsp (fun X ↦ programs X >>= f) p]
    simp only [leafy, ↓reduceDIte]
    show ProbTree.node _ _ = ProbTree.node _ _
    rw [ihl, ihr]

lemma bindLeaves_toTree {β : Type} (bfpsp : BoundedFootprintPsp)
    (programs : bfpsp.atoms → BernoulliM α) (f : α → BernoulliM β) :
    bindLeaves f (toTree bfpsp programs) = toTree bfpsp (fun X ↦ programs X >>= f) :=
  bindLeaves_toTree_go bfpsp programs f []

/-- `toTree` reads only a footprint's atoms and prefixes, which reweighting keeps. -/
lemma toTree_go_reweight {b : BoundedFootprintPsp} {h : ✓b.psp}
    {ν : Measure[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] Ω} {hν : IsProbabilityMeasure ν}
    (programs : b.atoms → BernoulliM α) :
    ∀ p, toTree.go (BoundedFootprintPsp.reweight b h ν hν) programs p
      = toTree.go b programs p := by
  intro p
  induction p using toTree.go.induct b with
  | case1 p leafy =>
    rw [toTree_go_unfold (BoundedFootprintPsp.reweight b h ν hν) programs p,
      toTree_go_unfold b programs p]
    show (if leafy : ∃ X : b.atoms, b.prefixes X <+: p then ProbTree.leaf (programs leafy.choose)
      else ProbTree.node
        (toTree.go (BoundedFootprintPsp.reweight b h ν hν) programs (p ++ [true]))
        (toTree.go (BoundedFootprintPsp.reweight b h ν hν) programs (p ++ [false]))) = _
    simp only [leafy, ↓reduceDIte]
  | case2 p leafy ihl ihr =>
    rw [toTree_go_unfold (BoundedFootprintPsp.reweight b h ν hν) programs p,
      toTree_go_unfold b programs p]
    show (if leafy : ∃ X : b.atoms, b.prefixes X <+: p then ProbTree.leaf (programs leafy.choose)
      else ProbTree.node
        (toTree.go (BoundedFootprintPsp.reweight b h ν hν) programs (p ++ [true]))
        (toTree.go (BoundedFootprintPsp.reweight b h ν hν) programs (p ++ [false]))) = _
    simp only [leafy, ↓reduceDIte]
    rw [ihl, ihr]

lemma toTree_reweight {b : BoundedFootprintPsp} {h : ✓b.psp}
    {ν : Measure[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] Ω} {hν : IsProbabilityMeasure ν}
    (programs : b.atoms → BernoulliM α) :
    toTree (BoundedFootprintPsp.reweight b h ν hν) programs = toTree b programs :=
  toTree_go_reweight programs []

/-! ### Leafwise order, and the σ-algebra a run ends with

A tree whose leaves are those of another, or finished, runs to a σ-algebra below the
other's: a finished leaf reads nothing more. -/

/-- Leaf by leaf, the first tree's leaves are the second's or finished. -/
def LeafLE : ProbTree α → ProbTree α → Prop
  | .leaf n, .leaf n' => n = n' ∨ ∃ a, n = PFunctor.FreeM.pure a
  | .node l r, .node l' r' => LeafLE l l' ∧ LeafLE r r'
  | .leaf _, .node _ _ => False
  | .node _ _, .leaf _ => False

lemma prefixEqEvent_cons_eq (b : Bool) (q : BoolSeq) :
    prefixEqEvent (b :: q) = descend b ⁻¹' prefixEqEvent q ∩ prefixEqEvent [b] := by
  ext ρ
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_prefixEqEvent_cons, prefixEqEvent_nil,
    Set.mem_univ, and_true]
  constructor
  · rintro ⟨h0, h1⟩
    rw [descend_of_eq h0]
    exact ⟨h1, h0⟩
  · rintro ⟨h1, h0⟩
    rw [descend_of_eq h0] at h1
    exact ⟨h0, h1⟩

lemma ms_node_mono {l r l' r' : ProbTree α} (hl : l.ms ≤ l'.ms) (hr : r.ms ≤ r'.ms) :
    (ProbTree.node l r).ms ≤ (ProbTree.node l' r').ms := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨q, hq, rfl⟩
  rcases mem_prefixes_node_iff.mp hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
  · rw [prefixEqEvent_cons_eq]
    exact (measurable_descend (l := l') (r := r') true
      (hl _ (measurableSet_prefixEqEvent hq'))).inter (measurableSet_prefixEqEvent_singleton true)
  · rw [prefixEqEvent_cons_eq]
    exact (measurable_descend (l := l') (r := r') false
      (hr _ (measurableSet_prefixEqEvent hq'))).inter (measurableSet_prefixEqEvent_singleton false)

lemma fixpoint_ms_le_of_leafLE : ∀ {t t' : ProbTree α}, LeafLE t t' →
    ∀ (ν : Measure[t.ms] Ω) (ν' : Measure[t'.ms] Ω),
      (fixpoint ⟨t, ν⟩).1.ms ≤ (fixpoint ⟨t', ν'⟩).1.ms := by
  intro t
  induction t with
  | leaf n =>
    intro t' h ν ν'
    cases t' with
    | leaf n' =>
      simp only [LeafLE] at h
      rw [congrArg Sigma.fst (fixpoint_leaf n ν), congrArg Sigma.fst (fixpoint_leaf n' ν')]
      rcases h with rfl | ⟨a, rfl⟩
      · exact le_rfl
      · rw [congrArg Sigma.fst (fixpoint_rootTree_pure a), ms_leaf]
        exact bot_le
    | node l' r' => exact h.elim
  | node l r ihl ihr =>
    intro t' h ν ν'
    cases t' with
    | leaf n' => exact h.elim
    | node l' r' =>
      simp only [LeafLE] at h
      rw [congrArg Sigma.fst (fixpoint_node ν), congrArg Sigma.fst (fixpoint_node ν')]
      exact ms_node_mono (ihl h.1 _ _) (ihr h.2 _ _)

lemma leafLE_toTree_go (bfpsp : BoundedFootprintPsp) (P₁ P₂ : bfpsp.atoms → BernoulliM α)
    (hP : ∀ X, P₁ X = P₂ X ∨ ∃ a, P₁ X = PFunctor.FreeM.pure a) :
    ∀ p, LeafLE (toTree.go bfpsp P₁ p) (toTree.go bfpsp P₂ p) := by
  intro p
  induction p using toTree.go.induct bfpsp with
  | case1 p leafy =>
    rw [toTree_go_unfold bfpsp P₁ p, toTree_go_unfold bfpsp P₂ p]
    simp only [leafy, ↓reduceDIte, LeafLE]
    exact hP _
  | case2 p leafy ihl ihr =>
    rw [toTree_go_unfold bfpsp P₁ p, toTree_go_unfold bfpsp P₂ p]
    simp only [leafy, ↓reduceDIte, LeafLE]
    exact ⟨ihl, ihr⟩

/-- A tape is in the event of `p ++ q` when it starts with `p` and, past `p`, with `q`. -/
lemma mem_prefixEqEvent_append_iff : ∀ (p q : BoolSeq) (ρ : Ω),
    ρ ∈ prefixEqEvent (p ++ q) ↔ ρ ∈ prefixEqEvent p ∧ shiftBy p.length ρ ∈ prefixEqEvent q := by
  intro p
  induction p with
  | nil =>
    intro q ρ
    simp [prefixEqEvent_nil]
  | cons b p ih =>
    intro q ρ
    rw [List.cons_append, mem_prefixEqEvent_cons, mem_prefixEqEvent_cons, List.length_cons,
      ← shiftBy_shift]
    show ρ 0 = b ∧ tailFlip ρ ∈ prefixEqEvent (p ++ q)
      ↔ (ρ 0 = b ∧ tailFlip ρ ∈ prefixEqEvent p) ∧ shiftBy p.length (tailFlip ρ) ∈ prefixEqEvent q
    rw [ih, and_assoc]

/-! ### Sequencing: the run of `m >>= f`

Running `m >>= f` from `b` is running `m` from `b`, then `f` of the value reported, at every
atom of the footprint that first run produced (`secondStage`).  Pruning is the only thing in
the way: the run of `m >>= f` prunes at the atoms `b` gives no mass, while the second stage
runs `f` everywhere the first stage landed.  So the two agree off null leaves, and the
σ-algebra of the one-stage run is below that of the two-stage run. -/

section Bind

variable [Inhabited α] {β : Type} [Inhabited β]

/-- The footprint a run produces is a probability space. -/
lemma valid_run_psp (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) :
    ✓(run m b).1.psp := by
  rw [run_psp_eq b h m]
  exact Option.some_ne_none _

/-- A run, spelled out. -/
lemma run_eq (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) :
    run m b = ⟨ofTree (fixpoint ⟨toTree b (prunePrograms b h (fun _ ↦ m)),
        (ValidPSp.toPSpace ⟨b.psp, h⟩).μ.cast (toTree b (prunePrograms b h (fun _ ↦ m))).ms⟩),
      fun X ↦ ((fixpoint ⟨toTree b (prunePrograms b h (fun _ ↦ m)),
        (ValidPSp.toPSpace ⟨b.psp, h⟩).μ.cast
          (toTree b (prunePrograms b h (fun _ ↦ m))).ms⟩).1.followTape
            ((ofTree (fixpoint ⟨toTree b (prunePrograms b h (fun _ ↦ m)),
              (ValidPSp.toPSpace ⟨b.psp, h⟩).μ.cast
                (toTree b (prunePrograms b h (fun _ ↦ m))).ms⟩)).prefixes X)).get
        (followTape_isSome fixpoint_done (BoundedFootprintPsp.ofTree_prefixes_mem X))⟩ := by
  rw [run, interp_bernoulliM, bigStep, dite_eq_left h]

/-- The prefix of the atom a run lands a tape in: the atom's prefix before the run, then the
bits the run read there. -/
lemma prefixes_run_atomOf (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) (ρ : Ω) :
    (run m b).1.prefixes ((run m b).1.atomOf ρ)
      = b.prefixes (b.atomOf ρ)
        ++ runPath (prunePrograms b h (fun _ ↦ m) (b.atomOf ρ))
          (shiftBy (b.prefixes (b.atomOf ρ)).length ρ) := by
  rw [run_eq b h m]
  exact (prefixes_ofTree_atomOf _ rfl ρ).trans (fullPath_toTree _ _ ρ)

/-- A run refines the atoms. -/
lemma atom_run_subset (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) (ρ : Ω) :
    ((run m b).1.atomOf ρ).1 ⊆ (b.atomOf ρ).1 := by
  rw [atom_eq_prefixEqEvent, atom_eq_prefixEqEvent, prefixes_run_atomOf b h m ρ]
  exact prefixEqEvent_mono (List.prefix_append _ _)

/-- A run keeps the measure of what the footprint already measured. -/
lemma run_measure_eq (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) {E : Set Ω}
    (hE : MeasurableSet[(ValidPSp.toPSpace ⟨b.psp, h⟩).ms] E) :
    (ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).μ E
      = (ValidPSp.toPSpace ⟨b.psp, h⟩).μ E := by
  obtain ⟨S, hS, -, -, hpres, -⟩ := run_const b m h
  rw [ValidPSp.toPSpace_eq _ hS]
  exact hpres hE

/-- A tape in a live atom after a run was in a live atom before it. -/
lemma not_dead_of_run {b : BoundedFootprintPsp} {h : ✓b.psp} {m : BernoulliM α} {ρ : Ω}
    (hρ : ρ ∉ deadAtoms (run m b).1 (valid_run_psp b h m)) : ρ ∉ deadAtoms b h := by
  intro hd
  apply hρ
  show (ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).μ ((run m b).1.atomOf ρ).1 = 0
  refine measure_mono_null (atom_run_subset b h m ρ) ?_
  rw [run_measure_eq b h m (b.measurable _ (b.atomOf ρ).2 h)]
  exact hd

/-- The second stage of the run of `m >>= f`: `f` of the value the first stage reported, at
every atom of the footprint the first stage produced. -/
noncomputable def secondStage (b : BoundedFootprintPsp) (m : BernoulliM α)
    (f : α → BernoulliM β) : ProbTree β :=
  toTree (run m b).1 (fun A ↦ f ((run m b).2 A))

omit [Inhabited β] in
lemma secondStage_def (b : BoundedFootprintPsp) (m : BernoulliM α) (f : α → BernoulliM β) :
    secondStage b m f = toTree (run m b).1 (fun A ↦ f ((run m b).2 A)) := by
  rfl

omit [Inhabited β] in
/-- The second stage is the first stage's finished tree, continued with `f`. -/
lemma secondStage_eq_bindLeaves (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α)
    (f : α → BernoulliM β) :
    secondStage b m f = bindLeaves f (fixpoint ⟨toTree b (prunePrograms b h (fun _ ↦ m)),
      (ValidPSp.toPSpace ⟨b.psp, h⟩).μ.cast (toTree b (prunePrograms b h (fun _ ↦ m))).ms⟩).1 := by
  have hrep := reports_fixpoint_leafValue (toTree b (prunePrograms b h (fun _ ↦ m)))
    ((ValidPSp.toPSpace ⟨b.psp, h⟩).μ.cast (toTree b (prunePrograms b h (fun _ ↦ m))).ms)
  rw [← result_run_eq_leafValue b m h, run_eq b h m] at hrep
  unfold secondStage
  rw [run_eq b h m, toTree_ofTree]
  exact mapLeavesAt_eq_bindLeaves f _ _ [] fixpoint_done
    fun q hq ↦ hrep q hq (tapeOf q) (mem_prefixEqEvent_tapeOf q)

/-- **The run of `m >>= f` is the two-stage run.**  The space the run of `m >>= f` lands in
is below the one the second stage lands in, with the same measure on the sets it measures:
the two differ only at the atoms `b` gives no mass, where the first stops and the second
continues. -/
lemma run_bind (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) (f : α → BernoulliM β)
    {S : PSpace Ω} (hS : (run (m >>= f) b).1.psp = .some S) :
    S.ms ≤ (fixpoint ⟨secondStage b m f,
        (ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).μ.cast
          (secondStage b m f).ms⟩).1.ms ∧
      ∀ G, MeasurableSet[S.ms] G →
        S.μ G = (fixpoint ⟨secondStage b m f,
          (ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).μ.cast
            (secondStage b m f).ms⟩).2 G := by
  set P := ValidPSp.toPSpace ⟨b.psp, h⟩ with hP
  set T := toTree b (prunePrograms b h (fun _ ↦ m >>= f)) with hT
  set T₂ := toTree b (fun X ↦ prunePrograms b h (fun _ ↦ m) X >>= f) with hT₂
  set TC := toTree b (prunePrograms b h (fun _ ↦ m)) with hTC
  have hmsT : T.ms = P.ms := by rw [hT, toTree_ms_eq, b.sigmaAgrees h]
  have hmsT₂ : T₂.ms = P.ms := by rw [hT₂, toTree_ms_eq, b.sigmaAgrees h]
  have hmsTC : TC.ms = P.ms := by rw [hTC, toTree_ms_eq, b.sigmaAgrees h]
  set WC : TreeWithMeasure α := fixpoint ⟨TC, P.μ.cast TC.ms⟩ with hWC
  have hP₁ : ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩
      = ⟨⟨WC.1.ms, WC.2⟩, inferInstance⟩ :=
    ValidPSp.toPSpace_eq _ (run_psp_eq b h m)
  have hSS : secondStage b m f = bindLeaves f WC.1 := secondStage_eq_bindLeaves b h m f
  have hval := Option.some_injective _ ((run_psp_eq b h (m >>= f)).symm.trans hS)
  have hSms : S.ms = (fixpoint ⟨T, P.μ.cast T.ms⟩).1.ms := by
    rw [← hval]; exact PSpace.ms_mk _ _
  have hSμ : ∀ G, S.μ G = (fixpoint ⟨T, P.μ.cast T.ms⟩).2 G := fun G ↦ by
    rw [← hval]; exact PSpace.μ_mk_apply _ _ _
  -- `T` is below `T₂` leaf by leaf, and agrees with it off the dead atoms
  have hle : LeafLE T T₂ := by
    rw [hT, hT₂, toTree, toTree]
    refine leafLE_toTree_go b _ _ (fun X ↦ ?_) []
    simp only [prunePrograms]
    by_cases h0 : P.μ X.1 = 0
    · exact Or.inr ⟨_, by rw [ite_eq_left h0]⟩
    · exact Or.inl (by rw [ite_eq_right h0, ite_eq_right h0])
  have hag : AgreeOffNull T T₂ (P.μ.cast T.ms) := by
    rw [hT₂, toTree]
    refine agreeOffNull_toTree_go b h _ _ P.μ (fun X hX ↦ ?_) []
      (fun _ h' ↦ List.prefix_nil.mp h') ⟨T, P.μ.cast T.ms⟩ (by rw [hT, toTree]) (fun q hq ↦ ?_)
    · simp only [prunePrograms]
      rw [ite_eq_right hX, ite_eq_right hX]
    · rw [List.nil_append]
      exact Measure.le_preserves_measure (h := le_of_eq hmsT) (μ := P.μ)
        (hu := measurableSet_prefixEqEvent hq)
  have hT₂' : T₂ = bindLeaves f TC := by rw [hT₂, hTC, bindLeaves_toTree]
  have hmsB : (bindLeaves f TC).ms = P.ms := by rw [ms_bindLeaves, hmsTC]
  -- running `T₂` is running the first stage and continuing
  have hbind : fixpoint ⟨bindLeaves f TC, P.μ.cast (bindLeaves f TC).ms⟩
      = fixpoint ⟨bindLeaves f WC.1, WC.2.cast (bindLeaves f WC.1).ms⟩ := by
    refine fixpoint_bindLeaves f TC (P.μ.cast TC.ms) (P.μ.cast (bindLeaves f TC).ms)
      (fun E hE ↦ ?_) (WC.2.cast (bindLeaves f WC.1).ms) (fun E hE ↦ ?_)
    · rw [Measure.le_preserves_measure (h := le_of_eq hmsB) (μ := P.μ) (hu := by rw [hmsB, ← hmsTC]; exact hE),
        Measure.le_preserves_measure (h := le_of_eq hmsTC) (μ := P.μ) (hu := hE)]
    · exact cast_apply_of_ms_eq (ms_bindLeaves f WC.1) WC.2 (by rw [ms_bindLeaves]; exact hE)
  have h₂ : fixpoint ⟨T₂, P.μ.cast T₂.ms⟩ = fixpoint ⟨bindLeaves f TC, P.μ.cast (bindLeaves f TC).ms⟩ := by
    refine fixpoint_congr hT₂' _ _ (fun E hE ↦ ?_)
    rw [Measure.le_preserves_measure (h := le_of_eq hmsT₂) (μ := P.μ) (hu := hE),
      Measure.le_preserves_measure (h := le_of_eq hmsB) (μ := P.μ) (hu := by rw [← hT₂']; exact hE)]
  have h₃ : fixpoint ⟨bindLeaves f WC.1, WC.2.cast (bindLeaves f WC.1).ms⟩
      = fixpoint ⟨secondStage b m f,
          (ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).μ.cast (secondStage b m f).ms⟩ := by
    rw [hSS, hP₁]
    refine fixpoint_congr rfl _ _ (fun E hE ↦ ?_)
    rw [cast_apply_of_ms_eq (ms_bindLeaves f WC.1) WC.2 hE]
    symm
    refine (Measure.le_preserves_measure (h := le_of_eq ?_) (hu := hE)).trans
      (PSpace.μ_mk_apply _ _ _)
    rw [PSpace.ms_mk]
    exact ms_bindLeaves f WC.1
  have hms_le : (fixpoint ⟨T, P.μ.cast T.ms⟩).1.ms ≤ (fixpoint ⟨T₂, P.μ.cast T₂.ms⟩).1.ms :=
    fixpoint_ms_le_of_leafLE hle _ _
  refine ⟨?_, ?_⟩
  · calc S.ms = (fixpoint ⟨T, P.μ.cast T.ms⟩).1.ms := hSms
      _ ≤ (fixpoint ⟨T₂, P.μ.cast T₂.ms⟩).1.ms := hms_le
      _ = _ := by rw [h₂, hbind, h₃]
  · intro G hG
    have hG₁ : MeasurableSet[(fixpoint ⟨T, P.μ.cast T.ms⟩).1.ms] G := by rw [← hSms]; exact hG
    have hagree : ∀ E, MeasurableSet[T.ms] E → (P.μ.cast T.ms) E = (P.μ.cast T₂.ms) E := by
      intro E hE
      rw [Measure.le_preserves_measure (h := le_of_eq hmsT) (μ := P.μ) (hu := hE),
        Measure.le_preserves_measure (h := le_of_eq hmsT₂) (μ := P.μ)
          (hu := by rw [hmsT₂, ← hmsT]; exact hE)]
    calc S.μ G = (fixpoint ⟨T, P.μ.cast T.ms⟩).2 G := hSμ G
      _ = (fixpoint ⟨T₂, P.μ.cast T₂.ms⟩).2 G :=
          fixpoint_agreeOffNull (P.μ.cast T.ms) (P.μ.cast T₂.ms) hag hagree G hG₁ (hms_le _ hG₁)
      _ = _ := by rw [h₂, hbind, h₃]

/-- What the run of `m >>= f` reports, off the dead atoms: the second stage's leaf value. -/
lemma result_run_bind (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α)
    (f : α → BernoulliM β) {ρ : Ω} (hρ : ρ ∉ deadAtoms b h) :
    result (run (m >>= f) b) ρ = leafValue (secondStage b m f) ρ := by
  have h0 : ¬ (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (b.atomOf ρ).1 = 0 := hρ
  have hX : (run m b).2 ((run m b).1.atomOf ρ)
      = runValue m (shiftBy (b.prefixes (b.atomOf ρ)).length ρ) := by
    show result (run m b) ρ = _
    rw [result_run_eq_leafValue b m h, leafValue_toTree]
    simp only [prunePrograms]
    rw [ite_eq_right h0]
  rw [result_run_eq_leafValue b (m >>= f) h, leafValue_toTree, secondStage, leafValue_toTree,
    prefixes_run_atomOf b h m ρ, hX]
  simp only [prunePrograms]
  rw [ite_eq_right h0, ite_eq_right h0, runValue_bind, List.length_append, shiftBy_shiftBy]

omit [Inhabited α] [Inhabited β] in
/-- The randomness `m` adds is part of the randomness `m >>= f` adds: the first program's
path is a prefix of the sequenced program's. -/
lemma freshMs_le_freshMs_bind (b : BoundedFootprintPsp) (m : BernoulliM α) (f : α → BernoulliM β) :
    freshMs b m ≤ freshMs b (m >>= f) := by
  unfold freshMs
  split_ifs with h
  · have hpp : prunedPath b h m
        = (Option.map fun π ↦ runPath m (tapeOf π)) ∘ prunedPath b h (m >>= f) := by
      funext ρ
      simp only [prunedPath, Function.comp]
      split_ifs with h0
      · rfl
      · simp only [Option.map_some, footprintPath, runPath_bind, runPath_tapeOf_append]
    rw [hpp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  · exact le_rfl

/-! #### Continuing with a `pure`

Running `m >>= pure ∘ g` is running `m` and relabelling the leaves by `g`: the run lands in
the same space and reports `g` of what `m` reports. -/

omit [Inhabited α] [Inhabited β] in
lemma done_bindLeaves_pure (g : α → β) :
    ∀ t : ProbTree α, t.done = true → (bindLeaves (fun a ↦ pure (g a)) t).done = true
  | .leaf (.pure _), _ => rfl
  | .leaf (.liftBind _ _), h => by simp [done] at h
  | .node l r, h => by
    simp only [done, Bool.and_eq_true] at h
    show (done _ && done _) = true
    rw [done_bindLeaves_pure g l h.1, done_bindLeaves_pure g r h.2, Bool.and_self]

omit [Inhabited α] [Inhabited β] in
lemma leafValue_bindLeaves_pure (g : α → β) :
    ∀ (t : ProbTree α) (ρ : Ω),
      leafValue (bindLeaves (fun a ↦ pure (g a)) t) ρ = g (leafValue t ρ)
  | .leaf n, ρ => by
    show runValue (n >>= fun a ↦ pure (g a)) ρ = _
    rw [runValue_bind]; rfl
  | .node l r, ρ => by
    simp only [bindLeaves, leafValue, leafValue_bindLeaves_pure g l, leafValue_bindLeaves_pure g r]
    split_ifs <;> rfl

omit [Inhabited α] [Inhabited β] in
/-- Pruning commutes with continuing by a `pure`: a pruned leaf reports `g` of the value `m`
would have reported. -/
lemma prunePrograms_bind_pure (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α)
    (g : α → β) :
    prunePrograms b h (fun _ ↦ m >>= fun a ↦ pure (g a))
      = fun X ↦ prunePrograms b h (fun _ ↦ m) X >>= fun a ↦ pure (g a) := by
  funext X
  simp only [prunePrograms]
  split_ifs
  · show PFunctor.FreeM.pure _ = PFunctor.FreeM.pure _
    rw [runValue_bind]; rfl
  · rfl

/-- What the run of `m >>= pure ∘ g` reports: `g` of what the run of `m` reports. -/
lemma result_run_bind_pure (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α)
    (g : α → β) :
    result (run (m >>= fun a ↦ pure (g a)) b) = g ∘ result (run m b) := by
  funext ρ
  rw [result_run_eq_leafValue b _ h, result_run_eq_leafValue b _ h, prunePrograms_bind_pure,
    ← bindLeaves_toTree, Function.comp_apply, leafValue_bindLeaves_pure]

omit [Inhabited α] [Inhabited β] in
/-- A measure cast to an equal σ-algebra is the same probability space. -/
lemma pSpace_cast_eq {M N : MeasurableSpace Ω} (h : M = N) (μ : Measure[N] Ω)
    (i₁ : IsProbabilityMeasure (μ.cast M)) (i₂ : IsProbabilityMeasure μ) :
    (⟨⟨M, μ.cast M⟩, i₁⟩ : PSpace Ω) = ⟨⟨N, μ⟩, i₂⟩ := by
  subst h
  have hμ : μ.cast M = μ :=
    Measure.ext fun E hE ↦ Measure.le_preserves_measure (h := le_rfl) (μ := μ) (hu := hE)
  revert i₁
  rw [hμ]
  intro _
  rfl

/-- The run of `m >>= pure ∘ g` lands in the same space as the run of `m`: the continuation
reads no bits. -/
lemma run_bind_pure_psp (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α)
    (g : α → β) :
    (run (m >>= fun a ↦ pure (g a)) b).1.psp = (run m b).1.psp := by
  set f : α → BernoulliM β := fun a ↦ pure (g a)
  set P := ValidPSp.toPSpace ⟨b.psp, h⟩
  set TC := toTree b (prunePrograms b h (fun _ ↦ m)) with hTC
  set WC : TreeWithMeasure α := fixpoint ⟨TC, P.μ.cast TC.ms⟩ with hWC
  have hT : toTree b (prunePrograms b h (fun _ ↦ m >>= f)) = bindLeaves f TC := by
    rw [prunePrograms_bind_pure, ← bindLeaves_toTree]
  have hmsTC : TC.ms = P.ms := by rw [hTC, toTree_ms_eq, b.sigmaAgrees h]
  have hmsB : (bindLeaves f TC).ms = P.ms := by rw [ms_bindLeaves, hmsTC]
  have hmsT : (toTree b (prunePrograms b h (fun _ ↦ m >>= f))).ms = P.ms := by rw [hT, hmsB]
  -- running the continued tree is running `TC`, then relabelling the finished leaves
  have hfix : fixpoint ⟨toTree b (prunePrograms b h (fun _ ↦ m >>= f)),
      P.μ.cast (toTree b (prunePrograms b h (fun _ ↦ m >>= f))).ms⟩
      = ⟨bindLeaves f WC.1, WC.2.cast (bindLeaves f WC.1).ms⟩ := by
    rw [fixpoint_congr hT _ (P.μ.cast (bindLeaves f TC).ms) (fun E hE ↦ by
        rw [Measure.le_preserves_measure (h := le_of_eq hmsT) (μ := P.μ) (hu := hE),
          Measure.le_preserves_measure (h := le_of_eq hmsB) (μ := P.μ)
            (hu := by rw [hmsB, ← hmsT]; exact hE)]),
      fixpoint_bindLeaves f TC (P.μ.cast TC.ms) _ (fun E hE ↦ ?_)
        (WC.2.cast (bindLeaves f WC.1).ms) (fun E hE ↦ ?_),
      fixpoint_of_done (done_bindLeaves_pure g _ fixpoint_done)]
    · rw [Measure.le_preserves_measure (h := le_of_eq hmsB) (μ := P.μ)
          (hu := by rw [hmsB, ← hmsTC]; exact hE),
        Measure.le_preserves_measure (h := le_of_eq hmsTC) (μ := P.μ) (hu := hE)]
    · exact cast_apply_of_ms_eq (ms_bindLeaves f WC.1) WC.2 (by rw [ms_bindLeaves]; exact hE)
  rw [run_psp_eq b h, run_psp_eq b h]
  congr 1
  generalize_proofs i1 i2
  revert i1
  rw [hfix]
  intro i1
  change IsProbabilityMeasure WC.2 at i2
  change (⟨⟨(bindLeaves f WC.1).ms, WC.2.cast _⟩, i1⟩ : PSpace Ω) = ⟨⟨WC.1.ms, WC.2⟩, i2⟩
  have hms : (bindLeaves f WC.1).ms = WC.1.ms := ms_bindLeaves f WC.1
  clear_value WC
  obtain ⟨W, μW⟩ := WC
  dsimp only at hms i1 i2 ⊢
  exact pSpace_cast_eq hms μW _ _

/-- The atoms a run leaves dead are read off the pruned path of the run: the dead atoms
before it, and the paths the program reads with no probability. -/
lemma deadAtoms_run_measurableSet (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α) :
    MeasurableSet[freshMs b m] (deadAtoms (run m b).1 (valid_run_psp b h m)) := by
  set P := ValidPSp.toPSpace ⟨b.psp, h⟩ with hP
  set TC := toTree b (prunePrograms b h (fun _ ↦ m)) with hTC
  have hmsTC : TC.ms = P.ms := by rw [hTC, toTree_ms_eq, b.sigmaAgrees h]
  set WC : TreeWithMeasure α := fixpoint ⟨TC, P.μ.cast TC.ms⟩ with hWC
  have hP₁ : ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩
      = ⟨⟨WC.1.ms, WC.2⟩, inferInstance⟩ :=
    ValidPSp.toPSpace_eq _ (run_psp_eq b h m)
  rw [freshMs_of_valid b h m]
  refine ⟨{o | o = none ∨ ∃ π, o = some π ∧ lawPath m {π} = 0},
    MeasurableSpace.measurableSet_top, ?_⟩
  ext ρ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  by_cases hd : ρ ∈ deadAtoms b h
  · have h1 : ρ ∈ deadAtoms (run m b).1 (valid_run_psp b h m) := by
      show (ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).μ ((run m b).1.atomOf ρ).1 = 0
      refine measure_mono_null (atom_run_subset b h m ρ) ?_
      rw [run_measure_eq b h m (b.measurable _ (b.atomOf ρ).2 h)]
      exact hd
    simp only [prunedPath, hd, ↓reduceIte, true_or, h1]
  · have h0 : ¬ P.μ (b.atomOf ρ).1 = 0 := hd
    simp only [prunedPath, hd, ↓reduceIte, reduceCtorEq, Option.some.injEq, false_or,
      exists_eq_left']
    -- the atom after the run is the atom before it, cut down to the path read
    have hatom : ((run m b).1.atomOf ρ).1
        = leafPath TC ⁻¹' {runPath m (shiftBy (b.prefixes (b.atomOf ρ)).length ρ)} ∩ (b.atomOf ρ).1 := by
      rw [atom_eq_prefixEqEvent, prefixes_run_atomOf b h m ρ]
      simp only [prunePrograms]
      rw [ite_eq_right h0]
      ext ρ'
      rw [mem_prefixEqEvent_append_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        ← atom_eq_prefixEqEvent, and_comm]
      refine and_congr_left fun hρ' ↦ ?_
      have hρ'' : b.atomOf ρ' = b.atomOf ρ := b.atomOf_eq hρ'
      rw [hTC, leafPath_toTree, hρ'']
      simp only [prunePrograms]
      rw [ite_eq_right h0]
      constructor
      · exact fun hm ↦ runPath_eq_of_mem_prefixEqEvent m hm
      · intro hm; rw [← hm]; exact mem_prefixEqEvent_runPath m _
    show lawPath m {footprintPath b m ρ} = 0
      ↔ (ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).μ ((run m b).1.atomOf ρ).1 = 0
    rw [hP₁, hatom, PSpace.μ_mk_apply]
    rw [hWC, fixpoint_pruned_inter_path _ (isPruned_toTree b h m) _
        (by rw [hmsTC]; exact b.measurable _ (b.atomOf ρ).2 h),
      Measure.le_preserves_measure (h := le_of_eq hmsTC) (μ := P.μ)
        (hu := by rw [hmsTC]; exact b.measurable _ (b.atomOf ρ).2 h),
      mul_eq_zero, or_iff_left h0]
    rfl

omit [Inhabited β] in
/-- The pruned path of a fibre of the second stage, in terms of the pruned path of the
sequenced run: dead where the fibre's measure gives no mass, and otherwise the sequenced
program's path with the first program's bits dropped. -/
lemma prunedPath_fibre (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α)
    (f : α → BernoulliM β)
    (ν : Measure[(ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).ms] Ω)
    (hν : IsProbabilityMeasure ν) (v : α)
    (hXv : ∀ ρ, ν ((run m b).1.atomOf ρ).1 ≠ 0 → result (run m b) ρ = v)
    (hac : ∀ ρ, (ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).μ ((run m b).1.atomOf ρ).1 = 0
      → ν ((run m b).1.atomOf ρ).1 = 0) :
    prunedPath (BoundedFootprintPsp.reweight (run m b).1 (valid_run_psp b h m) ν hν)
        reweight_valid (f v)
      = fun ρ ↦ if ν ((run m b).1.atomOf ρ).1 = 0 then none
          else Option.map (fun π ↦ π.drop (runPath m (tapeOf π)).length)
            (prunedPath b h (m >>= f) ρ) := by
  funext ρ
  unfold prunedPath
  by_cases hρ : ν ((run m b).1.atomOf ρ).1 = 0
  · have h1 : ρ ∈ deadAtoms (BoundedFootprintPsp.reweight (run m b).1 (valid_run_psp b h m) ν hν)
        reweight_valid := mem_deadAtoms_reweight.2 hρ
    rw [ite_eq_left h1, ite_eq_left hρ]
  · have h1 : ρ ∉ deadAtoms (BoundedFootprintPsp.reweight (run m b).1 (valid_run_psp b h m) ν hν)
        reweight_valid := mt mem_deadAtoms_reweight.1 hρ
    have hdead : ρ ∉ deadAtoms b h :=
      not_dead_of_run (h := h) (m := m) fun hd ↦ hρ (hac ρ hd)
    have h0 : ¬ (ValidPSp.toPSpace ⟨b.psp, h⟩).μ (b.atomOf ρ).1 = 0 := hdead
    have hX : runValue m (shiftBy (b.prefixes (b.atomOf ρ)).length ρ) = v := by
      rw [← hXv ρ hρ, result_run_eq_leafValue b m h, leafValue_toTree]
      simp only [prunePrograms]
      rw [ite_eq_right h0]
    rw [ite_eq_right h1, ite_eq_right hρ, ite_eq_right hdead]
    simp only [Option.map_some, footprintPath, runPath_bind, runPath_tapeOf_append, List.drop_left,
      hX, Option.some.injEq]
    rw [reweight_atomOf]
    show runPath (f v) (shiftBy ((run m b).1.prefixes ((run m b).1.atomOf ρ)).length ρ) = _
    rw [prefixes_run_atomOf b h m ρ]
    simp only [prunePrograms]
    rw [ite_eq_right h0, List.length_append, shiftBy_shiftBy]

/-- What a fibre of the second stage reports agrees with what the sequenced run reports,
wherever the fibre's measure gives mass. -/
lemma result_run_fibre (b : BoundedFootprintPsp) (h : ✓b.psp) (m : BernoulliM α)
    (f : α → BernoulliM β)
    (ν : Measure[(ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).ms] Ω)
    (hν : IsProbabilityMeasure ν) (v : α)
    (hXv : ∀ ρ, ν ((run m b).1.atomOf ρ).1 ≠ 0 → result (run m b) ρ = v)
    (hac : ∀ ρ, (ValidPSp.toPSpace ⟨(run m b).1.psp, valid_run_psp b h m⟩).μ ((run m b).1.atomOf ρ).1 = 0
      → ν ((run m b).1.atomOf ρ).1 = 0)
    {ρ : Ω} (hρ : ν ((run m b).1.atomOf ρ).1 ≠ 0) :
    result (run (f v) (BoundedFootprintPsp.reweight (run m b).1 (valid_run_psp b h m) ν hν)) ρ
      = result (run (m >>= f) b) ρ := by
  have hdead : ρ ∉ deadAtoms b h :=
    not_dead_of_run (h := h) (m := m) fun hd ↦ hρ (hac ρ hd)
  rw [result_run_bind b h m f hdead, result_run_eq_leafValue _ _ reweight_valid, leafValue_toTree,
    secondStage, leafValue_toTree, reweight_atomOf]
  show runValue (prunePrograms _ reweight_valid (fun _ ↦ f v) ((run m b).1.atomOf ρ))
      (shiftBy ((run m b).1.prefixes ((run m b).1.atomOf ρ)).length ρ) = _
  simp only [prunePrograms, reweight_μ_apply]
  split_ifs with h1
  · exact absurd h1 hρ
  · rw [show (run m b).2 ((run m b).1.atomOf ρ) = v from hXv ρ hρ]

end Bind

end

end Program

end ProbTree


end Interp

end Foxglove
