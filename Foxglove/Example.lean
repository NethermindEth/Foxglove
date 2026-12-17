module

public import Foxglove.Rules
public import Foxglove.Rules.WP.Post
public import Foxglove.Rules.WP.Law
public import Foxglove.Interp.Bernoulli.SamplingRules
public import Foxglove.Interp.Bernoulli.Sampling
public import Foxglove.Interp.Bernoulli.Helper
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

public section
namespace Foxglove

open ProbSpace
open Iris OrderedUnitalResourceAlgebra
open UpperSetBI
open Iris BI UpperSetBI OURAProp

variable {P Q R : FProp}

noncomputable section

/-! # Worked examples

Standard BI facts, true in any affine BI, kept as worked examples of the proof mode at
`FProp`. -/

@[simp, grind .]
theorem and_ident : P ∧ ftrue ⊣⊢ P := by grind

@[simp, grind .]
theorem and_comm : P ∧ Q ⊣⊢ Q ∧ P := by grind

@[simp, grind .]
theorem and_entails_of_entails_l (h : P ⊢ R) : P ∧ Q ⊢ R := by
  have : P ∧ Q ⊢ P := by grind
  grind

@[simp, grind .]
theorem and_entails_of_entails_r (h : Q ⊢ R) : P ∧ Q ⊢ R := by
  have : P ∧ Q ⊢ Q := by grind
  grind

@[simp, grind .]
theorem and_assoc : (P ∧ Q) ∧ R ⊣⊢ P ∧ (Q ∧ R) := by
  grind

@[simp, grind .]
theorem or_ident : P ∨ ffalse ⊣⊢ P := by
  grind

@[simp, grind .]
theorem or_comm : P ∨ Q ⊣⊢ Q ∨ P := by
  grind

theorem or_assoc : (P ∨ Q) ∨ R ⊣⊢ P ∨ (Q ∨ R) := Iris.BI.or_assoc

theorem sep_ident : P ∗ ftrue ⊣⊢ P := by
  refine ⟨?_, ?_⟩
  · iintro ⟨h, _⟩
    iexact h
  · iintro h
    isplitl [h]
    · iexact h
    · exact entails_ftrue

theorem sep_comm : P ∗ Q ⊣⊢ Q ∗ P := by
  refine ⟨?_, ?_⟩
  · iintro ⟨h₁, h₂⟩
    isplitl [h₂]
    · iexact h₂
    · iexact h₁
  · iintro ⟨h₁, h₂⟩
    isplitl [h₂]
    · iexact h₂
    · iexact h₁

theorem sep_assoc : (P ∗ Q) ∗ R ⊣⊢ P ∗ (Q ∗ R) := by
  refine ⟨?_, ?_⟩
  · iintro ⟨⟨h₁, h₂⟩, h₃⟩
    isplitl [h₁]
    · iexact h₁
    · isplitl [h₂]
      · iexact h₂
      · iexact h₃
  · iintro ⟨h₁, h₂, h₃⟩
    isplitl [h₁ h₂]
    · isplitl [h₁]
      · iexact h₁
      · iexact h₂
    · iexact h₃

theorem wand_ftrue : ⊢ P -∗ ftrue := entails_wand entails_ftrue

theorem sep_affine : P ∗ Q ⊢ P := by
  iintro ⟨h₁, _⟩
  iexact h₁

theorem true_subst_star (h : Q ⊣⊢ ftrue) : P ⊢ P ∗ Q := by
  iintro h₁
  isplitl [h₁]
  · iexact h₁
  · exact entails_trans entails_ftrue h.2


/-! ### Sure facts as laws -/

/-- A sure fact is a Dirac law at `True`: `SURE_DIRAC` at `v := True`, with the sure fact
`E = True` weakened to `E` and back. -/
theorem very_sure {E : Ω → Prop} : E ~ δ True ⊣⊢ ⌈E⌉ := by
  constructor
  · iintro H
    iapply (liftPred_mono fun _ h ↦ of_eq_true h)
    iapply SURE_DIRAC.1
    iexact H
  · iintro H
    iapply SURE_DIRAC.2
    iapply (liftPred_mono fun _ h ↦ eq_true h)
    iexact H

section Sampling

open Interp Interp.Helper
open scoped ENNReal

/-! ### Polynomial identity testing -/

section RootTest

variable {p : ℕ} [Fact p.Prime]

/-- **Root test.**  Draw `x` uniformly from `ZMod p` (`split`, on `Fin (p - 1 + 1)`
recast) and report whether `f x = 0`. -/
def rootTest (f : Polynomial (ZMod p)) : BernoulliM Bool := do
  let x ← split (p - 1)
  pure (decide (f.eval (x.val : ZMod p) = 0))

/-- The recast `Fin (p - 1 + 1) → ZMod p`, `x ↦ x.val`, is a bijection. -/
lemma fin_val_cast_bijective :
    Function.Bijective fun x : Fin (p - 1 + 1) ↦ (x.val : ZMod p) := by
  have hp : p - 1 + 1 = p := Nat.sub_one_add_one (NeZero.ne p)
  refine ⟨fun x y hxy ↦ Fin.ext ?_,
    fun b ↦ ⟨⟨b.val, b.val_lt.trans_eq hp.symm⟩, ZMod.natCast_zmod_val b⟩⟩
  have hxy' : (x.val : ZMod p) = (y.val : ZMod p) := hxy
  rw [← ZMod.val_cast_of_lt (x.isLt.trans_eq hp), hxy', ZMod.val_cast_of_lt (y.isLt.trans_eq hp)]

/-- The law of the report: `true` with the probability that a uniform point is a root. -/
def rootLaw (f : Polynomial (ZMod p)) : PMF Bool :=
  PMF.map (fun x ↦ decide (f.eval x = 0)) (PMF.unifFintype (ZMod p))

/-- A nonzero `f` is reported as having a root with probability `|roots f| / p`. -/
lemma rootLaw_true (f : Polynomial (ZMod p)) (hf : f ≠ 0) :
    rootLaw f (true : Bool) = (f.roots.toFinset.card : ℝ≥0∞) / p := by
  have hs : (Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0) = f.roots.toFinset := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, _root_.true_and, Multiset.mem_toFinset,
      Polynomial.mem_roots hf, Polynomial.IsRoot.def]
  rw [rootLaw, uniformOfFintype_map_decide_true, hs, ZMod.card]

/-- **The law of the root test.**  For a nonzero `f`, the report of `rootTest f` has a law `μ`
with `μ true = |roots f| / p`, counting distinct roots.  The point is uniform
(`wp_split`, recast along `fin_val_cast_bijective`), the test is a deterministic
continuation (`wp_bind_pure`), and the law so obtained is `rootLaw f` (`rootLaw_true`). -/
theorem wp_rootTest_card (f : Polynomial (ZMod p)) (hf : f ≠ 0) :
    ⊢ wp (rootTest f)
        ⦃B, ∃ μ : PMF Bool, ⌜μ (true : Bool) = (f.roots.toFinset.card : ℝ≥0∞) / p⌝ ∗ B ~ μ⦄ := by
  -- the law of the report
  have hlaw : ⊢ wp (rootTest f) ⦃B, B ~ rootLaw f⦄ := by
    have hmap : PMF.map (fun x : Fin (p - 1 + 1) ↦ (x.val : ZMod p))
        (PMF.unifFintype (Fin (p - 1 + 1))) = PMF.unifFintype (ZMod p) :=
      uniformOfFintype_map_of_bijective fin_val_cast_bijective
    rw [rootLaw, ← hmap, PMF.map_comp]
    exact wp_bind_pure (C := split (p - 1))
      (fun x ↦ decide (f.eval (x.val : ZMod p) = 0)) (wp_split (p - 1))
  -- it is the witness
  refine entails_trans hlaw (WP_CONS fun B ↦ ?_)
  iintro H
  iexists rootLaw f
  isplitl []
  · ipureintro
    exact rootLaw_true f hf
  · iexact H

/-- **Schwartz–Zippel**, one variable: a nonzero `f` has at most `deg f` distinct roots, so
`rootTest f` reports `true` with probability at most `deg f / p`.  By consequence from
`wp_rootTest_card`. -/
theorem wp_rootTest (f : Polynomial (ZMod p)) (hf : f ≠ 0) :
    ⊢ wp (rootTest f)
        ⦃B, ∃ μ : PMF Bool, ⌜μ (true : Bool) ≤ (f.natDegree : ℝ≥0∞) / p⌝ ∗ B ~ μ⦄ := by
  refine entails_trans (wp_rootTest_card f hf) (WP_CONS fun B ↦ ?_)
  iintro ⟨%μ, %hμ, H⟩
  iexists μ
  isplitl []
  · ipureintro
    rw [hμ]
    exact ENNReal.div_le_div_right
      (by exact_mod_cast (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)) _
  · iexact H

end RootTest

/-! ### Multivariate polynomial identity testing -/

section MvRootTest

open scoped NNRat

variable {p : ℕ} [Fact p.Prime]

/-- A uniform point of `(ZMod p)^n`: `n` independent draws of `split`, recast. -/
def unifVec : (n : ℕ) → BernoulliM (Fin n → ZMod p)
  | 0 => pure Fin.elim0
  | n + 1 => do
    let x ← split (p - 1)
    let xs ← unifVec n
    pure (Fin.cons (x.val : ZMod p) xs)

/-- Prepending a recast coordinate is a bijection onto the longer tuples. -/
lemma cons_val_cast_bijective (n : ℕ) :
    Function.Bijective fun q : Fin (p - 1 + 1) × (Fin n → ZMod p) ↦
      (Fin.cons (q.1.val : ZMod p) q.2 : Fin (n + 1) → ZMod p) := by
  show Function.Bijective ((fun q : ZMod p × (Fin n → ZMod p) ↦
    (Fin.cons q.1 q.2 : Fin (n + 1) → ZMod p)) ∘ Prod.map (fun x : Fin (p - 1 + 1) ↦ (x.val : ZMod p)) id)
  exact (Fin.consEquiv fun _ ↦ ZMod p).bijective.comp
    (fin_val_cast_bijective.prodMap Function.bijective_id)

/-- `unifVec n` is uniform on `(ZMod p)^n`, by induction on `n`: `wp_bind_law` sequences the
draw of a coordinate with the rest, `wp_bind_pure` prepends it. -/
theorem wp_unifVec : ∀ n : ℕ,
    ⊢ wp (unifVec (p := p) n) ⦃X, X ~ PMF.unifFintype (Fin n → ZMod p)⦄
  | 0 => by
    rw [unifVec, uniformOfFintype_eq_dirac (Fin.elim0 : Fin 0 → ZMod p)]
    iapply (WP_PURE (Q := fun X ↦ X ~ δ (Fin.elim0 : Fin 0 → ZMod p)))
    exact DISTR_DIRAC
  | n + 1 => by
    have hmix : (PMF.unifFintype (Fin (p - 1 + 1))).bind (fun x ↦
        PMF.map (fun xs ↦ (Fin.cons (x.val : ZMod p) xs : Fin (n + 1) → ZMod p))
          (PMF.unifFintype (Fin n → ZMod p)))
        = PMF.unifFintype (Fin (n + 1) → ZMod p) :=
      uniformOfFintype_bind_map_of_bijective (cons_val_cast_bijective n)
    rw [unifVec, ← hmix]
    exact wp_bind_law (wp_split (p - 1)) fun x ↦
      wp_bind_pure (fun xs ↦ (Fin.cons (x.val : ZMod p) xs : Fin (n + 1) → ZMod p))
        (wp_unifVec n)

/-- **Multivariate root test.**  Draw a uniform point of `(ZMod p)^n` and report whether `f`
vanishes there. -/
def mvRootTest {n : ℕ} (f : MvPolynomial (Fin n) (ZMod p)) : BernoulliM Bool := do
  let xs ← unifVec n
  pure (decide (MvPolynomial.eval xs f = 0))

/-- The law of the report: `true` with the probability that a uniform point is a zero. -/
def mvRootLaw {n : ℕ} (f : MvPolynomial (Fin n) (ZMod p)) : PMF Bool :=
  PMF.map (fun xs ↦ decide (MvPolynomial.eval xs f = 0))
    (PMF.unifFintype (Fin n → ZMod p))

/-- `f` is reported as vanishing with probability `|zeros f| / p ^ n`. -/
lemma mvRootLaw_true {n : ℕ} (f : MvPolynomial (Fin n) (ZMod p)) :
    mvRootLaw f (true : Bool)
      = ((Finset.univ.filter fun xs ↦ MvPolynomial.eval xs f = 0).card : ℝ≥0∞) / p ^ n := by
  rw [mvRootLaw, uniformOfFintype_map_decide_true, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow]

/-- `MvPolynomial.schwartz_zippel_totalDegree` at `S := univ`, carried from `ℚ≥0` to `ℝ≥0∞`
through `ℕ`. -/
lemma card_zeros_div_le {n : ℕ} (f : MvPolynomial (Fin n) (ZMod p)) (hf : f ≠ 0) :
    ((Finset.univ.filter fun xs ↦ MvPolynomial.eval xs f = 0).card : ℝ≥0∞) / p ^ n
      ≤ (f.totalDegree : ℝ≥0∞) / p := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h := MvPolynomial.schwartz_zippel_totalDegree hf (Finset.univ : Finset (ZMod p))
  simp only [Fintype.piFinset_univ, Finset.card_univ, ZMod.card] at h
  set N : ℕ := (Finset.univ.filter fun xs ↦ MvPolynomial.eval xs f = 0).card with hN
  set d : ℕ := f.totalDegree with hd
  -- cross-multiply in `ℚ≥0`, land in `ℕ`
  have hp' : (0 : ℚ≥0) < p := Nat.cast_pos.mpr hp
  rw [div_le_div_iff₀ (pow_pos hp' n) hp'] at h
  have hNd : N * p ≤ d * p ^ n := by exact_mod_cast h
  -- divide again in `ℝ≥0∞`
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hpt : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  calc (N : ℝ≥0∞) / p ^ n = N * p / (p ^ n * p) := (ENNReal.mul_div_mul_right _ _ hp0 hpt).symm
    _ ≤ d * p ^ n / (p ^ n * p) := ENNReal.div_le_div_right (by exact_mod_cast hNd) _
    _ = d / p := by
      rw [mul_comm (d : ℝ≥0∞),
        ENNReal.mul_div_mul_left _ _ (pow_ne_zero n hp0) (ENNReal.pow_ne_top hpt)]

/-- **The law of the multivariate root test.**  The report of `mvRootTest f` has a law `μ`
with `μ true = |zeros f| / p ^ n`: the point is uniform (`wp_unifVec`), the test is a
deterministic continuation (`wp_bind_pure`), and the law so obtained is `mvRootLaw f`
(`mvRootLaw_true`). -/
theorem wp_mvRootTest_card {n : ℕ} (f : MvPolynomial (Fin n) (ZMod p)) :
    ⊢ wp (mvRootTest f)
        ⦃B, ∃ μ : PMF Bool, ⌜μ (true : Bool)
            = ((Finset.univ.filter fun xs ↦ MvPolynomial.eval xs f = 0).card : ℝ≥0∞) / p ^ n⌝
          ∗ B ~ μ⦄ := by
  have hlaw : ⊢ wp (mvRootTest f) ⦃B, B ~ mvRootLaw f⦄ :=
    wp_bind_pure (fun xs ↦ decide (MvPolynomial.eval xs f = 0)) (wp_unifVec n)
  refine entails_trans hlaw (WP_CONS fun B ↦ ?_)
  iintro H
  iexists mvRootLaw f
  isplitl []
  · ipureintro
    exact mvRootLaw_true f
  · iexact H

/-- **Schwartz–Zippel.**  A nonzero `f` in `n` variables vanishes at a uniform point of
`(ZMod p)^n` with probability at most `deg f / p` (`MvPolynomial.schwartz_zippel_totalDegree`).
By consequence from `wp_mvRootTest_card`. -/
theorem wp_mvRootTest {n : ℕ} {f : MvPolynomial (Fin n) (ZMod p)} (hf : f ≠ 0) :
  ⊢ wp (mvRootTest f) ⦃B, ∃ μ : PMF Bool, ⌜μ true ≤ f.totalDegree / p⌝ ∗ B ~ μ⦄ := by
  refine entails_trans (wp_mvRootTest_card f) (WP_CONS fun B ↦ ?_)
  iintro ⟨%μ, %hμ, H⟩
  iexists μ
  isplitl []
  · ipureintro
    rw [hμ]
    exact card_zeros_div_le f hf
  · iexact H

end MvRootTest

end Sampling

end

end Foxglove
