module

public import Foxglove.Rules
public import Foxglove.Rules.WP.Post
public import Foxglove.Interp.Bernoulli.Sampling
public import Foxglove.Interp.Bernoulli.Helper

public section
namespace Foxglove

open ProbSpace
open Iris OrderedUnitalResourceAlgebra
open UpperSetBI
open Iris BI UpperSetBI OURAProp
open Interp Interp.Helper
open scoped ENNReal

noncomputable section

/-! # Uniform sampling is uniform

The `wp` rule for `Interp.split`: a value of `Fin (n + 1)` drawn by rejection sampling on coin
flips has the uniform law (`wp_split`). -/

/-- Rejection sampling from `m` upwards is uniform on `{m, …, N}`: `WP_FLIP` for the coin,
`WP_BIND_COND` to sequence it with the two continuations, `C_BIND` to mix their laws, by
induction on the number of values left. -/
theorem wp_split' {N : ℕ} :
    ∀ (k : ℕ) (m : Fin (N + 1)), N + 1 - m.1 ≤ k →
      ⊢ wp (split' m)
          ⦃X, X ~ PMF.unifFinset (Finset.Ici m) Finset.nonempty_Ici⦄ := by
  intro k
  induction k with
  | zero => intro m hk; exact absurd m.isLt (by omega)
  | succ k ih =>
    intro m hk
    have hU : ∀ i : Fin (N + 1),
        PMF.unifFinset (Finset.Ici m) Finset.nonempty_Ici i
          = if m ≤ i then ((N + 1 - m.1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun i ↦ by
      simp only [PMF.unifFinset_apply, Finset.mem_Ici, Fin.card_Ici]
    by_cases h₁ : N + 1 = m.1 + 1
    · -- nothing above `m`: the program returns `m`, and the uniform law is `δ m`
      have hsplit : split' m = (pure m : BernoulliM (Fin (N + 1))) := by
        rw [split', dite_eq_left h₁]
      have hlaw : PMF.unifFinset (Finset.Ici m) Finset.nonempty_Ici = δ m := by
        refine PMF.ext fun i ↦ ?_
        rw [hU, PMF.pure_apply]
        have hi := i.isLt
        by_cases hi' : i = m
        · rw [ite_eq_left (le_of_eq hi'.symm), ite_eq_left hi', show N + 1 - m.1 = 1 by omega]
          simp
        · rw [ite_eq_right fun (h : m ≤ i) ↦ hi' (Fin.ext (le_antisymm (by omega) h)),
            ite_eq_right hi']
      rw [hsplit, hlaw]
      iapply (WP_PURE (Q := fun Y ↦ Y ~ δ m))
      exact DISTR_DIRAC
    · -- flip a coin: report `m` with probability `1 / (N + 1 - m)`, otherwise recurse
      have hm'lt : m.1 + 1 < N + 1 := by have := m.isLt; omega
      have hK1 : 1 ≤ N + 1 - m.1 := by have := m.isLt; omega
      have hK2 : 2 ≤ N + 1 - m.1 := by have := m.isLt; omega
      set pr : unitInterval := ⟨((mkRat 1 (N + 1 - m.1) : ℚ) : ℝ), mkRat_mem_I hK1⟩ with hpr
      set m' : Fin (N + 1) := ⟨m.1 + 1, hm'lt⟩ with hm'
      set Ber : PMF Bool := bernoulliWeights pr with hBer
      set κ : Bool → PMF (Fin (N + 1)) := fun b ↦
        if b then δ m else PMF.unifFinset (Finset.Ici m') Finset.nonempty_Ici
        with hκ
      have hsplit : split' m = Interp.flip pr >>= fun b ↦
          if b then (pure m : BernoulliM (Fin (N + 1))) else split' m' :=
        split'_of_ne h₁ (mkRat_mem_I hK1)
      have hp : (unitInterval.toNNReal pr : ℝ≥0∞) = ((N + 1 - m.1 : ℕ) : ℝ≥0∞)⁻¹ :=
        toNNReal_mkRat (N + 1 - m.1) (by omega) _
      -- the two branches' laws mix to the uniform law
      have hmix : Ber.bind κ
          = PMF.unifFinset (Finset.Ici m) Finset.nonempty_Ici := by
        refine PMF.ext fun i ↦ ?_
        rw [PMF.bind_apply, tsum_bool, hU i]
        simp only [hBer, hκ, hm', bernoulliWeights_apply, Bool.cond_false, Bool.cond_true,
          Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, PMF.unifFinset_apply,
          Finset.mem_Ici, Fin.card_Ici, hp]
        have hi := i.isLt
        rcases lt_trichotomy i.1 m.1 with hlt | heq | hgt
        · have h1 : ¬ i = m := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
          have h2 : ¬ m ≤ i := by rw [Fin.le_def]; omega
          have h3 : ¬ (⟨m.1 + 1, hm'lt⟩ : Fin (N + 1)) ≤ i := by
            rw [Fin.le_def]; show ¬ m.1 + 1 ≤ i.1; omega
          simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte, mul_zero, add_zero]
        · have h1 : i = m := Fin.ext heq
          have h2 : m ≤ i := le_of_eq h1.symm
          have h3 : ¬ (⟨m.1 + 1, hm'lt⟩ : Fin (N + 1)) ≤ i := by
            rw [Fin.le_def]; show ¬ m.1 + 1 ≤ i.1; omega
          simp only [eq_true h1, eq_true h2, eq_false h3, ↓reduceIte, mul_zero, mul_one,
            zero_add]
        · have h1 : ¬ i = m := fun h ↦ by rw [h] at hgt; exact lt_irrefl _ hgt
          have h2 : m ≤ i := by rw [Fin.le_def]; omega
          have h3 : (⟨m.1 + 1, hm'lt⟩ : Fin (N + 1)) ≤ i := by
            rw [Fin.le_def]; show m.1 + 1 ≤ i.1; omega
          simp only [eq_false h1, eq_true h2, eq_true h3, ↓reduceIte, mul_zero, add_zero]
          rw [show N + 1 - (m.1 + 1) = N + 1 - m.1 - 1 by omega]
          exact mix_step (N + 1 - m.1) hK2
      -- each continuation has its law: `pure m` by `WP_PURE`, the recursive call by induction
      have hcont : ∀ v : Bool,
          ⊢ wp (if v then (pure m : BernoulliM (Fin (N + 1))) else split' m')
              ⦃Y, Y ~ κ v⦄ := by
        intro v
        cases v
        · exact ih m' (by show N + 1 - (m.1 + 1) ≤ k; omega)
        · show ⊢ wp (pure m : BernoulliM (Fin (N + 1))) ⦃Y, Y ~ δ m⦄
          iapply (WP_PURE (Q := fun Y ↦ Y ~ δ m))
          exact DISTR_DIRAC
      have hfib : ∀ (X : RV Bool) (v : Bool), (⌈X = v⌉ : FProp) ⊢
          ⌈X = v⌉ ∗ wp (if v then (pure m : BernoulliM (Fin (N + 1))) else split' m')
            ⦃Y, Y ~ κ v⦄ := by
        intro X v
        iintro H
        isplitl [H]
        · iexact H
        · exact hcont v
      rw [hsplit, ← hmix]
      iapply (WP_CONS fun Y ↦ C_BIND (μ := Ber) (κ := κ) (X := Y))
      iapply (WP_BIND_COND (ν := Ber) fun v ↦ aeProper_hasDistribution (κ v))
      iapply (WP_CONS fun X ↦ entails_trans (C_UNIT_R (E := X) (μ := Ber)).1 (C_CONS (hfib X)))
      exact WP_FLIP

/-- **Uniform sampling.**  `split n` reports a value uniformly distributed on `Fin (n + 1)`:
rejection sampling from `0` (`wp_split'`). -/
theorem wp_split (n : ℕ) :
    ⊢ wp (split n) ⦃X, X ~ PMF.unifFintype (Fin (n + 1))⦄ := by
  have hlaw : PMF.unifFintype (Fin (n + 1))
      = PMF.unifFinset (Finset.Ici (0 : Fin (n + 1))) Finset.nonempty_Ici := by
    refine PMF.ext fun i ↦ ?_
    simp [PMF.unifFintype_apply, PMF.unifFinset_apply]
  rw [hlaw]
  exact wp_split' (n + 1) 0 (by simp)

end

end Foxglove
