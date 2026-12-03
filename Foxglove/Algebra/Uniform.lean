module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Uniform laws

The uniform law on a nonempty finset, and on a nonempty finite type, as `PMF`s.  Foxglove's
assertions speak of laws as `PMF`s (`E ~ μ`); Mathlib's uniform distributions are measures. -/

@[expose] public section

open scoped ENNReal

namespace PMF

open Classical

variable {α : Type*}

/-- The uniform law on a nonempty finset `s`. -/
noncomputable def unifFinset (s : Finset α) (hs : s.Nonempty) : PMF α :=
  ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      rw [Finset.sum_ite_of_true (fun _ h ↦ h), Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simpa using hs.ne_empty) (ENNReal.natCast_ne_top _))
    (fun _ ha ↦ ite_eq_right ha)

lemma unifFinset_apply (s : Finset α) (hs : s.Nonempty) (a : α) :
    unifFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

/-- The uniform law on a nonempty finite type. -/
noncomputable def unifFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  unifFinset Finset.univ Finset.univ_nonempty

lemma unifFintype_apply [Fintype α] [Nonempty α] (a : α) :
    unifFintype α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [unifFintype, unifFinset_apply, ite_eq_left (Finset.mem_univ a), Finset.card_univ]

lemma support_unifFintype [Fintype α] [Nonempty α] : (unifFintype α).support = Set.univ :=
  Set.eq_univ_of_forall fun a ↦ by
    rw [mem_support_iff, unifFintype_apply]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

/-- The uniform law gives an event the proportion of the points it contains. -/
lemma toMeasure_unifFintype_apply [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) [Fintype s] :
    (unifFintype α).toMeasure s = (Fintype.card s : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [(unifFintype α).toMeasure_apply_fintype s, ENNReal.div_eq_inv_mul]
  simp only [Set.indicator_apply, unifFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  rw [← Set.toFinset_card]
  congr 1
  ext a
  simp
