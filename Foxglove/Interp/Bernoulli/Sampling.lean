module

public import Foxglove.Interp.Bernoulli.Basic

@[expose] public section
namespace Foxglove

namespace Interp

/-! # Uniform sampling on coin flips

Rejection sampling of a uniform value of `Fin (n + 1)` from biased coins. -/

/-- Rejection sampling from `m` upwards: uniform on `{m, …, n - 1}` (`split'_spec`). -/
def split' {n : ℕ} (m : Fin n) : BernoulliM (Fin n) := do
  if h₁ : n = m.1 + 1
    then pure m
    else
      let b ← flip
        ⟨
          (mkRat 1 (n - m.1) : ℝ),
          by
            simp only [Set.mem_Icc, Rat.cast_nonneg, zero_le_one, Rat.mkRat_nonneg, true_and]
            norm_cast
            refine Rat.num_le_denom_iff.mp ?_
            unfold mkRat
            split_ifs with h
            · simp
            · simp only [Rat.num_normalize, isUnit_one, Int.natAbs_of_isUnit, Fin.is_le',
              isUnit_iff_eq_one, IsUnit.dvd, Nat.gcd_sub_left_right_of_dvd, Nat.gcd_one_left,
              Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, EuclideanDomain.div_self,
              Rat.den_normalize, Nat.div_one, Nat.cast_sub]
              omega⟩
      if b
        then pure m
        else split' (⟨m.1 + 1, (by omega)⟩ : Fin n)
termination_by n - m.1
decreasing_by have := m.isLt; omega

/-- No value is left above `m`: `split'` reports `m`. -/
lemma split'_of_eq {n : ℕ} {m : Fin n} (h : n = m.1 + 1) : split' m = pure m := by
  rw [split', dite_eq_left h]

/-- Some value is left above `m`: `split'` flips a `1 / (n - m)` coin, reporting `m` on heads
and recursing on tails. -/
lemma split'_of_ne {n : ℕ} {m : Fin n} (h : ¬ n = m.1 + 1)
    (hP : ((mkRat 1 (n - m.1) : ℚ) : ℝ) ∈ unitInterval) :
    split' m = flip ⟨((mkRat 1 (n - m.1) : ℚ) : ℝ), hP⟩ >>= fun b ↦
      if b then pure m else split' ⟨m.1 + 1, by have := m.isLt; omega⟩ := by
  rw [split', dite_eq_right h]

/-- A uniform sample from `Fin (n + 1)`, by rejection sampling from `0`. -/
def split (n : ℕ) : BernoulliM (Fin (n + 1)) :=
  split' (0 : Fin (n + 1))

lemma split_def (n : ℕ) : split n = split' (0 : Fin (n + 1)) := by
  rfl

end Interp

end Foxglove
