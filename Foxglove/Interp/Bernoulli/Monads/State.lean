module

public import Foxglove.Interp.Bernoulli.Basic
public import Foxglove.Rules

public section
namespace Foxglove

namespace Interp

variable {m : Type → Type}
         {α : Type} {a : α}
         {σ : Type} {s : σ}

section

variable [BernoulliInterpretable m]

def lowerState (s : σ) (mσ : StateT σ m α) : BernoulliM (α × σ) :=
  BernoulliInterpretable.interp (mσ.run s)

lemma lowerState_def {mσ : StateT σ m α} :
  lowerState s mσ = BernoulliInterpretable.interp (mσ.run s) := by
  rfl
end

section

variable [Monad m] [LawfulBernoulliInterpretable m]

attribute [local simp] LawfulBernoulliInterpretable.interp_pure
attribute [local grind =] LawfulBernoulliInterpretable.interp_pure

@[simp, grind =]
lemma lowerState_pure : lowerState s (pure a : StateT _ m _) = pure (a, s) := by
  simp [lowerState]

@[simp, grind =]
lemma lowerState_bind {β : Type} {mσ : StateT _ m α} {f : α → StateT _ m β} :
  lowerState s (mσ >>= f) =
  lowerState s mσ >>= fun (x, s') ↦ lowerState s' (f x) := by
  simp [lowerState]
  rw [LawfulBernoulliInterpretable.interp_bind]

@[simp, grind =]
lemma lowerState_lift {x : m α} :
  lowerState s (StateT.lift x) = (·, s) <$> BernoulliInterpretable.interp x := by
  simp [lowerState, LawfulBernoulliInterpretable.interp_bind]

@[simp, grind =]
lemma lowerState_monadLift {x : m α} :
  lowerState s (monadLift x : StateT σ m α) = (·, s) <$> BernoulliInterpretable.interp x :=
  lowerState_lift

@[simp, grind =]
lemma lowerState_set {s' : σ} : lowerState s (set s' : StateT _ m PUnit) = pure ((), s') := by
  simp [lowerState]

@[simp]
lemma lowerState_ite {b : Bool} {c d : StateT σ BernoulliM α} :
  lowerState s (if b then c else d) = if b then lowerState s c else lowerState s d := by
  grind [=lowerState]

end

namespace Example

section

def fourtyTwoOnHeads : StateT Nat BernoulliM Unit := do
  let b ← Interp.flip half
  if b then set 42 else set 0

open ProbSpace Iris BI in
theorem wp_acceptHeads {n : ℕ} :
  ⊢ wp
      (lowerState n fourtyTwoOnHeads)
      ⦃X, X ~ bernoulliWeights half <&> fun b ↦ if b then ((), 42) else ((), 0)⦄ := by
  unfold fourtyTwoOnHeads
  simp
  sorry

end

end Example

end Interp

end Foxglove
