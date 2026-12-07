module

public import Foxglove.Interp.Bernoulli.Basic
public import Foxglove.Rules

public section
namespace Foxglove

namespace Interp

variable {m : Type → Type}
         {α : Type} {a : α}
         {σ : Type} [Inhabited σ] {s : σ}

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

section Kawmpawzishun

variable {σ₁ σ₂ : Type}
         {s₁ : σ₁} {s₂ : σ₂}

/--
Yes I am aware that `bind pure` is `map`.
-/
def onFst (mσ : StateT σ₁ BernoulliM α) : StateT (σ₁ × σ₂) BernoulliM α :=
  fun (s₁, s₂) ↦
    mσ.run s₁ >>= fun (x, s'₁) ↦ pure (x, s'₁, s₂)

/--
Yes I am aware that `bind pure` is `map`.
-/
def onSnd (mσ : StateT σ₂ BernoulliM α) : StateT (σ₁ × σ₂) BernoulliM α :=
  fun (s₁, s₂) ↦
    mσ.run s₂ >>= fun (x, s'₂) ↦ pure (x, s₁, s'₂)

namespace MaybeLikeThis

/--
Yes I am aware that `bind pure` is `map`.
-/
lemma lowerState_onFst {mσ : StateT σ₁ _ α} :
  lowerState (s₁, s₂) (onFst mσ) =
  mσ.run s₁ >>= fun (x, s₁') ↦ pure (x, s₁', s₂) := by
  rfl

/--
Yes I am aware that `bind pure` is `map`.
-/
lemma lowerState_onSnd {mσ : StateT σ₂ _ α} :
  lowerState (s₁, s₂) (onSnd mσ) =
  mσ.run s₂ >>= fun (x, s₂') ↦ pure (x, s₁, s₂') := by
  rfl

end MaybeLikeThis

namespace ButProbablyLikeThis

/--
Yes I am aware that `bind pure` is `map`.
-/
@[simp]
lemma lowerState_onFst {s : σ₁ × σ₂} {mσ : StateT σ₁ _ α} :
  lowerState s (onFst mσ) =
  lowerState s.1 mσ >>= fun (x, s₁') ↦ pure (x, s₁', s.2) := by
  rfl

/--
Yes I am aware that `bind pure` is `map`.
-/
@[simp]
lemma lowerState_onSnd {s : σ₁ × σ₂} {mσ : StateT σ₂ _ α} :
  lowerState s (onSnd mσ) =
  lowerState s.2 mσ >>= fun (x, s₂') ↦ pure (x, s.1, s₂') := by
  rfl

end ButProbablyLikeThis

theorem nowwhat {n k : ℕ} {mσ : StateT ℕ BernoulliM Unit} {P : FProp}
  (h : ⊢ wp (lowerState n mσ) ⦃Q, P⦄) : ⊢ wp (lowerState (n, k) (onFst mσ)) ⦃Q, P⦄ := by
  simp
  convert h
  simp

end Kawmpawzishun

end Interp

end Foxglove
