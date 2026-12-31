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

@[simp, grind =]
lemma lowerState_get : lowerState s (get : StateT _ m σ) = pure (s, s) := by
  simp [lowerState]

@[simp, grind =]
lemma lowerState_modify {g : σ → σ} :
    lowerState s (modify g : StateT _ m PUnit) = pure ((), g s) := by
  simp [lowerState]

@[simp, grind =]
lemma lowerState_modifyGet {g : σ → α × σ} :
    lowerState s (modifyGet g : StateT _ m α) = pure (g s) := by
  simp [lowerState]

@[simp]
lemma lowerState_ite {b : Bool} {c d : StateT σ BernoulliM α} :
  lowerState s (if b then c else d) = if b then lowerState s c else lowerState s d := by
  grind [=lowerState]

end

section WpRules

variable [Monad m] [LawfulBernoulliInterpretable m]

open Iris BI

variable {Q : RV (σ × σ) → FProp} in
theorem WP_GET : Q (fun _ ↦ (s, s)) ⊢ wp (lowerState s (get : StateT _ m σ)) Q := by
  rw [lowerState_get]
  exact WP_PURE

variable {s' : σ} {Q : RV (PUnit × σ) → FProp} in
theorem WP_SET : Q (fun _ ↦ ((), s')) ⊢ wp (lowerState s (set s' : StateT _ m PUnit)) Q := by
  rw [lowerState_set]
  exact WP_PURE

variable {g : σ → σ} {Q : RV (PUnit × σ) → FProp} in
theorem WP_MODIFY :
    Q (fun _ ↦ ((), g s)) ⊢ wp (lowerState s (modify g : StateT _ m PUnit)) Q := by
  rw [lowerState_modify]
  exact WP_PURE

variable [Inhabited α] {g : σ → α × σ} {Q : RV (α × σ) → FProp} in
theorem WP_MODIFY_GET :
    Q (fun _ ↦ g s) ⊢ wp (lowerState s (modifyGet g : StateT _ m α)) Q := by
  rw [lowerState_modifyGet]
  exact WP_PURE

variable [Inhabited α] {C : m α} {Q : RV (α × σ) → FProp} in
theorem WP_STATE_LIFT :
    wp (lowerState s (monadLift C : StateT σ m α)) Q ⊣⊢ wp C ⦃X, Q (fun ω ↦ (X ω, s))⦄ := by
  rw [lowerState_monadLift, Proofs.wp_map, Proofs.wp_interp]
  exact .rfl

end WpRules

namespace Example

section

def fourtyTwoOnHeads : StateT Nat BernoulliM Unit := do
  let b ← Interp.flip half
  if b then set 42 else set 0

open ProbSpace Iris BI in
/--
An example of simp normal form on these. Ensure for your own stack that this eliminates
everything but `BernoulliM`.
-/
private theorem wp_fourtyTwoOnHeadss {n : ℕ} :
  ⊢ wp
      (lowerState n fourtyTwoOnHeads)
      ⦃X, X ~ bernoulliWeights half <&> fun b ↦ if b then ((), 42) else ((), 0)⦄ := by
  unfold fourtyTwoOnHeads
  simp
  have h : (do let a ← Interp.flip half
               if a = true then Pure.pure ((), 42) else Pure.pure ((), 0) : BernoulliM (Unit × ℕ))
      = (fun b ↦ if b then ((), 42) else ((), 0)) <$> Interp.flip half := by
    rw [map_eq_pure_bind]
    congr 1
    funext b
    cases b <;> rfl
  rw [h, Proofs.wp_map]
  exact entails_trans WP_FLIP (WP_CONS fun X ↦ DIST_FUN)

end

end Example

section Composition

variable {σ₁ σ₂ : Type}
         {s₁ : σ₁} {s₂ : σ₂}

def onFst (mσ : StateT σ₁ BernoulliM α) : StateT (σ₁ × σ₂) BernoulliM α :=
  fun (s₁, s₂) ↦
    mσ.run s₁ >>= fun (x, s'₁) ↦ pure (x, s'₁, s₂)

def onSnd (mσ : StateT σ₂ BernoulliM α) : StateT (σ₁ × σ₂) BernoulliM α :=
  fun (s₁, s₂) ↦
    mσ.run s₂ >>= fun (x, s'₂) ↦ pure (x, s₁, s'₂)

@[simp, grind =]
lemma lowerState_onFst {s : σ₁ × σ₂} {mσ : StateT σ₁ _ α} :
  lowerState s (onFst mσ) =
  lowerState s.1 mσ >>= fun (x, s₁') ↦ pure (x, s₁', s.2) := by
  rfl

@[simp, grind =]
lemma lowerState_onSnd {s : σ₁ × σ₂} {mσ : StateT σ₂ _ α} :
  lowerState s (onSnd mσ) =
  lowerState s.2 mσ >>= fun (x, s₂') ↦ pure (x, s.1, s₂') := by
  rfl

end Composition

end Interp

end Foxglove
