module

public import Foxglove.Interp.Bernoulli.Basic
public import Foxglove.Rules

public section
namespace Foxglove

namespace Interp

variable {m : Type → Type} {α : Type}
         {σ : Type} {s : σ}

section

variable [BernoulliInterpretable m]

def lowerOption (m? : OptionT m α) : BernoulliM (Option α) :=
  BernoulliInterpretable.interp m?.run

@[grind _=_]
lemma lowerOption_def {m? : OptionT m α} :
  lowerOption m? = BernoulliInterpretable.interp m?.run := by
  rfl

def lowerState (s : σ) (m? : StateT σ m α) : BernoulliM (α × σ) :=
  BernoulliInterpretable.interp (m?.run s)

lemma lowerState_def {ms? : StateT σ m α} :
  lowerState s ms? = BernoulliInterpretable.interp (ms?.run s) := by
  rfl

end

section

variable [Monad m] [LawfulBernoulliInterpretable m]

attribute [local simp] LawfulBernoulliInterpretable.interp_pure
attribute [local grind =] LawfulBernoulliInterpretable.interp_pure

@[simp, grind =]
lemma lowerOption_pure {a : α} : lowerOption (pure a : OptionT m _) = pure (.some a) := by
  simp [lowerOption]

@[simp, grind =]
lemma lowerOption_failure : lowerOption (failure : OptionT m α) = pure .none := by
  simp [lowerOption]

@[simp, grind =]
lemma lowerOption_bind {β : Type} {m? : OptionT m α} {f : α → OptionT m β} :
  lowerOption (m? >>= f) =
  lowerOption m? >>= fun o ↦ o.elim (pure .none) (lowerOption ∘ f) := by
  rw [lowerOption, OptionT.run_bind, Option.elimM, LawfulBernoulliInterpretable.interp_bind]
  congr 1
  funext o
  cases o <;> [simp; rfl]

@[simp, grind _=_]
lemma lowerOption_lift {x : m α} :
  lowerOption (OptionT.lift x) = .some <$> BernoulliInterpretable.interp x := by
  simp [lowerOption, OptionT.run_lift, LawfulBernoulliInterpretable.interp_bind]

@[simp, grind =]
lemma lowerOption_monadLift {x : m α} :
  lowerOption (monadLift x : OptionT m α) = .some <$> BernoulliInterpretable.interp x :=
  lowerOption_lift

@[simp]
lemma lowerOption_ite {b : Bool} {c d : OptionT BernoulliM α} :
  lowerOption (if b then c else d) = if b then lowerOption c else lowerOption d := by
  unfold lowerOption
  rfl

end

namespace Example

section

def acceptHeads : OptionT BernoulliM Unit := do
  let b ← Interp.flip half
  if b then pure () else failure

open ProbSpace Iris BI in
theorem wp_acceptHeads :
  ⊢ wp
      (lowerOption acceptHeads)
      ⦃X, X ~ bernoulliWeights half <&> fun b ↦ if b then .some () else .none⦄ := by
  unfold acceptHeads
  simp
  sorry

end

end Example

end Interp

end Foxglove
