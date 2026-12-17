module

public import Foxglove.Interp.Bernoulli.Basic
public import Foxglove.Rules.WP.Post

public section
namespace Foxglove

namespace Interp

variable {m : Type → Type} {α : Type} {a : α}

section

variable [BernoulliInterpretable m]

def lowerOption (m? : OptionT m α) : BernoulliM (Option α) :=
  BernoulliInterpretable.interp m?.run

@[grind _=_]
lemma lowerOption_def {m? : OptionT m α} :
  lowerOption m? = BernoulliInterpretable.interp m?.run := by
  rfl

end

section

variable [Monad m] [LawfulBernoulliInterpretable m]

attribute [local simp] LawfulBernoulliInterpretable.interp_pure
attribute [local grind =] LawfulBernoulliInterpretable.interp_pure

@[simp, grind =]
lemma lowerOption_pure : lowerOption (pure a : OptionT m _) = pure (.some a) := by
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
lemma lowerOption_orElse {x y : OptionT m α} :
    lowerOption (x <|> y) =
    lowerOption x >>= fun o ↦ o.elim (lowerOption y) (fun a ↦ pure (.some a)) := by
  rw [lowerOption, OptionT.run_orElse, Option.elimM, LawfulBernoulliInterpretable.interp_bind]
  congr 1
  funext o
  cases o <;> [rfl; simp]

@[simp]
lemma lowerOption_ite {b : Bool} {c d : OptionT BernoulliM α} :
  lowerOption (if b then c else d) = if b then lowerOption c else lowerOption d := by
  unfold lowerOption
  rfl

end

section WpRules

variable [Monad m] [LawfulBernoulliInterpretable m] [Inhabited α]

open Iris BI

variable {Q : RV (Option α) → FProp} in
theorem WP_FAILURE : Q (fun _ ↦ none) ⊢ wp (lowerOption (failure : OptionT m α)) Q := by
  rw [lowerOption_failure]
  exact WP_PURE

variable {C : m α} {Q : RV (Option α) → FProp} in
theorem WP_OPTION_LIFT :
    wp (lowerOption (monadLift C : OptionT m α)) Q ⊣⊢ wp C ⦃X, Q (some ∘ X)⦄ := by
  rw [lowerOption_monadLift, Proofs.wp_map, Proofs.wp_interp]
  exact .rfl

variable {x y : OptionT m α} {Q : RV (Option α) → FProp} in
theorem WP_ORELSE (hQ : AEProper Q) (hC : ∀ X : RV (Option α), Convex (Q X)) :
    wp (lowerOption x)
      ⦃X, valuePost X (fun o ↦ o.elim (wp (lowerOption y) Q) (fun a ↦ Q (fun _ ↦ some a)))⦄
    ⊢ wp (lowerOption (x <|> y)) Q := by
  rw [lowerOption_orElse]
  refine entails_trans (WP_CONS fun X ↦ valuePost_mono fun o ↦ ?_) (WP_BIND hQ hC)
  cases o
  · exact .rfl
  · exact WP_PURE

end WpRules

namespace Example

section

def acceptHeads : OptionT BernoulliM Unit := do
  let b ← Interp.flip half
  if b then pure () else failure

#check ProbSpace.CountableFootprintSpace

open ProbSpace Iris BI in
/--
An example of simp normal form on these. Ensure for your own stack that this eliminates
everything but `BernoulliM`.
-/
theorem wp_acceptHeads :
  ⊢ wp
      (lowerOption acceptHeads)
      ⦃X, X ~ bernoulliWeights half <&> fun b ↦ if b then .some () else .none⦄ := by
  unfold acceptHeads
  simp
  have h : (do let a ← Interp.flip half
               if a = true then Pure.pure (some ()) else Pure.pure none : BernoulliM (Option Unit))
      = (fun b ↦ if b then some () else none) <$> Interp.flip half := by
    rw [map_eq_pure_bind]
    congr 1
    funext b
    cases b <;> rfl
  rw [h, Proofs.wp_map]
  exact entails_trans WP_FLIP (WP_CONS fun X ↦ DIST_FUN)

end

end Example

end Interp

end Foxglove
