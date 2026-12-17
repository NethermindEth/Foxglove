module

public import Foxglove.Rules
public import Foxglove.Rules.WP.Post

public section
namespace Foxglove

open ProbSpace
open Iris OrderedUnitalResourceAlgebra
open UpperSetBI
open Iris BI UpperSetBI OURAProp
open Interp

noncomputable section

/-! # Sequencing rules for laws

Derived `wp` rules for programs whose result has a known law: the law of `C >>= F` is the law
of `C` bound with the laws of the continuations (`wp_bind_law`), and a deterministic
continuation pushes the law forward (`wp_bind_pure`). -/

/-- **Sequencing two samplers.**  The law of `C >>= F` is the law of `C` bound with the laws
of the continuations: `WP_BIND_COND` at the law of `C`, `C_BIND` to recollect the fibres. -/
theorem wp_bind_law {m : Type → Type} [Monad m] [LawfulBernoulliInterpretable m]
    {α β : Type} [Inhabited α] [Inhabited β] {C : m α} {F : α → m β} {ν : PMF α}
    {κ : α → PMF β} (hC : ⊢ wp C ⦃X, X ~ ν⦄) (hF : ∀ v, ⊢ wp (F v) ⦃Y, Y ~ κ v⦄) :
    ⊢ wp (C >>= F) ⦃Y, Y ~ ν.bind κ⦄ := by
  have hfib : ∀ (X : RV α) (v : α), (⌈X = v⌉ : FProp) ⊢
      ⌈X = v⌉ ∗ wp (F v) ⦃Y, Y ~ κ v⦄ := by
    intro X v
    iintro H
    isplitl [H]
    · iexact H
    · exact hF v
  iapply (WP_CONS fun Y ↦ C_BIND (μ := ν) (κ := κ) (X := Y))
  iapply (WP_BIND_COND (ν := ν) fun v ↦ aeProper_hasDistribution (κ v))
  iapply (WP_CONS fun X ↦ entails_trans (C_UNIT_R (E := X) (μ := ν)).1 (C_CONS (hfib X)))
  exact hC

/-- **Sequencing with a deterministic continuation.**  A sampler followed by a pure function
reports the push-forward of the sampler's law: `wp_bind_law`, with `WP_PURE` and
`DISTR_DIRAC` in every fibre. -/
theorem wp_bind_pure {m : Type → Type} [Monad m] [LawfulBernoulliInterpretable m]
    {α β : Type} [Inhabited α] [Inhabited β] {C : m α} {ν : PMF α} (g : α → β)
    (hC : ⊢ wp C ⦃X, X ~ ν⦄) :
    ⊢ wp (C >>= fun x ↦ pure (g x)) ⦃Y, Y ~ PMF.map g ν⦄ := by
  have hmix : ν.bind (fun v ↦ δ (g v)) = PMF.map g ν := PMF.bind_pure_comp g ν
  rw [← hmix]
  exact wp_bind_law hC fun v ↦ by
    iapply (WP_PURE (Q := fun Y ↦ Y ~ δ (g v)))
    exact DISTR_DIRAC

end

end Foxglove
