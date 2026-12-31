/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedFunctorLongExactVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedFunctorLongExact

/-!
# Vanishing from the long exact sequence of right derived functors

Let `F ⟶ G ⟶ H` be a sequence of additive functors that is short exact on injective objects.

## Main results

* `CategoryTheory.isZero_rightDerived_succ_of_epi`: `Rⁿ⁺¹F(X) = 0` if `Rⁿ⁺¹G(X) = 0` and
  `RⁿG(X) ⟶ RⁿH(X)` is an epimorphism.
* `CategoryTheory.isZero_rightDerived_of_isZero_of_isZero`: `RⁿG(X) = 0` if `RⁿF(X) = 0` and
  `RⁿH(X) = 0`.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 0CRS](https://stacks.math.columbia.edu/tag/0CRS)
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Limits

section Abstract

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasInjectiveResolutions A] {F G H : A ⥤ B}
  [F.Additive] [G.Additive] [H.Additive]
  (i : F ⟶ G) (q : G ⟶ H) (hiq : i ≫ q = 0)
  (hinj : ∀ X : A, Injective X → (NatTrans.appShortComplex i q hiq X).ShortExact)

include hinj

/-- Let `F ⟶ G ⟶ H` be short exact on injective objects. If `Rⁿ⁺¹G(X) = 0` and `RⁿG(X) ⟶ RⁿH(X)` is
an epimorphism, then `Rⁿ⁺¹F(X) = 0`. -/
theorem isZero_rightDerived_succ_of_epi (X : A) (n : ℕ)
    (hG : IsZero ((G.rightDerived (n + 1)).obj X))
    (hq : Epi ((NatTrans.rightDerived q n).app X)) :
    IsZero ((F.rightDerived (n + 1)).obj X) := by
  have hE := exact_rightDerived_composableArrows₅ i q hiq hinj (injectiveResolution X) n
  have h3 := hE.exact 2
  have hδ : InjectiveResolution.rightDerivedDelta i q hiq hinj (injectiveResolution X) n = 0 :=
    (cancel_epi ((NatTrans.rightDerived q n).app X)).1 (by
      rw [comp_zero]
      exact hE.toIsComplex.zero 1)
  exact h3.isZero_X₂ hδ (hG.eq_of_tgt _ _)

/-- Let `F ⟶ G ⟶ H` be short exact on injective objects. If `RⁿF(X) = 0` and `RⁿH(X) = 0`, then
`RⁿG(X) = 0`. -/
theorem isZero_rightDerived_of_isZero_of_isZero (X : A) (n : ℕ)
    (hF : IsZero ((F.rightDerived n).obj X)) (hH : IsZero ((H.rightDerived n).obj X)) :
    IsZero ((G.rightDerived n).obj X) := by
  have hE := exact_rightDerived_composableArrows₅ i q hiq hinj (injectiveResolution X) n
  exact (hE.exact 0).isZero_X₂ (hF.eq_of_src _ _) (hH.eq_of_tgt _ _)

end Abstract

end CategoryTheory

end
