/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedFunctorLongExactVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedFunctorLongExact

/-!
# Vanishing and isomorphism criteria from the long exact sequence of right derived functors

Let `0 → K → F → H → 0` be a sequence of additive functors which is short exact on injective
objects. Its long exact sequence of right derived functors
(`CategoryTheory.longExact_rightDerived_of_shortExact_on_injectives`) gives, at a fixed object
`X`:

* if all `Rⁿ K (X)` vanish, every `Rⁿ q : Rⁿ F (X) ⟶ Rⁿ H (X)` is an isomorphism;
* if all `Rⁿ F (X)` and all `Rⁿ H (X)` vanish, so do all `Rⁿ K (X)`.

## Main results

In a single degree, for a short complex `F ⟶ G ⟶ H` short exact on injective objects:

* `CategoryTheory.isZero_rightDerived_succ_of_epi`: `Rⁿ⁺¹F(X) = 0` when `Rⁿ⁺¹G(X) = 0` and
  `RⁿG(X) ⟶ RⁿH(X)` is an epimorphism.
* `CategoryTheory.isZero_rightDerived_of_isZero_of_isZero`: `RⁿG(X) = 0` when
  `RⁿF(X) = 0 = RⁿH(X)`.

These degreewise forms are what dimension-shifting and Mayer–Vietoris arguments read off, the
typical instance being the Mayer–Vietoris sequence of global sections of an elementary
distinguished square, which is short exact on injective modules (Stacks 08GW).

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

/-- **Dimension shifting along a short complex of functors.**  Let `F ⟶ G ⟶ H` be a short
complex of additive functors which is short exact on injective objects.  If `Rⁿ⁺¹G(X) = 0` and
`RⁿG(X) ⟶ RⁿH(X)` is an epimorphism, then `Rⁿ⁺¹F(X) = 0`: in the long exact sequence the
connecting map `RⁿH(X) ⟶ Rⁿ⁺¹F(X)` is then both zero and onto. -/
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

/-- **The middle term of a short complex of functors.**  If `F ⟶ G ⟶ H` is short exact on
injective objects and `RⁿF(X) = 0 = RⁿH(X)`, then `RⁿG(X) = 0`. -/
theorem isZero_rightDerived_of_isZero_of_isZero (X : A) (n : ℕ)
    (hF : IsZero ((F.rightDerived n).obj X)) (hH : IsZero ((H.rightDerived n).obj X)) :
    IsZero ((G.rightDerived n).obj X) := by
  have hE := exact_rightDerived_composableArrows₅ i q hiq hinj (injectiveResolution X) n
  exact (hE.exact 0).isZero_X₂ (hF.eq_of_src _ _) (hH.eq_of_tgt _ _)

end Abstract

end CategoryTheory

end
