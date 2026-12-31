/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/AffineSituation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulOrthogonality.AffineComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulVanishing.OpenComplement
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictCounit
public import Preliminaries.DerivedCategories.Duality.KoszulOrthogonality.Abstract
import Preliminaries.Tags.StacksAttribute

/-!
# Objects orthogonal to a Koszul complex are direct images

Let `A` be a commutative ring, `f₁, …, f_r ∈ A`, `X = Spec A`, `j : U = D(f₁) ∪ … ∪ D(f_r) ⟶ X` the
open immersion and `K` the Koszul complex as an object of `D(𝒪_X)`. If `E` in `D_QCoh(𝒪_X)` has
`Hom(K⟦n⟧, E) = 0` for all `n`, then `E ⟶ Rj_*(E|_U)` is an isomorphism.

## Main results

* `DCAG.Koszul.Truncation.rightOrthogonal_koszulObject_iff`: the condition as orthogonality to the
  shifts of `K`.
* `DCAG.Koszul.Truncation.isIso_unit_of_hom_koszulObject_eq_zero`: the statement above.

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 09IR](https://stacks.math.columbia.edu/tag/09IR)
* [Stacks Project, Tag 08CZ](https://stacks.math.columbia.edu/tag/08CZ)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

-- The locally small derived category of `𝒪_X`-modules.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated
open DCAG.Duality.OpenImmersion

universe w u

namespace DCAG.Koszul.Truncation

section AnyModel

variable {A : Type u} [CommRing A] {r : ℕ}
  [HasDerivedCategory.{w} (Spec (CommRingCat.of A)).Modules] (f : Fin r → A)

/-- An object `E` of `D(𝒪_{Spec A})` is right orthogonal to the shifts of the Koszul complex `K` if
and only if every morphism `K⟦n⟧ ⟶ E` is zero for all `n`. -/
theorem rightOrthogonal_koszulObject_iff
    (E : DerivedCategory (Spec (CommRingCat.of A)).Modules) :
    ((singleton (koszulObject f)).shiftClosure ℤ).rightOrthogonal E ↔
      ∀ (n : ℤ) (g : (koszulObject f)⟦n⟧ ⟶ E), g = 0 := by
  refine ⟨fun h n g ↦ h g ⟨koszulObject f, n, Iso.refl _, ofObj_apply _ ()⟩, ?_⟩
  rintro h Z g ⟨W, n, e, hW⟩
  rw [singleton_iff] at hW
  subst hW
  rw [← cancel_epi e.inv, comp_zero]
  exact h n _

end AnyModel

section LocallySmall

variable {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)

/-- Let `j : U = D(f₁) ∪ … ∪ D(f_r) ⟶ Spec A` and `K` be the Koszul complex of `f₁, …, f_r`. If `E`
has quasi-coherent cohomology and every morphism `K⟦n⟧ ⟶ E` is zero for all `n`, then
`E ⟶ Rj_*(E|_U)` is an isomorphism. -/
@[stacks 09IR "(2) implies (1)"]
theorem isIso_unit_of_hom_koszulObject_eq_zero
    (E : DerivedCategory (Spec (CommRingCat.of A)).Modules)
    (hE : DerivedCategoryB.derivedCategoryB (A := (Spec (CommRingCat.of A)).Modules)
      (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of A)).ringCatSheaf) E)
    (h : ∀ (n : ℤ) (g : (koszulObject f)⟦n⟧ ⟶ E), g = 0) :
    IsIso ((derivedRestrictPushforwardAdjunction (openComplement f).ι).unit.app E) := by
  obtain ⟨M, b, c, hT⟩ := distinguished_cocone_triangle
    ((derivedRestrictPushforwardAdjunction (openComplement f).ι).unit.app E)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 ?_
  have hLM : IsZero ((derivedRestrict (openComplement f).ι).obj M) :=
    Triangle.isZero₃_of_isIso₁ _
      ((derivedRestrict (openComplement f).ι).map_distinguished _ hT)
      (isIso_map_unit_of_isIso_counit
        (derivedRestrictPushforwardAdjunction (openComplement f).ι) E inferInstance)
  have hortho : ∀ (n : ℤ) (g : (koszulObject f)⟦n⟧ ⟶ M), g = 0 :=
    (rightOrthogonal_koszulObject_iff f M).1
      (ext_of_isTriangulatedClosed₃ _ _ hT ((rightOrthogonal_koszulObject_iff f E).2 h)
        (rightOrthogonal_shiftClosure_singleton_rightAdjoint_obj
          (derivedRestrictPushforwardAdjunction (openComplement f).ι)
          (DCAG.Koszul.OpenComplement.isZero_derivedRestrict_koszulObject f) _))
  have hQM := AlgebraicGeometry.derivedCategoryB_obj₃_of_distTriang _ hT hE
    (derivedCategoryB_derivedPushforward_openComplement f _
      (DCAG.Duality.OpenImmersion.derivedCategoryB_derivedRestrict
        (openComplement f).ι E hE))
  exact isZero_of_forall_hom_koszulObject_eq_zero f M hQM hLM hortho

end LocallySmall

end DCAG.Koszul.Truncation

end
