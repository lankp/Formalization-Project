/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineDualizingUniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedTensor
public import SchemeTheory.Schemes.Modules.TildeExactness
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedTensorReseat
public import Preliminaries.MoreOnAlgebra.KFlat.ChosenResolution
public import Preliminaries.Categories.Monoidal.InternalHomEvaluationBijection
public import Preliminaries.MoreOnAlgebra.TensorBifunctorIsoGeneral
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle

/-!
# Two dualizing complexes on an affine scheme differ by an invertible object

Let `R` be a Noetherian ring and let `ω`, `ω'` be dualizing complexes for `R` in the sense of
[Stacks, Tag 0A7B]. Their associated complexes of sheaves on `X = Spec R` differ by derived
tensoring with an invertible object of `D(𝒪_X)`: there is an invertible `L` with
`ω̃' ≅ ω̃ ⊗^L_{𝒪_X} L`, namely the associated complex of `RHom_R(ω, ω')`.

## Main definitions

* `DCAG.Duality.derivedTensorGeneralCompare`: the isomorphism between the values of any two
  derived tensor products of `R`-modules in the sense of [Stacks, Tag 0BYI] on a pair of objects.

## Main results

* `DCAG.Duality.isInvertible_obj_of_tensorIso`: a functor carrying tensor products and the
  unit to tensor products and the unit, objectwise, preserves invertible objects.

## References

* [Stacks Project, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
* [Stacks Project, Tag 0A7F](https://stacks.math.columbia.edu/tag/0A7F)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.DerivedTensor Opposite
open AlgebraicGeometry

universe u

open scoped AlgebraicGeometry.StandardDerivedModuleCat

attribute [local instance] DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor

namespace DCAG.Duality

/-! ### Transport of invertibility along a functor -/

/-- An invertible object of a monoidal category stays invertible under a functor which carries
tensor products to tensor products and the unit to the unit, objectwise. -/
theorem isInvertible_obj_of_tensorIso {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D)
    (t : ∀ A B : C, F.obj (A ⊗ B) ≅ F.obj A ⊗ F.obj B) (e : F.obj (𝟙_ C) ≅ 𝟙_ D)
    {J : C} (hJ : MonoidalCategory.IsInvertible J) :
    MonoidalCategory.IsInvertible (F.obj J) := by
  obtain ⟨d⟩ := hJ
  exact ⟨{ inv := F.obj d.inv
           isoLeft := (t J d.inv).symm ≪≫ F.mapIso d.isoLeft ≪≫ e
           isoRight := (t d.inv J).symm ≪≫ F.mapIso d.isoRight ≪≫ e }⟩

/-! ### Comparing two derived tensor products of modules -/

/-- **Any two derived tensor products of `R`-modules agree on a pair of objects**: the
isomorphism between their values, through the total tensor complex of the chosen K-flat
resolutions of representatives of the two objects. -/
def derivedTensorGeneralCompare (A : Type u) [CommRing A]
    (T S : DerivedTensorProductGeneral.{u, u} A) (K L : TorAmplitudeTriangle.DerivedCat A) :
    (T.tensor.obj K).obj L ≅ (S.tensor.obj K).obj L := by
  let rK := CochainComplex.KFlat.chosenResolution.{u, u} (DerivedCategory.Q.objPreimage K)
  let rL := CochainComplex.KFlat.chosenResolution.{u, u} (DerivedCategory.Q.objPreimage L)
  haveI := rK.quasiIso
  haveI := rL.quasiIso
  let eK : DerivedCategory.Q.obj rK.complex ≅ K :=
    asIso (DerivedCategory.Q.map rK.π) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  let eL : DerivedCategory.Q.obj rL.complex ≅ L :=
    asIso (DerivedCategory.Q.map rL.π) ≪≫ DerivedCategory.Q.objObjPreimageIso L
  exact (T.tensor.mapIso eK.symm).app L ≪≫
    (T.tensor.obj (DerivedCategory.Q.obj rK.complex)).mapIso eL.symm ≪≫
    T.comparison rK.complex rL.complex rK.kFlat rL.kFlat ≪≫
    (S.comparison rK.complex rL.complex rK.kFlat rL.kFlat).symm ≪≫
    (S.tensor.mapIso eK).app (DerivedCategory.Q.obj rL.complex) ≪≫
    (S.tensor.obj K).mapIso eL

end DCAG.Duality

end
