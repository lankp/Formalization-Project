/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackHomComplexMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.BifunctorProdMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackComplexMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingHomEquiv
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The comparison of pullback and internal Hom complexes

Let `h : X ⟶ Y` be a morphism of ringed spaces. For complexes `E` and `F` of `O_Y`-modules there is
a canonical morphism of complexes `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)`. It corresponds to
`h^* SheafHom(E, F) ⊗ h^* E ⟶ h^* F`, the pullback of the evaluation.

## Main definitions

* `DCAG.Cohomology.DerivedInternalHomPullback.pullbackHomComplexMap`: the morphism.

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.curryHomEquivPair_naturality_source`: the bijection of
  morphisms `A ⟶ SheafHom(B, C)` and `Tot(A ⊗ B) ⟶ C` is natural in `A`.

## References

* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedPullbackTensor

namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local instance_reducible] DCAG.KFlat.modulePullback
  CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf


/-! ### The comparison -/

section Comparison

variable {X Y : RingedSpace.{u, u}} (h : X ⟶ Y)

attribute [local instance 10000] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- The canonical morphism of complexes `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)`, for complexes
`E` and `F` of `O_Y`-modules. -/
def pullbackHomComplexMap
    (E F : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackComplex h).obj
        ((AlgebraicGeometry.RingedSite.sheafHomComplex
          (AlgebraicGeometry.RingedSpace.toRingedSite Y) E F).obj) ⟶
      (AlgebraicGeometry.RingedSite.sheafHomComplex
        (AlgebraicGeometry.RingedSpace.toRingedSite X) ((pullbackComplex h).obj E)
        ((pullbackComplex h).obj F)).obj :=
  Transpose.homComparison (pullbackComplex h)
    (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
      (AlgebraicGeometry.RingedSpace.toRingedSite Y))
    (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
      (AlgebraicGeometry.RingedSpace.toRingedSite X))
    (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Y).sheaf))
    (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (X).sheaf))
    (AlgebraicGeometry.RingedSite.curryHomEquivPair
      (AlgebraicGeometry.RingedSpace.toRingedSite Y))
    (AlgebraicGeometry.RingedSite.curryHomEquivPair
      (AlgebraicGeometry.RingedSpace.toRingedSite X))
    (pullbackTensorComplexNatIso h) E F

end Comparison

/-! ### Naturality of the bijection in the source -/

section Naturality

variable (Z : RingedSpace.{u, u})

attribute [local instance 10000] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- The bijection of morphisms `A ⟶ SheafHom(B, C)` and `Tot(A ⊗ B) ⟶ C` of complexes is natural in
`A`. -/
theorem curryHomEquivPair_naturality_source
    (A A' B C : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (φ : A ⟶ A')
    (ψ : A' ⟶ ((AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
      (AlgebraicGeometry.RingedSpace.toRingedSite Z)).obj (op B)).obj C) :
    AlgebraicGeometry.RingedSite.curryHomEquivPair
        (AlgebraicGeometry.RingedSpace.toRingedSite Z) A B C (φ ≫ ψ) =
      (totalComplexPair (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).map
          (φ ×ₘ 𝟙 B) ≫
        AlgebraicGeometry.RingedSite.curryHomEquivPair
          (AlgebraicGeometry.RingedSpace.toRingedSite Z) A' B C ψ := by
  rw [CategoryTheory.uncurry_map_mkHom_id
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf).map₂HomologicalComplexReg
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) φ B]
  exact AlgebraicGeometry.RingedSite.curryHomEquiv_naturality_source
    (AlgebraicGeometry.RingedSpace.toRingedSite Z) φ B C ψ

end Naturality

end DCAG.Cohomology.DerivedInternalHomPullback

end
