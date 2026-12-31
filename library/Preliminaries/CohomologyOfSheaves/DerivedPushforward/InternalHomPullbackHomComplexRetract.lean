/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
InternalHomPullbackHomComplexRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackDevissage
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackHomComplexMap
public import Preliminaries.CohomologyOnSites.InternalHom.CurryingHomEquiv
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.ModulesOnSites.GrothendieckAbelian

/-!
# The comparison of pullback and internal Hom complexes is natural in the first argument

Let `h : X ⟶ Y` be a morphism of ringed spaces. The morphism
`h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is natural in `E`. Hence it is an isomorphism at a
retract of a complex at which it is one. Its source and target are additive functors of `E`.

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.pullbackHomComplexMap_naturality_source`: the
  naturality.
* `DCAG.Cohomology.DerivedInternalHomPullback.isIso_pullbackHomComplexMap_of_retract`: the statement
  on retracts.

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

/-! ### Naturality of the bijection in the internal hom -/

section Dinaturality

variable (Z : RingedSpace.{u, u})

attribute [local instance 10000] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- Let `φ : B' ⟶ B` be a morphism of complexes. Under the bijection of morphisms
`A ⟶ SheafHom(B, C)` and `Tot(A ⊗ B) ⟶ C`, the composition with `SheafHom(φ, C)` corresponds to the
composition with `1 ⊗ φ`. -/
theorem curryHomEquivPair_dinaturality
    (A B B' C : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (φ : B' ⟶ B)
    (ψ : A ⟶ ((AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
      (AlgebraicGeometry.RingedSpace.toRingedSite Z)).obj (op B)).obj C) :
    AlgebraicGeometry.RingedSite.curryHomEquivPair
        (AlgebraicGeometry.RingedSpace.toRingedSite Z) A B' C
        (ψ ≫ ((AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
          (AlgebraicGeometry.RingedSpace.toRingedSite Z)).map φ.op).app C) =
      (totalComplexPair
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z).sheaf)).map (𝟙 A ×ₘ φ) ≫
        AlgebraicGeometry.RingedSite.curryHomEquivPair
          (AlgebraicGeometry.RingedSpace.toRingedSite Z) A B C ψ := by
  rw [uncurry_map_id_mkHom
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} (Z).sheaf).map₂HomologicalComplexReg
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) A φ]
  exact AlgebraicGeometry.RingedSite.curryHomEquiv_dinaturality
    (AlgebraicGeometry.RingedSpace.toRingedSite Z) A C φ ψ

end Dinaturality

/-! ### Naturality in the first argument -/

section Transfer

variable {X Y : RingedSpace.{u, u}} (h : X ⟶ Y)

attribute [local instance 10000] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- The morphism `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is natural in `E`. -/
theorem pullbackHomComplexMap_naturality_source
    {E E' : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ} (φ : E' ⟶ E)
    (F : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (pullbackComplex h).map
          (((AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
            (AlgebraicGeometry.RingedSpace.toRingedSite Y)).map φ.op).app F) ≫
        pullbackHomComplexMap h E' F =
      pullbackHomComplexMap h E F ≫
        ((AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
          (AlgebraicGeometry.RingedSpace.toRingedSite X)).map
            ((pullbackComplex h).map φ).op).app ((pullbackComplex h).obj F) :=
  Transpose.homComparison_naturality_source (pullbackComplex h)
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
    (pullbackTensorComplexNatIso h)
    (curryHomEquivPair_naturality_source Y) (curryHomEquivPair_dinaturality Y)
    (curryHomEquivPair_naturality_source X) (curryHomEquivPair_dinaturality X) φ F

/-- If `E'` is a retract of `E` and the morphism `h^* SheafHom(E, F) ⟶ SheafHom(h^* E, h^* F)` is an
isomorphism, then so is the morphism for `E'`. -/
theorem isIso_pullbackHomComplexMap_of_retract
    (F : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    {E E' : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ}
    (i : E' ⟶ E) (r : E ⟶ E') (hir : i ≫ r = 𝟙 E')
    (hE : IsIso (pullbackHomComplexMap h E F)) :
    IsIso (pullbackHomComplexMap h E' F) :=
  Transpose.isIso_homComparison_of_retract (pullbackComplex h)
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
    (pullbackTensorComplexNatIso h)
    (curryHomEquivPair_naturality_source Y) (curryHomEquivPair_dinaturality Y)
    (curryHomEquivPair_naturality_source X) (curryHomEquivPair_dinaturality X) F i r hir hE

/-- The internal Hom complex is an additive functor of its first argument. -/
theorem additive_sheafHomComplexFlip (Z : RingedSpace.{u, u})
    (F : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    ((AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
      (AlgebraicGeometry.RingedSpace.toRingedSite Z)).flip.obj F).Additive where
  map_add {K L f g} := by
    change AlgebraicGeometry.RingedSite.homMap (AlgebraicGeometry.RingedSpace.toRingedSite Z)
        (f + g).unop (𝟙 F) =
      AlgebraicGeometry.RingedSite.homMap (AlgebraicGeometry.RingedSpace.toRingedSite Z)
          f.unop (𝟙 F) +
        AlgebraicGeometry.RingedSite.homMap (AlgebraicGeometry.RingedSpace.toRingedSite Z)
          g.unop (𝟙 F)
    rw [unop_add, AlgebraicGeometry.RingedSite.homMap_add_left]

/-- The functor `E ↦ h^* SheafHom(E, F)` is additive. -/
theorem additive_comparisonSourceFunctorComplex
    (F : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (Transpose.comparisonSourceFunctor (pullbackComplex h)
      (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
        (AlgebraicGeometry.RingedSpace.toRingedSite Y)) F).Additive :=
  have := additive_sheafHomComplexFlip Y F
  inferInstanceAs
    (((AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
      (AlgebraicGeometry.RingedSpace.toRingedSite Y)).flip.obj F ⋙ pullbackComplex h).Additive)

/-- The functor `E ↦ SheafHom(h^* E, h^* F)` is additive. -/
theorem additive_comparisonTargetFunctorComplex
    (F : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (Transpose.comparisonTargetFunctor (pullbackComplex h)
      (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
        (AlgebraicGeometry.RingedSpace.toRingedSite X)) F).Additive :=
  have := additive_sheafHomComplexFlip X ((pullbackComplex h).obj F)
  inferInstanceAs
    (((pullbackComplex h).op ⋙
      (AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor
        (AlgebraicGeometry.RingedSpace.toRingedSite X)).flip.obj
          ((pullbackComplex h).obj F)).Additive)

end Transfer

end DCAG.Cohomology.DerivedInternalHomPullback

end
