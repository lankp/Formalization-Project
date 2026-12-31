/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/Triangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange

/-!
# The derived pullback is exact

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. The derived pullback
`Lf^* : D(O_Y) ⥤ D(O_X)` commutes with the shift and is an exact functor. Hence so does its right
adjoint `Rf_*`.

## Main results

* `DCAG.Cohomology.KFlatDerivedPullback.isKFlat_obj₃_of_distTriang`: the cone of a morphism of
  K-flat complexes is K-flat.
* `DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_isTriangulated`: the derived pullback is
  exact.
* `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward_isTriangulated`: the derived
  pushforward is exact.

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.KFlatDerivedPullback

universe u

noncomputable section

attribute [local instance] HasDerivedCategory.standard

section Space

variable (Y : RingedSpace.{u, u})

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  hasMapBifunctorSheafTensor

/-- In a distinguished triangle of `K(O_Y)`, the third object is K-flat if the first two are. -/
theorem isKFlat_obj₃_of_distTriang
    (T : Triangle
      (HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)))
    (hT : T ∈ distTriang _) (h₁ : IsKFlat Y T.obj₁) (h₂ : IsKFlat Y T.obj₂) :
    IsKFlat Y T.obj₃ :=
  CochainComplex.KFlatBifunctor.kFlat_obj₃_of_distTriang _ T.mor₁ T.mor₂ T.mor₃ hT h₁ h₂

end Space

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- Degreewise pullback followed by localization is a triangulated functor. -/
instance pullbackOnHomotopy_isTriangulated :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f).IsTriangulated :=
  Functor.IsTriangulated.instComp
    (F := (modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ))
    (G := DerivedCategory.Qh)

/-- The derived pullback commutes with the shift. -/
@[instance_reducible, stacks 06YJ "compatibility with shifts"]
instance derivedPullback_commShift :
  (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).CommShift ℤ :=
  DCAG.PseudoCoherence.leftDerivedCommShift
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) ℤ

/-- The canonical comparison from the derived pullback to degreewise pullback commutes with the
shift. -/
instance derivedPullbackComparison_commShift :
    NatTrans.CommShift (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
      f) ℤ :=
  DCAG.PseudoCoherence.leftDerivedCommShift_compatibility
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) ℤ

variable (Y) in
/-- Every morphism of `D(O_Y)` is isomorphic to the image of a morphism of K-flat complexes. -/
private theorem essSurj_mapArrow_isKFlat_Qh :
    ((IsKFlat Y).ι ⋙ DerivedCategory.Qh).mapArrow.EssSurj := by
  have hP := hasResolutions_isKFlat Y
  have : (LeftDerivedByResolutions.inclusionLocalizerMorphism
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
      (IsKFlat Y)).HasLeftResolutions := fun M ↦ by
    obtain ⟨K, hK, s, hs⟩ := hP M
    exact ⟨{ X₁ := ⟨K, hK⟩, w := s, hw := hs }⟩
  have := LeftDerivedByResolutions.isLocalizedEquivalence_inclusionLocalizerMorphism
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (IsKFlat Y)
  have := LeftDerivedByResolutions.hasRightCalculusOfFractions_inverseImage_ι
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
    (IsKFlat Y)
  have : ((IsKFlat Y).ι ⋙ DerivedCategory.Qh).IsLocalization
      ((HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y))
        (ComplexShape.up ℤ)).inverseImage (IsKFlat Y).ι) :=
    LocalizerMorphism.IsLocalizedEquivalence.isLocalization
      (LeftDerivedByResolutions.inclusionLocalizerMorphism
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ))
        (IsKFlat Y)) DerivedCategory.Qh
  exact Localization.essSurj_mapArrow_of_hasRightCalculusOfFractions
    ((IsKFlat Y).ι ⋙ DerivedCategory.Qh)
    ((HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y))
      (ComplexShape.up ℤ)).inverseImage (IsKFlat Y).ι)

/-- The derived pullback `Lf^* : D(O_Y) ⥤ D(O_X)` is an exact functor. -/
@[stacks 06YJ "exactness"]
instance derivedPullback_isTriangulated :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f).IsTriangulated := by
  have := essSurj_mapArrow_isKFlat_Qh Y
  refine Functor.isTriangulated_of_rightExtension
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f)
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison f) (fun {A B} g ↦
      ?_)
  obtain ⟨a, ⟨ea⟩⟩ := Functor.EssSurj.mem_essImage
    (F := ((IsKFlat Y).ι ⋙ DerivedCategory.Qh).mapArrow) (Arrow.mk g)
  obtain ⟨Z, u, v, hT⟩ := distinguished_cocone_triangle ((IsKFlat Y).ι.map a.hom)
  have h₁ : IsKFlat Y (Triangle.mk ((IsKFlat Y).ι.map a.hom) u v).obj₁ := a.left.property
  have h₂ : IsKFlat Y (Triangle.mk ((IsKFlat Y).ι.map a.hom) u v).obj₂ := a.right.property
  exact ⟨Triangle.mk ((IsKFlat Y).ι.map a.hom) u v, hT,
    isIso_derivedPullbackComparison_app_of_isKFlat f _ h₁,
    isIso_derivedPullbackComparison_app_of_isKFlat f _ h₂,
    isIso_derivedPullbackComparison_app_of_isKFlat f _
      (isKFlat_obj₃_of_distTriang Y _ hT h₁ h₂), ⟨ea⟩⟩

end

end DCAG.Cohomology.KFlatDerivedPullback

namespace DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The commutation of the derived pushforward with the shift that corresponds, under the adjunction
`Lf^* ⊣ Rf_*`, to the one of the derived pullback. -/
@[instance_reducible]
def derivedPushforwardCommShift : (derivedPushforward f).CommShift ℤ :=
  (derivedAdjunction f).rightAdjointCommShift ℤ

/-- The derived pushforward `Rf_*` is an exact functor. -/
theorem derivedPushforward_isTriangulated :
    letI := derivedPushforwardCommShift f
    (derivedPushforward f).IsTriangulated :=
  let := derivedPushforwardCommShift f
  let : (derivedAdjunction f).CommShift ℤ := (derivedAdjunction f).commShift_of_leftAdjoint ℤ
  (derivedAdjunction f).isTriangulated_rightAdjoint

end

end DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

end

