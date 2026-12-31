/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/C1764Prereq/RepresentedRightAdjointHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.RepresentedRightAdjointDuality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiModuleAdjunction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InverseImageSliceTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfectCanonical
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QcqsOverAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed

/-!
# The cohomology of the right adjoint of the derived direct image, for schemes

Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated schemes. The right adjoints of the
derived direct images of the schemes and of their algebraic spaces agree. So the cohomology sheaves
of `a(𝒪_Y)` on the algebraic space are the pullbacks of those on the scheme.

## Main definitions

* `AlgebraicGeometry.C1764Prereq.representedDualityStructureSheafIso`,
  `AlgebraicGeometry.C1764Prereq.representedDualityHomologyIso`: the equivalence of `D_QCoh` of the
  scheme with that of its algebraic space, on the structure sheaf and on cohomology sheaves.
* `AlgebraicGeometry.C1764Prereq.homologyRightAdjointStructureSheafIso`: the comparison of the
  cohomology sheaves of `a(𝒪_Y)`.

## References

* [Stacks Project, Tag 0E6E](https://stacks.math.columbia.edu/tag/0E6E)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.C1764Prereq

open Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective
  SheafOfModules.instAbelian

section

attribute [local instance 10000] HasDerivedCategory.standard

/-- The equivalence of `D_QCoh` of a scheme with that of its algebraic space maps the structure
sheaf to the structure sheaf. -/
def representedDualityStructureSheafIso (T : BigFppfOver B S hS) :
    (representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj
        (DCAG.Duality.DerivedPushforward.derivedStructureSheaf
          (representedScheme B S hS T)) ≅
      Space.derivedStructureSheaf B S hS (representedSpace T).1 (representedSpace T).2 := by
  refine ObjectProperty.isoMk _ ?_
  let O₀ := SheafOfModules.unit
    (representedScheme B S hS T).ringCatSheaf
  let e₁ := (representedZariskiDerivedPullbackIso B S hS T).app
    ((DerivedCategory.singleFunctor _ 0).obj O₀)
  let e₂ := ((representedZariskiModulePullback B S hS
    T).mapDerivedCategorySingleFunctor 0).app O₀
  let e₃ := (representedZariskiModulePullbackAssociatedModuleIso
      B S hS T).app O₀ ≪≫
    representedAssociatedModuleObjUnitIso B S hS T (isAlgebraicSpace_yoneda B S hS T)
  exact e₁ ≪≫ e₂ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e₃

end

/-- The equivalence of `D_QCoh` of a scheme with that of its algebraic space maps cohomology sheaves
to their pullbacks to the small étale site. -/
def representedDualityHomologyIso (T : BigFppfOver B S hS)
    (M : DCAG.Duality.quasiCoherentDerivedCategory
      (representedScheme B S hS T)) (i : ℤ) :
    (@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).obj
        ((representedDualityQuasicoherentDerivedEquivalence B S hS T).functor.obj M).obj ≅
      (representedZariskiModulePullback B S hS T).obj
        ((DerivedCategory.homologyFunctor
          (representedScheme B S hS T).Modules i).obj M.obj) := by
  letI := HasDerivedCategory.standard
    (representedScheme B S hS T).Modules
  letI := HasDerivedCategory.standard (SheafOfModules
    (DCAG.SheafOfModules.Tensor.ringSheaf
      (Space.smallEtaleRingedSite B S hS (representedSpace T).1 (representedSpace T).2).O))
  let C := (representedScheme B S hS T).Modules
  let N := (DCAG.Injectives.grothendieckModelEquiv C).inverse.obj M.obj
  let e₀ : (DerivedCategory.homologyFunctor C i).obj N ≅
      (@DerivedCategory.homologyFunctor C _ _
        (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian C) i).obj M.obj :=
    ((DCAG.DerivedModel.grothendieckModelEquivHomologyIso C i).app N).symm ≪≫
      (@DerivedCategory.homologyFunctor C _ _
        (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian C) i).mapIso
        ((DCAG.Injectives.grothendieckModelEquiv C).counitIso.app M.obj)
  exact (representedZariskiDerivedPullbackHomologyIso B S hS T i).app N ≪≫
    (representedZariskiModulePullback B S hS T).mapIso e₀

/-- Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated schemes and `a` the right adjoint
of `Rf_*` on `D_QCoh`. The cohomology sheaves of `a(𝒪_Y)` on the algebraic space `X` are the
pullbacks of those on the scheme `X`. -/
def homologyRightAdjointStructureSheafIso {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    (hXqc : IsQuasiCompactSpace B S hS (yoneda.obj T'))
    (hXqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj T'))
    (hYqc : IsQuasiCompactSpace B S hS (yoneda.obj T))
    (hYqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj T)) (i : ℤ) :
    haveI : CompactSpace (B.inclusion.obj T'.left) :=
      compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hXqc
    haveI : QuasiSeparatedSpace (B.inclusion.obj T'.left) :=
      (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T').1 hXqs
    haveI : CompactSpace (B.inclusion.obj T.left) :=
      compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hYqc
    haveI : QuasiSeparatedSpace (B.inclusion.obj T.left) :=
      (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T).1 hYqs
    haveI :=
      DCAG.Duality.DerivedPushforward.isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_qcqs
        (B.inclusion.map g.left)
    (@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).obj
        ((Space.quasicoherentDerivedRightAdjoint (representedSpaceMap B S hS g) hXqc hXqs
            hYqs).obj
          (Space.derivedStructureSheaf B S hS (representedSpace T).1 (representedSpace T).2)).obj ≅
      (representedZariskiModulePullback B S hS T').obj
        ((DerivedCategory.homologyFunctor
          (representedScheme B S hS T').Modules i).obj
          ((DCAG.Duality.DerivedPushforward.qcqsRestrictedDerivedPushforward
            (B.inclusion.map g.left)).rightAdjoint.obj
            (DCAG.Duality.DerivedPushforward.derivedStructureSheaf
              (representedScheme B S hS T))).obj) := by
  haveI : CompactSpace (B.inclusion.obj T'.left) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hXqc
  haveI : QuasiSeparatedSpace (B.inclusion.obj T'.left) :=
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T').1 hXqs
  haveI : CompactSpace (B.inclusion.obj T.left) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hYqc
  haveI : QuasiSeparatedSpace (B.inclusion.obj T.left) :=
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T).1 hYqs
  haveI := DCAG.Duality.DerivedPushforward.isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_qcqs
    (B.inclusion.map g.left)
  let e := (Space.quasicoherentDerivedRightAdjoint (representedSpaceMap B S hS g) hXqc hXqs
      hYqs).mapIso (representedDualityStructureSheafIso T).symm ≪≫
    ((Space.representedRightAdjointIso g hXqc hXqs hYqc hYqs).app
      (DCAG.Duality.DerivedPushforward.derivedStructureSheaf
        (representedScheme B S hS T))).symm
  exact (@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) i).mapIso
      ((ObjectProperty.ι _).mapIso e) ≪≫
    representedDualityHomologyIso T' _ i

end AlgebraicGeometry.C1764Prereq

end
