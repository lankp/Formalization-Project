/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageDuality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedStructureSheaf
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic

/-!
# The twisted inverse image of a dualizing complex

Let $g \colon X \to Y$ be a morphism of Noetherian schemes and let $g^\times$ be the right adjoint
of $\mathbf{R}g_*$ on complexes with quasi-coherent cohomology.  For a dualizing complex $\omega$ on
$Y$, [Stacks, Tag 0AU2] at $M = \mathcal{O}_Y$ is an isomorphism
$g^\times\mathcal{O}_Y \cong \mathbf{R}\mathcal{H}om(\mathbf{L}g^*\omega, g^\times\omega)$.
Hence $\mathbf{R}\mathcal{H}om(E \otimes^{\mathbf{L}} \mathbf{L}g^*\omega, g^\times\omega)$ is the
relative dual $\mathbf{R}\mathcal{H}om(E, g^\times\mathcal{O}_Y)$ of $E$.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.twistedInverseImageQcObjIso`: the comparison of
  `AlgebraicGeometry.Scheme.Hom.twistedInverseImageQc` with the functor of AxiomMath's duality
  formula.
* `AlgebraicGeometry.Scheme.Hom.twistedStructureSheafIsoDual`: the isomorphism
  $g^\times\mathcal{O}_Y \cong \mathbf{R}\mathcal{H}om(\mathbf{L}g^*\omega, g^\times\omega)$.
* `AlgebraicGeometry.Scheme.Hom.dualTensorPullbackIso`: the isomorphism
  $\mathbf{R}\mathcal{H}om(E \otimes^{\mathbf{L}} \mathbf{L}g^*\omega, g^\times\omega) \cong
  \mathbf{R}\mathcal{H}om(E, g^\times\mathcal{O}_Y)$.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 08DJ, 0A9E, 0AU2.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite DCAG.Duality
open AlgebraicGeometry.Scheme.Modules DCAG.DerivedModel
open DCAG.Duality.TwistedInverseImageDuality (rightAdjointStd qcoh plusCoh dualityIso)

universe u

namespace AlgebraicGeometry.Scheme

section SmallModel

attribute [local instance] Scheme.Modules.hasDerivedCategory

/-- The functor $g^\times$ on complexes with quasi-coherent cohomology sends isomorphic complexes
to isomorphic complexes, the isomorphism being one of the underlying complexes. -/
def Hom.twistedInverseImageMapIso {X Y : Scheme.{u}} (g : X ⟶ Y) [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    {M N : quasiCoherentDerivedCategory Y} (e : M.obj ≅ N.obj) :
    ((twistedInverseImage g (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).obj M).obj ≅
      ((twistedInverseImage g (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).obj N).obj :=
  (ObjectProperty.ι _).mapIso ((twistedInverseImage g
    (isQuasicoherent_homology_derivedPushforward_of_qcqs g)).mapIso (ObjectProperty.isoMk _ e))

end SmallModel

attribute [local instance 10000] HasDerivedCategory.standard

/-- A dualizing complex has quasi-coherent cohomology. -/
theorem derivedQuasiCoherent_of_isDualizingComplex {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {ω : DerivedCategory Y.Modules} (hω : IsDualizingComplex ω) : derivedQuasiCoherent Y ω :=
  (TwistedInverseImageDuality.qcoh_iff_isDQCoh ω).1
    (TwistedInverseImageDuality.qcoh_of_isDualizingComplex hω)

/-- The structure sheaf of a Noetherian scheme is a complex which is bounded below with coherent
cohomology. -/
theorem plusCoh_structureSheafQc (Y : Scheme.{u}) [AlgebraicGeometry.IsNoetherian Y] :
    plusCoh Y Y.structureSheafQc.obj :=
  ⟨DerivedCategoryB.isBoundedBelow_singleFunctor_zero_obj _,
    TorFormula.isCoherent_homology_singleFunctor_obj Y _
      (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _)⟩

namespace Hom

variable {X Y : Scheme.{u}} (g : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y]

/-- The functor $g^\times$ is the twisted inverse image of AxiomMath's duality formula
([Stacks, Tag 0AU2]), which is read through another comparison of the two models of the derived
category. -/
def twistedInverseImageQcObjIso (K : quasiCoherentDerivedCategory Y) :
    (g.twistedInverseImageQc.obj K).obj ≅ (rightAdjointStd g).obj
      ⟨K.obj, (TwistedInverseImageDuality.qcoh_iff_isDQCoh K.obj).2 K.property⟩ :=
  ((schemeModulesComparisonFunctorIso X).isoInverseOfIsoFunctor.app _).symm ≪≫
    (schemeModulesComparison X).inverse.mapIso
      (g.twistedInverseImageMapIso ((schemeModulesComparisonFunctorIso Y).symm.app K.obj))

variable [AlgebraicGeometry.IsNoetherian Y] {ω : DerivedCategory Y.Modules}
  (hω : IsDualizingComplex ω)

/-- The complex $g^\times\omega$ of a dualizing complex $\omega$ on $Y$. -/
def twistedDualizingComplex : DerivedCategory X.Modules :=
  (g.twistedInverseImageQc.obj ⟨ω, derivedQuasiCoherent_of_isDualizingComplex hω⟩).obj

/-- **[Stacks, Tag 0AU2] for the structure sheaf**: for a dualizing complex $\omega$ on $Y$, the
complex $g^\times\mathcal{O}_Y$ is isomorphic to
$\mathbf{R}\mathcal{H}om(\mathbf{L}g^*\omega, g^\times\omega)$. -/
def twistedStructureSheafIsoDual :
    g.twistedStructureSheaf.obj ≅ ((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj
      (op ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        g.toLRSHom.toShHom).obj ω))).obj (g.twistedDualizingComplex hω) :=
  let H := RingedSite.derivedSheafHomBifunctor (DCAG.SheafOfModules.ringedSite X.sheaf)
  let L := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g.toLRSHom.toShHom
  g.twistedInverseImageQcObjIso _ ≪≫
    (dualityIso g hω).app ⟨Y.structureSheafQc.obj, Y.plusCoh_structureSheafQc⟩ ≪≫
    (H.mapIso (L.mapIso (RingedSite.derivedStructureSheafHomIso
      (DCAG.SheafOfModules.ringedSite Y.sheaf) ω)).op).symm.app _ ≪≫
    (H.obj _).mapIso (g.twistedInverseImageQcObjIso
      ⟨ω, derivedQuasiCoherent_of_isDualizingComplex hω⟩).symm

/-- For a dualizing complex $\omega$ on $Y$, the complex
$\mathbf{R}\mathcal{H}om(E \otimes^{\mathbf{L}} \mathbf{L}g^*\omega, g^\times\omega)$ is isomorphic
to $\mathbf{R}\mathcal{H}om(E, g^\times\mathcal{O}_Y)$ ([Stacks, Tags 08DJ, 0AU2]). -/
def dualTensorPullbackIso (E : DerivedCategory X.Modules) :
    ((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj
      (op (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        X.toRingedSpace.sheaf).obj E).obj
          ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
            g.toLRSHom.toShHom).obj ω)))).obj (g.twistedDualizingComplex hω) ≅
      g.relativeDual E :=
  let H := RingedSite.derivedSheafHomBifunctor (DCAG.SheafOfModules.ringedSite X.sheaf)
  (H.mapIso (((ProjectionFormulaLocallySmall.standardTensorIso X).app E).app _).symm.op).app _ ≪≫
    (RingedSite.derivedCurryIso (DCAG.SheafOfModules.ringedSite X.sheaf) E _ _).symm ≪≫
    (H.obj _).mapIso (g.twistedStructureSheafIsoDual hω).symm

end Hom

end AlgebraicGeometry.Scheme
