/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaLocalStrictlyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityAlongDerivedPullback
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaLocalizationOnTheBase
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaStrictlyPerfect
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# The projection formula for perfect complexes

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. If `K` in `D(O_Y)` is perfect, then
`Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for every `E` in `D(O_X)`. The statement is
local on `Y`, and it holds for strictly perfect complexes.

## Main results

* `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_of_locallyStrictlyPerfect`:
  the statement for an object that is given by strictly perfect complexes on an open cover.
* `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_of_isPerfect`: the statement
  for perfect objects.

## References

* [Stacks Project, Tag 0B54](https://stacks.math.columbia.edu/tag/0B54)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction StrictlyPerfect
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedBaseChange
open DCAG.Cohomology.ProjectionFormulaPerfect
open DCAG.DerivedTensor.RingedSite

universe u

namespace DCAG.Cohomology.DerivedProjectionFormula

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] structureSheafRing
  StrictlyPerfect.structureSheafOfRings CategoryTheory.sheafCompose
attribute [local instance_reducible] AlgebraicGeometry.SheafedSpace.sheaf
attribute [local instance] StrictlyPerfect.preservesFiniteLimits_restrictModules
  StrictlyPerfect.preservesFiniteColimits_restrictModules

/-- Let `U i` be an open cover of `Y` such that the restriction of `K` to each `U i` is isomorphic
to a strictly perfect complex. Then `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for every
`E` in `D(O_X)`. -/
@[sga "6 IV 2.11.1" "more general"]
theorem isIso_projectionFormulaMap_of_locallyStrictlyPerfect
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    {ι : Type*} (U : ι → Opens Y.carrier) (hU : iSup U = ⊤)
    (hK : ∀ i, ∃ P : CochainComplex (OXMod.{u, u} (Y.restrict (U i).isOpenEmbedding)) ℤ,
      IsStrictlyPerfect P ∧
        Nonempty ((derivedPullback (Y.ofRestrict (U i).isOpenEmbedding)).obj K ≅
          DerivedCategory.Q.obj P)) :
    IsIso (projectionFormulaMap f E K) := by
  refine DCAG.Cohomology.isIso_of_isIso_derivedPullback_ofRestrict U hU _ fun i ↦ ?_
  obtain ⟨P, hP, ⟨e⟩⟩ := hK i
  let := DCAG.AssociatedSheaf.hasModuleSheafify.{u, u}
    (Y.restrict (U i).isOpenEmbedding)
  let := DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u}
    (Y.restrict (U i).isOpenEmbedding)
  let := DCAG.AssociatedSheaf.hasModuleSheafify.{u, u}
    (Limits.pullback f (Y.ofRestrict (U i).isOpenEmbedding))
  let := DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u}
    (Limits.pullback f (Y.ofRestrict (U i).isOpenEmbedding))
  have hsq : IsPullback (Limits.pullback.fst f (Y.ofRestrict (U i).isOpenEmbedding))
      (Limits.pullback.snd f (Y.ofRestrict (U i).isOpenEmbedding)) f
      (Y.ofRestrict (U i).isOpenEmbedding) :=
    IsPullback.of_hasPullback _ _
  exact isIso_derivedPullback_map_projectionFormulaMap _ _ f _ hsq.w E K
    (isIso_derivedBaseChangeMap_of_isOpenImmersions _ _ _ _ hsq E)
    (isIso_derivedBaseChangeMap_of_isOpenImmersions _ _ _ _ hsq _)
    (isIso_projectionFormulaMap_of_iso_right _ _ e.symm
      (isIso_projectionFormulaMap_of_isStrictlyPerfect _ _ P hP))

/-! ### The projection formula -/

/-- The derived pullback along the inclusion of an open subspace `U` of `Y` is isomorphic to the
functor induced on derived categories by the restriction functor
`AlgebraicGeometry.RingedSpace.restrictModules Y U`. -/
def derivedPullbackRestrictModulesIso (Y : RingedSpace.{u, u}) (U : Opens Y.carrier) :
    derivedPullback (Y.ofRestrict U.isOpenEmbedding) ≅
      (AlgebraicGeometry.RingedSpace.restrictModules Y U).mapDerivedCategory :=
  DerivedOpenImmersion.derivedPullbackModuleRestrictionIso Y U

/-- Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. If `K` in `D(O_Y)` is perfect,
then `Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism for every `E` in `D(O_X)`. See
[Stacks, Tag 0B54]. -/
@[sga "6 IV 2.11.1" "more general"]
theorem isIso_projectionFormulaMap_of_isPerfect
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y) K) :
    IsIso (projectionFormulaMap f E K) := by
  obtain ⟨A, hA, ⟨e⟩⟩ := hK
  refine isIso_projectionFormulaMap_of_iso_right f E e ?_
  obtain ⟨I, U, hU, hlocal⟩ := hA
  refine isIso_projectionFormulaMap_of_locallyStrictlyPerfect f E _ U hU fun i ↦ ?_
  obtain ⟨P, hP, q, hq⟩ := hlocal i
  have : QuasiIso q := hq
  exact ⟨P, hP, ⟨(derivedPullbackRestrictModulesIso Y (U i)).app (DerivedCategory.Q.obj A) ≪≫
    (AlgebraicGeometry.RingedSpace.restrictModules Y (U i)).mapDerivedCategoryFactors.app A ≪≫
      (asIso (DerivedCategory.Q.map q)).symm⟩⟩

end DCAG.Cohomology.DerivedProjectionFormula

end
