/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/BoundedAbovePreservation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the statements on the
pull-back; docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion


/-!
# The derived pull-back preserves upper bounds of the cohomology

Let `f : X ⟶ Y` be a morphism of ringed sites and `E` an object of `D(O_Y)` with `H^i(E) = 0` for
`i > n`. Then `H^i(Lf^* E) = 0` for `i > n`, because `E` is represented by a complex of flat modules
with terms in the degrees `≤ n`.

## Main results

* `DCAG.Cohomology.DerivedPullbackOnRingedTopoi.isLE_derivedPullback_obj_of_isMorphismOfSites`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction DCAG.Sheaves.DerivedPullback.KFlatPullback
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe w

namespace DCAG.Cohomology.DerivedPullbackOnRingedTopoi

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedTopos.{w, w, w}} [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposSiteHom X Y) [(pullbackOnHomotopy f).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (_root_.SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ))]

/-- If `Lf^* K ⟶ f^* K` is an isomorphism, then `f^* K` represents the derived pull-back of `K`. -/
noncomputable def derivedPullbackObjIsoOfIsIsoComparison
    (K : CochainComplex (_root_.SheafOfModules.{w} (ringSheaf Y.O)) ℤ)
    (hK : IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))) :
    (derivedPullback f).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj ((pullbackComplex f).obj K) :=
  (derivedPullback f).mapIso ((DerivedCategory.quotientCompQhIso _).app K).symm ≪≫
    asIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) ≪≫
    DerivedCategory.Qh.mapIso
      ((f.pullbackTopos.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K) ≪≫
    (DerivedCategory.quotientCompQhIso _).app ((pullbackComplex f).obj K)

/-- If `H^i(E) = 0` for `i > n`, then `H^i(Lf^* E) = 0` for `i > n`. -/
theorem isLE_derivedPullback_obj_of_isMorphismOfSites (hmos : f.u.IsMorphismOfSites Y.J X.J)
    (E : DerivedCategory (_root_.SheafOfModules.{w} (ringSheaf Y.O))) (n : ℤ) (hE : E.IsLE n) :
    ((derivedPullback f).obj E).IsLE n := by
  obtain ⟨K, hK, _, ⟨e⟩⟩ := DCAG.SheafOfModules.DerivedTensorProduct.exists_flat_isStrictlyLE
    (X := Y.toRingedSite) E n
  have : ((pullbackComplex f).obj K).IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff _ _).2
    fun i hi ↦ Functor.map_isZero f.pullbackTopos (K.isZero_of_isStrictlyLE n i hi)
  exact DerivedCategory.TStructure.t.isLE_of_iso ((derivedPullbackObjIsoOfIsIsoComparison f K
    (isIso_derivedPullbackComparison_app_boundedAbove f hmos K ⟨n, inferInstance⟩ hK)).symm ≪≫
      (derivedPullback f).mapIso e) n

end DCAG.Cohomology.DerivedPullbackOnRingedTopoi

end
