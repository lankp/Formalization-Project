/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackOfRingedTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; exactness by a general statement;
docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdjunctionForRingedTopoi
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatTransport
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.DerivedCategories.HomotopyCategory.LeftDerivedTriangulated
public import Preliminaries.DerivedCategories.LeftDerivedCounitCommShift
public import Preliminaries.ModulesOnSites.Sheaf.FlatCoproduct
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
import Preliminaries.Tags.StacksAttribute

/-!
# The derived pull-back along a morphism of ringed sites

Let `f : X ⟶ Y` be a morphism of ringed sites. If `f^*` sends quasi-isomorphisms between K-flat
complexes of flat modules to isomorphisms in `D(O_X)`, then `Lf^*` is computed on these complexes,
and it is exact.

## Main results

* `DCAG.Sheaves.RingedToposDerivedPullback.isKFlat_mappingCone`: K-flat complexes of flat modules
  are closed under mapping cones.
* `DCAG.Sheaves.RingedToposDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat_of_flat`:
  `Lf^* K = f^* K` for a K-flat complex `K` of flat modules.
* `DCAG.Sheaves.RingedToposDerivedPullback.derivedPullback_isTriangulated`: the functor `Lf^*` is
  exact.
* `DCAG.Sheaves.RingedToposDerivedPullback.isGE_derivedPushforward_obj_of_adjunction`: the functor
  `Rf_*` preserves lower bounds of the cohomology.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)
open HomotopyCategory (quotient)

universe v u w

namespace DCAG.Sheaves.RingedToposDerivedPullback

attribute [local instance] HasDerivedCategory.standard

/-- The mapping cone of a morphism of K-flat complexes of flat modules is a K-flat complex of flat
modules. -/
theorem isKFlat_mappingCone {Y : RingedTopos.{v, u, w}} [HasSheafify Y.J AddCommGrpCat.{w}]
    [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {K L : CochainComplex (SheafOfModules.{w} (ringSheaf Y.O)) ℤ} (φ : K ⟶ L)
    (h₁ : IsKFlat (Y := Y) ((quotient _ (ComplexShape.up ℤ)).obj K))
    (h₂ : IsKFlat (Y := Y) ((quotient _ (ComplexShape.up ℤ)).obj L)) :
    IsKFlat (Y := Y) ((quotient _ (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone φ)) := by
  refine ⟨CochainComplex.KFlatBifunctor.kFlat_obj₃_of_distTriang _ _ _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ) h₁.1 h₂.1, fun i ↦ ?_⟩
  have := HomologicalComplex.HasHomotopyCofiber.hasBinaryBiproduct φ i (i + 1) rfl
  exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso Y.O
    (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl).symm
    (DCAG.SheafOfModules.FlatCoproduct.isFlat_biprod_ofSize Y.O _ _ (h₁.2 (i + 1)) (h₂.2 i))

variable {X Y : RingedTopos.{w, w, w}} [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}] (f : RingedToposSiteHom X Y)

/-- If `f^*` is exact, then it sends quasi-isomorphisms to isomorphisms in `D(O_X)`. -/
theorem pullbackInvertsQuasiIso_isKFlat_of_exact [PreservesFiniteLimits f.pullbackTopos]
    [PreservesFiniteColimits f.pullbackTopos] : PullbackInvertsQuasiIso f (IsKFlat (Y := Y)) :=
  fun s hs _ _ ↦ pullbackInvertsQuasiIso_top f s hs trivial trivial

variable [(pullbackOnHomotopy f).HasLeftDerivedFunctor
  (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ))]

/-- The functor `Lf^*` commutes with the shifts. -/
@[stacks 06YY "compatibility with shifts"]
noncomputable instance instCommShiftDerivedPullback : (derivedPullback f).CommShift ℤ :=
  DCAG.PseudoCoherence.leftDerivedCommShift (derivedPullback f) (derivedPullbackComparison f)
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ)) ℤ

/-- The morphism `Lf^* ⟶ f^*` commutes with the shifts. -/
instance derivedPullbackComparisonCommShift : NatTrans.CommShift (derivedPullbackComparison f) ℤ :=
  Functor.IsLeftDerivedFunctor.natTrans_commShift (derivedPullback f) (derivedPullbackComparison f)
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ)) ℤ

variable (hinv : PullbackInvertsQuasiIso f (IsKFlat (Y := Y)))
include hinv

/-- Let `f^*` send quasi-isomorphisms between K-flat complexes of flat modules to isomorphisms, and
let `K` be such a complex. Then `Lf^* K ⟶ f^* K` is an isomorphism. -/
theorem isIso_derivedPullbackComparison_app_of_kFlat_of_flat
    (K : CochainComplex (SheafOfModules.{w} (ringSheaf Y.O)) ℤ)
    (hK : CochainComplex.KFlatBifunctor.KFlat (sheafTensor.{w, w, w, w, w} Y.O) K)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{w, w, w, w} (O := Y.O) (K.X i)) :
    IsIso ((derivedPullbackComparison f).app ((quotient _ (ComplexShape.up ℤ)).obj K)) :=
  LeftDerivedByResolutions.isIso_app_of_resolutions
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ))
      (IsKFlat (Y := Y))
    hasResolutions_isKFlat (pullbackOnHomotopy f) hinv DerivedCategory.Qh (derivedPullback f)
    (derivedPullbackComparison f) _ ⟨hK, hflat⟩

/-- Let `f^*` send quasi-isomorphisms between K-flat complexes of flat modules to isomorphisms, and
let `K` be a bounded above complex of flat modules. Then `Lf^* K ⟶ f^* K` is an isomorphism. -/
theorem isIso_derivedPullbackComparison_app_of_boundedAbove_of_flat
    (K : CochainComplex (SheafOfModules.{w} (ringSheaf Y.O)) ℤ) (hbound : ∃ n : ℤ, K.IsStrictlyLE n)
    (hflat : ∀ i : ℤ, SheafOfModules.IsFlat.{w, w, w, w} (O := Y.O) (K.X i)) :
    IsIso ((derivedPullbackComparison f).app ((quotient _ (ComplexShape.up ℤ)).obj K)) :=
  isIso_derivedPullbackComparison_app_of_kFlat_of_flat f hinv K
    (DCAG.SheafOfModules.kFlat_of_boundedAbove_of_flat Y.O K hbound hflat) hflat

/-- The functor `Lf^*` is exact if `f^*` sends quasi-isomorphisms between K-flat complexes of flat
modules to isomorphisms. -/
theorem derivedPullback_isTriangulated : (derivedPullback f).IsTriangulated :=
  DerivedCategory.isTriangulated_of_resolutions (IsKFlat (Y := Y)) hasResolutions_isKFlat
    isKFlat_mappingCone _ (derivedPullbackComparison f) fun M hM ↦
      isIso_derivedPullbackComparison_app_of_kFlat_of_flat f hinv M.as hM.1 hM.2

omit hinv in
/-- Let `Rf_*` be right adjoint to `Lf^*`. If `Lf^*` preserves upper bounds of the cohomology, then
`Rf_*` preserves lower bounds. -/
theorem isGE_derivedPushforward_obj_of_adjunction [(derivedPullback f).IsTriangulated]
    (adj : derivedPullback f ⊣ derivedPushforward f)
    (hLE : ∀ (L : DerivedCategory (SheafOfModules.{w} (ringSheaf Y.O))) (m : ℤ), L.IsLE m →
      ((derivedPullback f).obj L).IsLE m)
    (K : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))) (n : ℤ) (hK : K.IsGE n) :
    ((derivedPushforward f).obj K).IsGE n := by
  change DerivedCategory.TStructure.t.IsGE ((derivedPushforward f).obj K) n
  rw [DerivedCategory.TStructure.t.isGE_iff_orthogonal (n - 1) n (by lia)]
  intro L g hL
  have := hLE L (n - 1) hL
  refine (adj.homEquiv L K).symm.injective ((DerivedCategory.TStructure.t.zero
    ((adj.homEquiv L K).symm g) (n - 1) n (by lia)).trans ?_)
  rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]

end DCAG.Sheaves.RingedToposDerivedPullback

end
