/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowDescent.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/BoundedBelowEquivalence.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/CohomologicalDescent/UnboundedEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on the derived
pullback of three files; one isomorphism with the functor of the exact pullback; docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfRingedTopoi
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackExactness
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.RestrictScalars
import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
import Preliminaries.Tags.StacksAttribute

/-!
# The derived pullback along a flat morphism of ringed topoi

Let `f : (Sh(C), O_X) ⟶ (Sh(D), O_Y)` be a morphism of ringed topoi whose pullback `f^*` of modules
is exact; every flat morphism is one.  Then `Lf^*` is the functor that `f^*` induces on the derived
categories, and it keeps the bounds on the cohomology.  So `Rf_*` keeps lower bounds.  If `K` is
bounded below and `Lf^* Rf_* H^q(K) ⟶ H^q(K)` is an isomorphism for every `q`, then
`Lf^* Rf_* K ⟶ K` is an isomorphism.

## Main definitions

* `DCAG.Cohomology.CohomologicalDescent.derivedPullbackNatIso`: `Lf^*` is induced by `f^*`.
* `DCAG.Cohomology.CohomologicalDescent.derivedPullbackSingleFunctorObjIso`: `Lf^* M = f^* M` for a
  module `M`.
* `DCAG.Cohomology.CohomologicalDescent.derivedPullbackCompHomologyFunctorIso`:
  `H^q(Lf^* K) = f^* H^q(K)`.

## Main results

* `DCAG.Cohomology.CohomologicalDescent.isIso_derivedCounit_app_of_isIso_homology`: the statement on
  the counit.

## References

* [Stacks Project, Tag 0D7S](https://stacks.math.columbia.edu/tag/0D7S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace DCAG.Cohomology.CohomologicalDescent

universe w

attribute [local instance] HasDerivedCategory.standard

variable {X Y : RingedTopos.{w, w, w}} [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}] (f : RingedToposSiteHom X Y)

section Exact

variable [PreservesFiniteLimits f.pullbackTopos] [PreservesFiniteColimits f.pullbackTopos]
  [(pullbackOnHomotopy f).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ))]

/-- If `f^*` is exact, then `Lf^* K ⟶ f^* K` is an isomorphism for every complex `K`. -/
theorem isIso_derivedPullbackComparison : IsIso (derivedPullbackComparison f) :=
  Functor.isIso_of_isLeftDerivedFunctor_of_inverts (derivedPullback f)
    (derivedPullbackComparison f)
    (Functor.isInvertedBy_mapHomotopyCategory_comp_Qh
      f.pullbackTopos)

/-- If `f^*` is exact, then `Lf^*` is the functor that `f^*` induces on the derived categories. -/
def derivedPullbackNatIso : derivedPullback f ≅ f.pullbackTopos.mapDerivedCategory :=
  haveI : f.pullbackTopos.mapDerivedCategory.IsLeftDerivedFunctor
      f.pullbackTopos.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ f.pullbackTopos.mapDerivedCategoryFactorsh
  Functor.leftDerivedNatIso (derivedPullback f) f.pullbackTopos.mapDerivedCategory
    (derivedPullbackComparison f) f.pullbackTopos.mapDerivedCategoryFactorsh.hom
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringSheaf Y.O)) (ComplexShape.up ℤ))
    (Iso.refl _)

/-- If `f^*` is exact, then `Lf^*` of a module in degree zero is `f^*` of it in degree zero. -/
def derivedPullbackSingleFunctorObjIso (M : SheafOfModules.{w} (ringSheaf Y.O)) :
    (derivedPullback f).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringSheaf Y.O)) 0).obj M) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringSheaf X.O)) 0).obj
        (f.pullbackTopos.obj M) :=
  (derivedPullbackNatIso f).app _ ≪≫ (f.pullbackTopos.mapDerivedCategorySingleFunctor 0).app M

/-- If `f^*` is exact, then `H^q(Lf^* K) = f^* H^q(K)`, naturally in `K`. -/
def derivedPullbackCompHomologyFunctorIso (q : ℤ) :
    derivedPullback f ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringSheaf X.O)) q ≅
      DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringSheaf Y.O)) q ⋙ f.pullbackTopos :=
  Functor.isoWhiskerRight (derivedPullbackNatIso f) _ ≪≫
    DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso f.pullbackTopos q

/-- If `f^*` is exact and the cohomology of `K` is zero below degree `n`, then so is that of
`Lf^* K`. -/
theorem isGE_derivedPullback_obj (K : DerivedCategory (SheafOfModules.{w} (ringSheaf Y.O))) (n : ℤ)
    (hK : K.IsGE n) : ((derivedPullback f).obj K).IsGE n :=
  (DerivedCategory.isGE_iff _ n).2 fun i hi ↦
    (f.pullbackTopos.map_isZero (DerivedCategory.isZero_of_isGE K n i hi)).of_iso
      ((derivedPullbackCompHomologyFunctorIso f i).app K)

/-- If `f^*` is exact and the cohomology of `K` is zero above degree `n`, then so is that of
`Lf^* K`. -/
theorem isLE_derivedPullback_obj (K : DerivedCategory (SheafOfModules.{w} (ringSheaf Y.O))) (n : ℤ)
    (hK : K.IsLE n) : ((derivedPullback f).obj K).IsLE n :=
  (DerivedCategory.isLE_iff _ n).2 fun i hi ↦
    (f.pullbackTopos.map_isZero (DerivedCategory.isZero_of_isLE K n i hi)).of_iso
      ((derivedPullbackCompHomologyFunctorIso f i).app K)

/-- If `f^*` is exact, then `Lf^*` is a triangulated functor. -/
theorem isTriangulated_derivedPullback : (derivedPullback f).IsTriangulated :=
  DCAG.Sheaves.RingedToposDerivedPullback.derivedPullback_isTriangulated f
    (DCAG.Sheaves.RingedToposDerivedPullback.pullbackInvertsQuasiIso_isKFlat_of_exact f)

/-- If `f^*` is exact and the cohomology of `K` is zero below degree `n`, then so is that of
`Rf_* K`. -/
theorem isGE_derivedPushforward_obj
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (K : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O)))
    (n : ℤ) (hK : K.IsGE n) : ((derivedPushforward f).obj K).IsGE n :=
  have := isTriangulated_derivedPullback f
  DCAG.Sheaves.RingedToposDerivedPullback.isGE_derivedPushforward_obj_of_adjunction f
    (derivedPullbackPushforwardAdjunctionOfExact f)
    (fun L m hL ↦ isLE_derivedPullback_obj f L m hL) K n hK

/-- If `f^*` is exact, then the adjunction `Lf^* ⊣ Rf_*` is one of triangulated functors, for the
shifts of `Rf_*` that come from those of `Lf^*`. -/
theorem exists_isTriangulated_adjunction
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :
    ∃ (_ : (derivedPushforward f).CommShift ℤ),
      (derivedPullbackPushforwardAdjunctionOfExact f).IsTriangulated := by
  have := isTriangulated_derivedPullback f
  let adj := derivedPullbackPushforwardAdjunctionOfExact f
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  exact ⟨inferInstance, Adjunction.IsTriangulated.mk' adj⟩

end Exact

/-- **Tag 0D7S**, for the counit. Let `f` be a flat morphism of ringed topoi and `K` an object of
`D(O_X)` that is bounded below. If the counit `Lf^* Rf_* H^q(K) ⟶ H^q(K)` is an isomorphism for
every `q`, then `Lf^* Rf_* K ⟶ K` is an isomorphism. -/
@[stacks 0D7S]
theorem isIso_derivedCounit_app_of_isIso_homology
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (hmos : f.u.IsMorphismOfSites Y.J X.J)
    (hf : SheafOfModules.IsFlatMapULift.{w, w, w}
      (DCAG.PullbackFactorization.auxHomH f).fSharp) :
    letI := f.pullbackTopos_preservesFiniteLimits hmos hf
    letI := f.pullbackTopos_preservesFiniteColimits
    letI := pullbackOnHomotopy_hasLeftDerivedFunctor_of_exact f
    ∀ (K : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))),
      DerivedCategory.TStructure.t.plus K →
      (∀ q : ℤ, IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).counit.app
        ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringSheaf X.O)) 0).obj
          ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringSheaf X.O)) q).obj K)))) →
      IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).counit.app K) := by
  let := f.pullbackTopos_preservesFiniteLimits hmos hf
  let := f.pullbackTopos_preservesFiniteColimits
  let := pullbackOnHomotopy_hasLeftDerivedFunctor_of_exact f
  intro K ⟨a, hGE⟩ hH
  have := isTriangulated_derivedPullback f
  obtain ⟨_, _⟩ := exists_isTriangulated_adjunction f
  exact NatTrans.isIso_app_of_isGE (derivedPullbackPushforwardAdjunctionOfExact f).counit
    (fun L m h ↦ isGE_derivedPullback_obj f _ m (isGE_derivedPushforward_obj f L m h))
    (fun _ _ h ↦ h) K a hGE hH

end DCAG.Cohomology.CohomologicalDescent

end
