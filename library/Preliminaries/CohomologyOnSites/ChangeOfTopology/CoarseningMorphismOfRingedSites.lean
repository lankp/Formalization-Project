/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/
CoarseningMorphismOfRingedSites.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningDerivedEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on the morphism of
ringed sites of two files; docstrings.
-/
module

public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.WeakSerreAcrossTopologies
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdjunctionForRingedTopoi
public import Preliminaries.ModulesOnSites.CoarserTopology
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackExactness
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.SitesAndSheaves.PushforwardFullyFaithful

/-!
# The morphism of ringed sites to a coarser topology

Let `(C, J, O)` be a ringed site and `J' ≤ J` a coarser topology on `C`. Then `O` is a sheaf for
`J'`, and the identity of `C` defines a morphism of ringed sites `ε : (C, J, O) ⟶ (C, J', O)`. Its
direct image `ε_*` reads a sheaf of modules for `J` as one for `J'`, its inverse image `ε^*` is the
sheafification for `J`, and it is flat.

## Main definitions

* `AlgebraicGeometry.RingedSite.coarseningHom`: the morphism `ε`.
* `AlgebraicGeometry.RingedSite.pushforwardToposCoarseningHomIso`,
  `AlgebraicGeometry.RingedSite.pullbackToposCoarseningHomIso`: its direct and inverse image.

## Main results

* `AlgebraicGeometry.RingedSite.isFlatMapULift_fSharp_auxHomH_coarseningHom`: `ε` is flat.

## References

* [Stacks Project, Tag 07A8](https://stacks.math.columbia.edu/tag/07A8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance] reflectsLimits_of_reflectsIsomorphisms in
/-- The identity functor is a morphism of sites from a topology to a coarser one. -/
theorem CategoryTheory.Functor.isMorphismOfSites_id_of_le {C : Type u} [SmallCategory C]
    (J J' : GrothendieckTopology C) (h : J' ≤ J) : (𝟭 C).IsMorphismOfSites J' J := by
  have := Functor.isContinuous_id_of_le J' J h
  rw [Functor.isMorphismOfSites_iff_preservesFiniteLimits]
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits (𝟭 C) (Type u) J' J

namespace AlgebraicGeometry.RingedSite

attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
  AlgebraicGeometry.SheafOfModules.isRightAdjoint_sheafPushforwardContinuous_commRingCat

variable (S : RingedSite.{u, u, u}) {J' : GrothendieckTopology S.C} (h : J' ≤ S.J)

/-- The morphism of ringed sites `ε : (C, J, O) ⟶ (C, J', O)` for a coarser topology `J'`. -/
def coarseningHom : RingedSite.Hom S (S.ofLe h) where
  u := 𝟭 S.C
  isMorphismOfSites := Functor.isMorphismOfSites_id_of_le S.J J' h
  fsharp := 𝟙 _

/-- The functor of categories of `ε` is the identity. -/
@[simp]
theorem coarseningHom_u : (S.coarseningHom h).u = 𝟭 S.C := rfl

/-- The direct image `ε_*` reads a sheaf of modules for `J` as one for `J'`. -/
def pushforwardToposCoarseningHomIso :
    (S.coarseningHom h).toRingedToposSiteHom.pushforwardTopos ≅
      SheafOfModules.ofLE.{u, u, u, u} h (ringSheaf S.O) :=
  Iso.refl _

/-- The functor `ε_*` is additive. -/
instance additive_pushforwardTopos_coarseningHom :
    (S.coarseningHom h).toRingedToposSiteHom.pushforwardTopos.Additive :=
  DCAG.Cohomology.ModuleHigherDirectImage.additive_ofLE.{u, u, u, u} h (ringSheaf S.O)

/-- If every object of `C` has a `J'`-covering by objects `U` with `H^p(U, M) = 0`, then
`R^p ε_* M = 0`. -/
theorem isZero_rightDerived_pushforwardTopos_coarseningHom_obj
    [HasSheafify S.J AddCommGrpCat.{u}] [S.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasSheafify J' AddCommGrpCat.{u}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [EnoughInjectives (SheafOfModules.{u} (ringSheaf S.O))]
    [J'.HasSheafCompose (forget AddCommGrpCat.{u})] (p : ℕ)
    (M : SheafOfModules.{u} (ringSheaf S.O)) (B : Set S.C)
    (hB : ∀ U : S.C, ∃ 𝒰 : PreZeroHypercover.{u} U, 𝒰.sieve₀ ∈ J' U ∧ ∀ i, B (𝒰.X i))
    (hvan : ∀ U : S.C, B U →
      IsZero (DCAG.Cohomology.moduleCohomology (ringSheaf S.O) U p M)) :
    IsZero (((S.coarseningHom h).toRingedToposSiteHom.pushforwardTopos.rightDerived p).obj M) :=
  DCAG.Cohomology.ModuleHigherDirectImage.isZero_rightDerived_ofLE_obj.{u, u, u, u} h
    (ringSheaf S.O) p M B hB hvan

/-- The morphism `ε^{-1} O ⟶ O` is an isomorphism. -/
theorem isIso_fSharp_auxHomH_coarseningHom :
    IsIso (DCAG.PullbackFactorization.auxHomH
      (S.coarseningHom h).toRingedToposSiteHom).fSharp := by
  have : (𝟭 S.C).IsContinuous J' S.J := Functor.isContinuous_id_of_le J' S.J h
  let adj := (𝟭 S.C).sheafAdjunctionContinuous CommRingCat.{u} J' S.J
  have : IsIso adj.counit := Functor.isIso_counit_of_fullyFaithful_leftAdjoint CommRingCat.{u}
    (𝟭 S.C) Adjunction.id J' S.J _
  have h' : (DCAG.PullbackFactorization.auxHomH
      (S.coarseningHom h).toRingedToposSiteHom).fSharp = adj.counit.app S.O := by
    change (adj.homEquiv _ _).symm (𝟙 _) = _
    rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [h']
  exact NatIso.isIso_app_of_isIso _ _

/-- The morphism `ε` is flat. -/
theorem isFlatMapULift_fSharp_auxHomH_coarseningHom :
    SheafOfModules.IsFlatMapULift.{u, u, u} (DCAG.PullbackFactorization.auxHomH
      (S.coarseningHom h).toRingedToposSiteHom).fSharp :=
  have := S.isIso_fSharp_auxHomH_coarseningHom h
  SheafOfModules.isFlatMap_of_isIso ((AlgebraicGeometry.SheafOfModules.sheafULift _).map
    (DCAG.PullbackFactorization.auxHomH (S.coarseningHom h).toRingedToposSiteHom).fSharp)

variable [HasSheafify S.J AddCommGrpCat.{u}] [S.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The inverse image `ε^*` is the sheafification for `J`. -/
def pullbackToposCoarseningHomIso :
    (S.coarseningHom h).toRingedToposSiteHom.pullbackTopos ≅
      SheafOfModules.sheafifyOfLE.{u, u, u, u} h (ringSheaf S.O) :=
  Adjunction.leftAdjointUniq
    (S.coarseningHom h).toRingedToposSiteHom.pullbackPushforwardAdjunctionTopos
    ((SheafOfModules.sheafifyOfLEAdjunction.{u, u, u, u} h (ringSheaf S.O)).ofNatIsoRight
      (S.pushforwardToposCoarseningHomIso h).symm)

/-- The functor `ε^*` preserves finite limits. -/
instance preservesFiniteLimits_pullbackTopos_coarseningHom :
    PreservesFiniteLimits (S.coarseningHom h).toRingedToposSiteHom.pullbackTopos :=
  @preservesFiniteLimits_of_natIso _ _ _ _ _ _ (S.pullbackToposCoarseningHomIso h).symm
    (DCAG.Cohomology.CompareTopologies.preservesFiniteLimits_pullback h (ringSheaf S.O))

/-- The functor `ε^*` preserves finite colimits. -/
instance preservesFiniteColimits_pullbackTopos_coarseningHom :
    PreservesFiniteColimits (S.coarseningHom h).toRingedToposSiteHom.pullbackTopos :=
  (S.coarseningHom h).toRingedToposSiteHom.pullbackTopos_preservesFiniteColimits

/-- The derived functor `Lε^*` exists. -/
theorem hasLeftDerivedFunctor_pullbackOnHomotopy_coarseningHom
    [HasDerivedCategory (SheafOfModules.{u} (ringSheaf S.ringedTopos.O))] :
    (pullbackOnHomotopy.{u} (S.coarseningHom h).toRingedToposSiteHom).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf (S.ofLe h).ringedTopos.O))
        (ComplexShape.up ℤ)) :=
  pullbackOnHomotopy_hasLeftDerivedFunctor_of_exact.{u} (S.coarseningHom h).toRingedToposSiteHom

end AlgebraicGeometry.RingedSite

end
