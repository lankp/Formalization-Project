/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningDerivedEquivalence.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/ChangeOfTopology/CoarseningDerivedUnitDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files joined; the statement on
the derived unit follows from the one on the right derived functor at an acyclic object; docstrings.
-/
module

public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.CoarseningMorphismOfRingedSites
public import Preliminaries.CohomologyOnSites.CohomologicalDescent.UnboundedEquivalence
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleAcyclic
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SetTheory.Cardinal.SizeBound
public import Preliminaries.SitesAndSheaves.Cocontinuous.MorphismsOfTopoi
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Presheaf.Functoriality.StructuredArrowCompletion
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Preliminaries.Topology.Compact.LocallyQuasiCompact
import Preliminaries.Tags.StacksAttribute

/-!
# The derived categories for two topologies

Let `(C, J, O)` be a ringed site, `J' ≤ J` a coarser topology and `ε : (C, J, O) ⟶ (C, J', O)` the
morphism of ringed sites that the identity of `C` defines. Let `A` be a weak Serre subcategory of
the modules for `J`, and suppose that every object of `C` has a `J'`-covering by objects over which
the modules in `A` have no higher cohomology. Then `ε^*` is an equivalence of the derived category
of the complexes for `J'` with cohomology in `ε_* A` with that of the complexes for `J` with
cohomology in `A`, and `Rε_*` is its inverse.

## Main definitions

* `DCAG.Cohomology.CompareTopologies.derivedPullbackEquivalenceImageOfLE`: the equivalence.
* `DCAG.Cohomology.CompareTopologies.derivedPullbackEquivalenceImageOfBot`: the equivalence for the
  chaotic topology `J'`, where the sheaves for `J'` are the presheaves.

## Main results

* `DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.isIso_derivedUnit_app_singleFunctor_obj`:
  for a morphism `f` of ringed topoi with `f^*` exact, `N ⟶ Rf_* f^* N` is an isomorphism if
  `N ⟶ f_* f^* N` is one and `R^p f_* f^* N = 0` for `p > 0`.

## References

* [Stacks Project, Tag 07A8](https://stacks.math.columbia.edu/tag/07A8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DerivedCategoryB (derivedCategoryB)

universe u

/-! ### Coverings by objects of a set -/

namespace DCAG.Cohomology

/-- If every object has a covering by objects of `B`, then the coverings by objects of `B` form a
cofinal system. -/
def cofinalCoveringSystemOfBasis {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    (B : Set C) (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{u} U, 𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i))
    (V : C) : CofinalCoveringSystem J V where
  cov := {𝒰 | 𝒰.sieve₀ ∈ J V ∧ ∀ i, B (𝒰.X i)}
  isCover _ h := h.1
  cofinal 𝒰 h𝒰 := by
    choose 𝒱 h𝒱 hB𝒱 using fun i ↦ hB (𝒰.X i)
    have h := J.bindOfArrows (Z := 𝒰.X) (f := 𝒰.f) (R := fun i ↦ (𝒱 i).presieve₀) h𝒰 h𝒱
    rw [Presieve.bindOfArrows_ofArrows] at h
    exact ⟨𝒰.bind 𝒱, ⟨h, fun p ↦ hB𝒱 p.1 p.2⟩, ⟨{ s₀ p := p.1, h₀ p := (𝒱 p.1).f p.2 }⟩⟩

/-- The identity of an object is a covering. -/
theorem sieve₀_singleton_id_mem {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
    (U : C) : (PreZeroHypercover.singleton.{u} (𝟙 U)).sieve₀ ∈ J U :=
  J.superset_covering (fun _ g _ ↦ ⟨U, g, 𝟙 U, Presieve.ofArrows.mk PUnit.unit, Category.comp_id g⟩)
    (J.top_mem U)

end DCAG.Cohomology

/-! ### The derived unit at a module -/

namespace DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

attribute [local instance] HasDerivedCategory.standard

/-- If a natural transformation of additive functors is an isomorphism at `N`, then it is one at the
terms of the complex `N` in degree zero. -/
private lemma isIso_app_singleFunctor_obj_X {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] {F G : C ⥤ D} [F.Additive] [G.Additive] (η : F ⟶ G) (N : C) (h : IsIso (η.app N))
    (n : ℤ) : IsIso (η.app (((CochainComplex.singleFunctor C 0).obj N).X n)) := by
  by_cases hn : n = 0
  · subst hn
    exact (NatTrans.isIso_app_iff_of_iso η
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).symm).1 h
  · have hz : IsZero (((CochainComplex.singleFunctor C 0).obj N).X n) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N n hn
    exact ⟨0, (F.map_isZero hz).eq_of_src _ _, (G.map_isZero hz).eq_of_src _ _⟩

variable {X Y : RingedTopos.{u, u, u}} [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}] (f : RingedToposSiteHom X Y)

/-- If `N ⟶ f_* f^* N` is an isomorphism, then the unit for the homotopy categories is one at the
complex `N` in degree zero. -/
private lemma isIso_homotopyUnit_app_singleFunctor_obj (N : SheafOfModules.{u} (ringSheaf Y.O))
    (hN : IsIso (f.pullbackPushforwardAdjunctionTopos.unit.app N)) :
    IsIso ((homotopyPullbackPushforwardAdjunction f).unit.app
      ((HomotopyCategory.singleFunctor (SheafOfModules.{u} (ringSheaf Y.O)) 0).obj N)) := by
  let η := (Adjunction.mapHomologicalComplexAdjunction f.pullbackPushforwardAdjunctionTopos
    (ComplexShape.up ℤ)).unit.app ((CochainComplex.singleFunctor _ 0).obj N)
  have : ∀ n : ℤ, IsIso (η.f n) :=
    isIso_app_singleFunctor_obj_X f.pullbackPushforwardAdjunctionTopos.unit N hN
  have : IsIso η := HomologicalComplex.Hom.isIso_of_components η
  exact inferInstanceAs (IsIso ((HomotopyCategory.quotient _ _).map η))

variable [Y.J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [EnoughInjectives (SheafOfModules.{u} (ringSheaf X.O))]
  [PreservesFiniteLimits f.pullbackTopos] [PreservesFiniteColimits f.pullbackTopos]
  [(pullbackOnHomotopy f).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ))]

/-- The morphism `f_* M ⟶ Rf_* M` is an isomorphism for a module `M` with `R^p f_* M = 0` for
`p > 0`. -/
theorem isIso_derivedPushforwardUnit_app_singleFunctor_obj
    (M : SheafOfModules.{u} (ringSheaf X.O))
    (hM : ∀ p : ℕ, 0 < p → IsZero ((f.pushforwardTopos.rightDerived p).obj M)) :
    IsIso ((derivedPushforwardUnit f).app
      ((HomotopyCategory.singleFunctor (SheafOfModules.{u} (ringSheaf X.O)) 0).obj M)) := by
  have := SheafOfModules.isGrothendieckAbelianU (ringSheaf X.O)
  have : PreservesLimitsOfSize.{0, 0} f.pushforwardTopos :=
    f.pullbackPushforwardAdjunctionTopos.rightAdjoint_preservesLimits
  let := Functor.IsRightDerivedFunctor.commShift (derivedPushforward f) (derivedPushforwardUnit f)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ)) ℤ
  have : (derivedPushforward f).IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated f.pushforwardTopos
      (derivedPushforward f) (derivedPushforwardUnit f)
  have h : IsIso _ := DCAG.DerivedFunctor.isIso_singleUnit_app f.pushforwardTopos
    (derivedPushforward f) (derivedPushforwardUnit f)
    (fun _ ↦ CohomologicalDescent.isGE_derivedPushforward_obj f _ 0 inferInstance)
    Localization.enoughKInjectives M hM
  rw [DCAG.DerivedFunctor.singleUnit, NatTrans.comp_app, NatTrans.comp_app] at h
  have h := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h

/-- If `N ⟶ f_* f^* N` is an isomorphism and `R^p f_* f^* N = 0` for `p > 0`, then the unit
`N ⟶ Rf_* Lf^* N` is an isomorphism. -/
theorem isIso_derivedUnit_app_singleFunctor_obj (N : SheafOfModules.{u} (ringSheaf Y.O))
    (hN : IsIso (f.pullbackPushforwardAdjunctionTopos.unit.app N))
    (hvan : ∀ p : ℕ, 0 < p → IsZero ((f.pushforwardTopos.rightDerived p).obj
      (f.pullbackTopos.obj N))) :
    IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app
      ((DerivedCategory.singleFunctor (SheafOfModules.{u} (ringSheaf Y.O)) 0).obj N)) := by
  let K := (HomotopyCategory.singleFunctor (SheafOfModules.{u} (ringSheaf Y.O)) 0).obj N
  refine (NatTrans.isIso_app_iff_of_iso _
    ((DerivedCategory.singleFunctorIsoCompQh _ 0).app N)).2
    (?_ : IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app
      (DerivedCategory.Qh.obj K)))
  have := isIso_homotopyUnit_app_singleFunctor_obj f N hN
  have := CohomologicalDescent.isIso_derivedPullbackComparison f
  have : IsIso ((derivedPushforwardUnit f).app
      ((f.pullbackTopos.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) :=
    (NatTrans.isIso_app_iff_of_iso _ ((HomotopyCategory.quotient _ _).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex f.pullbackTopos (ComplexShape.up ℤ) 0).app
        N)).symm).1 (isIso_derivedPushforwardUnit_app_singleFunctor_obj f _ hvan)
  have h := derivedPullbackPushforwardAdjunction_unit_fac f ⊤ (hasResolutions_top Y)
    (pullbackInvertsQuasiIso_top f) K
  have : IsIso ((derivedPullbackPushforwardAdjunctionOfExact f).unit.app
      (DerivedCategory.Qh.obj K) ≫
        (derivedPushforward f).map ((derivedPullbackComparison f).app K)) :=
    (congrArg (fun k ↦ IsIso k) h).mpr inferInstance
  exact IsIso.of_isIso_comp_right _
    ((derivedPushforward f).map ((derivedPullbackComparison f).app K))

end DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

/-! ### The equivalence -/

namespace DCAG.Cohomology.CompareTopologies

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

variable (S : RingedSite.{u, u, u}) {J' : GrothendieckTopology S.C} (h : J' ≤ S.J)
  [HasSheafify S.J AddCommGrpCat.{u}] [S.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (A : ObjectProperty (SheafOfModules.{u} (ringSheaf S.O)))

/-- If `N` is in `ε_* A`, then `ε^* N` is in `A`. -/
theorem prop_pullbackTopos_obj_imageOfLE [A.IsClosedUnderIsomorphisms]
    {N : SheafOfModules.{u} ((ringSheaf S.O).ofLE h)} (hN : imageOfLE h (ringSheaf S.O) A N) :
    A ((S.coarseningHom h).toRingedToposSiteHom.pullbackTopos.obj N) :=
  A.prop_of_iso ((S.pullbackToposCoarseningHomIso h).app N).symm
    (prop_pullback_obj h (ringSheaf S.O) A hN)

/-- The functor `ε^*` is an equivalence of `ε_* A` with `A`. -/
theorem isEquivalence_liftPullbackTopos [A.IsClosedUnderIsomorphisms] :
    (A.lift ((imageOfLE h (ringSheaf S.O) A).ι ⋙
      (S.coarseningHom h).toRingedToposSiteHom.pullbackTopos)
      (fun N ↦ prop_pullbackTopos_obj_imageOfLE S h A N.property)).IsEquivalence := by
  have := isEquivalence_liftPushforward h (ringSheaf S.O) A
  let ε := (S.coarseningHom h).toRingedToposSiteHom
  let adj : A.lift ((imageOfLE h (ringSheaf S.O) A).ι ⋙ ε.pullbackTopos)
        (fun N ↦ prop_pullbackTopos_obj_imageOfLE S h A N.property) ⊣
      (imageOfLE h (ringSheaf S.O) A).lift (A.ι ⋙ SheafOfModules.ofLE.{u, u, u, u} h _)
        (fun M ↦ imageOfLE_pushforward_obj h (ringSheaf S.O) A M.property) :=
    ε.pullbackPushforwardAdjunctionTopos.restrictFullyFaithful
      (imageOfLE h (ringSheaf S.O) A).fullyFaithfulι A.fullyFaithfulι (Iso.refl _) (Iso.refl _)
  exact adj.isEquivalence_left_of_isEquivalence_right

variable [HasSheafify J' AddCommGrpCat.{u}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} (ringSheaf S.O))]
  [J'.HasSheafCompose (forget AddCommGrpCat.{u})] (B : Set S.C)
  (hB : ∀ U : S.C, ∃ 𝒰 : PreZeroHypercover.{u} U, 𝒰.sieve₀ ∈ J' U ∧ ∀ i, B (𝒰.X i))
  (hvan : ∀ U : S.C, B U → ∀ p : ℕ, 0 < p → ∀ F : SheafOfModules.{u} (ringSheaf S.O), A F →
    IsZero (moduleCohomology (ringSheaf S.O) U p F))

include hB hvan in
/-- If `N` is in `ε_* A`, then `N ⟶ Rε_* ε^* N` is an isomorphism. -/
theorem isIso_derivedUnit_app_singleFunctor_obj_imageOfLE [A.IsClosedUnderIsomorphisms]
    (N : SheafOfModules.{u} ((ringSheaf S.O).ofLE h)) (hN : imageOfLE h (ringSheaf S.O) A N) :
    letI := S.hasLeftDerivedFunctor_pullbackOnHomotopy_coarseningHom h
    IsIso ((derivedPullbackPushforwardAdjunctionOfExact
        (S.coarseningHom h).toRingedToposSiteHom).unit.app
      ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} ((ringSheaf S.O).ofLE h)) 0).obj N)) := by
  let := S.hasLeftDerivedFunctor_pullbackOnHomotopy_coarseningHom h
  let ε := (S.coarseningHom h).toRingedToposSiteHom
  have : ε.pushforwardTopos.Full :=
    inferInstanceAs (SheafOfModules.ofLE.{u, u, u, u} h (ringSheaf S.O)).Full
  have : ε.pushforwardTopos.Faithful :=
    inferInstanceAs (SheafOfModules.ofLE.{u, u, u, u} h (ringSheaf S.O)).Faithful
  have hu : IsIso (ε.pullbackPushforwardAdjunctionTopos.unit.app N) :=
    let ⟨M, _, e⟩ := hN
    (Adjunction.isIso_unit_app_iff_mem_essImage ε.pullbackPushforwardAdjunctionTopos).2 ⟨M, e⟩
  exact isIso_derivedUnit_app_singleFunctor_obj ε N hu fun p hp ↦
    S.isZero_rightDerived_pushforwardTopos_coarseningHom_obj h p _ B hB fun U hU ↦
      hvan U hU p hp _ (prop_pullbackTopos_obj_imageOfLE S h A hN)

/-- **Tag 07A8, the equivalence.** Let `(C, J, O)` be a ringed site, `J' ≤ J` a coarser topology and
`A` a weak Serre subcategory of the modules for `J`. Suppose that every object of `C` has a
`J'`-covering by objects in `B`, and that `H^p(U, F) = 0` for `U` in `B`, `F` in `A` and `p > 0`.
Then `ε^*` is an equivalence of `D_{ε_* A}(C, J', O)` with `D_A(C, J, O)`, with inverse `Rε_*`. -/
@[stacks 07A8 "the equivalence of derived categories"]
def derivedPullbackEquivalenceImageOfLE [A.IsWeakSerreClass] :
    (derivedCategoryB (imageOfLE h (ringSheaf S.O) A)).FullSubcategory ≌
      (derivedCategoryB A).FullSubcategory :=
  haveI : ObjectProperty.IsWeakSerreClass
      (C := SheafOfModules.{u} (ringSheaf (S.ofLe h).O)) (imageOfLE h (ringSheaf S.O) A) :=
    isWeakSerreClass_imageOfLE h (ringSheaf S.O) A B hB hvan
  have hBJ (U : S.C) : ∃ 𝒰 : PreZeroHypercover.{u} U, 𝒰.sieve₀ ∈ S.J U ∧ ∀ i, B (𝒰.X i) :=
    let ⟨𝒰, h𝒰, h𝒰'⟩ := hB U
    ⟨𝒰, h U h𝒰, h𝒰'⟩
  CohomologicalDescent.derivedPullbackEquivalenceUnboundedRelative (S.coarseningHom h)
    (S.isFlatMapULift_fSharp_auxHomH_coarseningHom h) A (imageOfLE h (ringSheaf S.O) A)
    (fun _ hM ↦ prop_pullbackTopos_obj_imageOfLE S h A hM) (isEquivalence_liftPullbackTopos S h A)
    B hBJ (fun _ _ ↦ 0) (fun V _ ↦ cofinalCoveringSystemOfBasis S.J B hBJ V)
    (fun _ _ _ h𝒰 i p hp F hF ↦ hvan _ (h𝒰.2 i) p (by exact_mod_cast hp) F hF)
    B hB (fun _ _ ↦ 0) (fun V _ ↦ cofinalCoveringSystemOfBasis J' B hB V)
    (fun _ _ _ h𝒰 i p hp F hF ↦ hvan _ (h𝒰.2 i) p (by exact_mod_cast hp) F hF)
    (fun _ hM ↦ isIso_derivedUnit_app_singleFunctor_obj_imageOfLE S h A B hB hvan _ hM)

/-- **Tag 07A8, the equivalence**, for the chaotic topology. If `H^p(U, F) = 0` for every object
`U`, every `F` in `A` and `p > 0`, then the derived category of the complexes of presheaves of
modules with cohomology in `ε_* A` is equivalent to that of the complexes of sheaves of modules with
cohomology in `A`. -/
def derivedPullbackEquivalenceImageOfBot (S : RingedSite.{u, u, u})
    [HasSheafify S.J AddCommGrpCat.{u}] [S.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasSheafify (⊥ : GrothendieckTopology S.C) AddCommGrpCat.{u}]
    [(⊥ : GrothendieckTopology S.C).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [EnoughInjectives (SheafOfModules.{u} (ringSheaf S.O))]
    [(⊥ : GrothendieckTopology S.C).HasSheafCompose (forget AddCommGrpCat.{u})]
    (A : ObjectProperty (SheafOfModules.{u} (ringSheaf S.O))) [A.IsWeakSerreClass]
    (hvan : ∀ (U : S.C) (p : ℕ), 0 < p → ∀ F : SheafOfModules.{u} (ringSheaf S.O), A F →
      IsZero (moduleCohomology (ringSheaf S.O) U p F)) :
    (derivedCategoryB (imageOfLE (bot_le : ⊥ ≤ S.J) (ringSheaf S.O) A)).FullSubcategory ≌
      (derivedCategoryB A).FullSubcategory :=
  derivedPullbackEquivalenceImageOfLE S bot_le A Set.univ
    (fun U ↦ ⟨PreZeroHypercover.singleton.{u} (𝟙 U), sieve₀_singleton_id_mem _ U, fun _ ↦ trivial⟩)
    fun U _ ↦ hvan U

end DCAG.Cohomology.CompareTopologies

end
