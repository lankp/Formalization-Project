/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.ClosedImmersionPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.SupportedDerived
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.InfinitesimalNeighbourhoodNullstellensatz
import Preliminaries.Categories.Comma.ArrowZero
import Preliminaries.DerivedCategories.BoundedExhaustion
import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryBounded
import Preliminaries.Tags.Attribute

/-!
# Morphisms of objects with support in a closed subspace

Let `Z` be a closed subspace of a Noetherian algebraic space `X`, with infinitesimal neighbourhoods
`iₙ : Zₙ ⟶ X`.  Every morphism of $D^b_{\operatorname{coh}}(X)$ between objects supported on `Z` is
the direct image of a morphism of $D^b_{\operatorname{coh}}(Z_n)$ for some `n`, and a morphism of
$D^b_{\operatorname{coh}}(Z_n)$ with zero direct image on `X` has zero direct image on some `Zₘ`.

## Main definitions

* `DCAG.AlgebraicSpace.nthOrderNeighbourhoodMap`: the closed immersion `Zₙ ⟶ Zₘ`, `n ≤ m`.
* `DCAG.AlgebraicSpace.nthOrderNeighbourhoodPreimageMap`: the morphism `f⁻¹(Z)ₙ ⟶ Zₙ`
  induced by a morphism `f : Y ⟶ X`.

## Main results

* `DCAG.AlgebraicSpace.exists_arrow_iso_push_nthOrderNeighbourhood`
* `DCAG.AlgebraicSpace.exists_push_nthOrderNeighbourhoodMap_eq_zero`

## References

* [Lan26m] P. Lank, Section 7, Lemma 7.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04CJ, 05RW, 07UK.

## Tags

infinitesimal neighbourhood, derived category, coherent module
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- For `n ≤ m`, the closed immersion `Zₙ ⟶ Zₘ` of infinitesimal neighbourhoods of the closed
subspace `Z` of `X`. -/
def nthOrderNeighbourhoodMap (Z : ClosedSubspaces B S hS X.1) {n m : ℕ} (h : n ≤ m) :
    closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n) ⟶
      closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z m) :=
  ObjectProperty.homMk (Subfunctor.homOfLe (nthOrderNeighbourhood_mono B S hS X Z h))

/-- The immersion `Zₙ ⟶ Zₘ` followed by the inclusion of `Zₘ` in `X` is the inclusion of `Zₙ`. -/
@[reassoc (attr := simp)]
theorem nthOrderNeighbourhoodMap_comp_inclusion (Z : ClosedSubspaces B S hS X.1) {n m : ℕ}
    (h : n ≤ m) : nthOrderNeighbourhoodMap Z h ≫ nthOrderNeighbourhoodInclusion B S hS X Z m =
      nthOrderNeighbourhoodInclusion B S hS X Z n :=
  ObjectProperty.hom_ext _ (Subfunctor.homOfLe_ι (nthOrderNeighbourhood_mono B S hS X Z h))

/-- The morphism `Zₙ ⟶ Zₘ` is a closed immersion. -/
theorem isClosedImmersion_nthOrderNeighbourhoodMap (Z : ClosedSubspaces B S hS X.1) {n m : ℕ}
    (h : n ≤ m) : IsClosedImmersion B S hS (nthOrderNeighbourhoodMap Z h).hom :=
  isClosedImmersion_homOfLe B S hS _ (nthOrderNeighbourhood_mono B S hS X Z h)

/-- The inclusion of the infinitesimal neighbourhood `Zₙ` in `X` is a closed immersion. -/
theorem isClosedImmersion_nthOrderNeighbourhoodInclusion (Z : ClosedSubspaces B S hS X.1)
    (n : ℕ) :
    IsClosedImmersion B S hS (nthOrderNeighbourhoodInclusion B S hS X Z n).hom :=
  (nthOrderNeighbourhood B S hS X Z n).2.2

private theorem nthOrderNeighbourhood_eq_infinitesimalNeighbourhood
    (Z : ClosedSubspaces B S hS X.1) (n : ℕ) :
    nthOrderNeighbourhood B S hS X Z n = infinitesimalNeighbourhood B S hS X Z (n + 1) :=
  eq_of_definingIdeals_eq B S hS X _ _
    ((definingIdeals_nthOrderNeighbourhood_eq_idealPow B S hS X Z n).trans
      (definingIdealSheaf_infinitesimalNeighbourhood B S hS X Z (n + 1)).symm)

/-- `f⁻¹(Z)ₙ ⊆ f⁻¹(Zₙ)` for the infinitesimal neighbourhoods of a closed subspace. -/
theorem nthOrderNeighbourhood_preimage_le {Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (Z : ClosedSubspaces B S hS X.1) (n : ℕ) :
    (nthOrderNeighbourhood B S hS Y (preimageClosedSubspace f Z) n).1 ≤
      (nthOrderNeighbourhood B S hS X Z n).1.preimage f.hom := by
  rw [nthOrderNeighbourhood_eq_infinitesimalNeighbourhood,
    nthOrderNeighbourhood_eq_infinitesimalNeighbourhood]
  exact infinitesimalNeighbourhood_preimage_le B S hS f Z (n + 1)

/-- The morphism `f⁻¹(Z)ₙ ⟶ Zₙ` of infinitesimal neighbourhoods induced by a morphism `f : Y ⟶ X`
and a closed subspace `Z` of `X`. -/
def nthOrderNeighbourhoodPreimageMap {Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (Z : ClosedSubspaces B S hS X.1) (n : ℕ) :
    closedSubspaceSpace B S hS Y (nthOrderNeighbourhood B S hS Y (preimageClosedSubspace f Z) n) ⟶
      closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n) :=
  ObjectProperty.homMk (Subfunctor.homOfLe (nthOrderNeighbourhood_preimage_le f Z n) ≫
    (nthOrderNeighbourhood B S hS X Z n).1.fromPreimage f.hom)

/-- The morphism `f⁻¹(Z)ₙ ⟶ Zₙ` is the restriction of `f`: the square with the inclusions in `Y` and
`X` commutes. -/
@[reassoc (attr := simp)]
theorem nthOrderNeighbourhoodPreimageMap_comp_inclusion {Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (Z : ClosedSubspaces B S hS X.1) (n : ℕ) :
    nthOrderNeighbourhoodPreimageMap f Z n ≫ nthOrderNeighbourhoodInclusion B S hS X Z n =
      nthOrderNeighbourhoodInclusion B S hS Y (preimageClosedSubspace f Z) n ≫ f :=
  ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Subfunctor.fromPreimage_ι _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.hom)
        (Subfunctor.homOfLe_ι (nthOrderNeighbourhood_preimage_le f Z n))))))

/-- The morphisms `f⁻¹(Z)ₙ ⟶ Zₙ` are compatible with the inclusions of the neighbourhoods. -/
theorem nthOrderNeighbourhoodMap_comp_preimageMap {Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (Z : ClosedSubspaces B S hS X.1) {n m : ℕ} (h : n ≤ m) :
    nthOrderNeighbourhoodMap (preimageClosedSubspace f Z) h ≫
        nthOrderNeighbourhoodPreimageMap f Z m =
      nthOrderNeighbourhoodPreimageMap f Z n ≫ nthOrderNeighbourhoodMap Z h := by
  have hj := isClosedImmersion_nthOrderNeighbourhoodInclusion Z m
  have : Mono (nthOrderNeighbourhoodInclusion B S hS X Z m) :=
    (ObjectProperty.ι _).mono_of_mono_map (mono_of_isClosedImmersion B S hS _ hj)
  simp only [← cancel_mono (nthOrderNeighbourhoodInclusion B S hS X Z m), Category.assoc,
    nthOrderNeighbourhoodPreimageMap_comp_inclusion, nthOrderNeighbourhoodMap_comp_inclusion,
    nthOrderNeighbourhoodMap_comp_inclusion_assoc]

/-- The direct image of a module on the `n`-th infinitesimal neighbourhood of `Z` is annihilated by
`Iⁿ⁺¹`, where `I` is the ideal sheaf of `Z`. -/
theorem idealPowSubmodule_eq_bot_of_essImage (Z : ClosedSubspaces B S hS X.1) (n : ℕ)
    {M : Space.Modules.{u, u} B S hS X.1 X.2}
    (hM : (modulePushforward B S hS (nthOrderNeighbourhoodInclusion B S hS X Z n)).essImage M) :
    idealPowSubmodule (definingIdeals B S hS X Z) (n + 1) M = ⊥ := by
  refine le_bot_iff.1 (idealPowSubmodule_le _ _ fun U a ha z ↦ ?_)
  replace ha : a ∈ (definingIdeals B S hS X (nthOrderNeighbourhood B S hS X Z n)).obj U :=
    definingIdeals_nthOrderNeighbourhood_eq_idealPow B S hS X Z n ▸ ha
  exact mem_bot_obj_iff.2
    (annihilatedByKerIdeal_of_essImage_modulePushforward B S hS _ hM U a ha z)

/-- The point set of a closed subspace. -/
private abbrev points (Z : ClosedSubspaces B S hS X.1) : Set (Pts X) :=
  Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)

variable (hX : IsNoetherianSpace X) (Z : ClosedSubspaces B S hS X.1)

include hX

/-- The direct image of coherent modules from the `n`-th infinitesimal neighbourhood of `Z`, as a
functor to the coherent modules supported on `Z`. -/
private def supportedPush (n : ℕ) :
    CoherentModules.{u, u} B S hS _
        (closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n)).2 ⥤
      (cohSupported X (points Z)).FullSubcategory :=
  (cohSupported X (points Z)).lift (cohPush hX.2.2 (nthOrderNeighbourhoodInclusion B S hS X Z n)
      (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n)) fun N ↦
    (cohSupported_iff_exists_idealPowSubmodule_eq_bot hX Z _).2
      ⟨n + 1, idealPowSubmodule_eq_bot_of_essImage Z n
        ((modulePushforward B S hS (nthOrderNeighbourhoodInclusion B S hS X Z n)).obj_mem_essImage
          N.obj)⟩

private theorem essImage_supportedPush_iff (n : ℕ)
    (M : (cohSupported X (points Z)).FullSubcategory) :
    (supportedPush hX Z n).essImage M ↔
      idealPowSubmodule (definingIdeals B S hS X Z) (n + 1) M.obj.obj = ⊥ := by
  constructor
  · rintro ⟨N, ⟨e⟩⟩
    exact idealPowSubmodule_eq_bot_of_essImage Z n
      ⟨N.obj, ⟨(isCoherent.{u, u} B S hS X.1 X.2).ι.mapIso
        ((cohSupported X (points Z)).ι.mapIso e)⟩⟩
  · intro h
    obtain ⟨N, hN, ⟨e⟩⟩ := exists_isCoherent_modulePushforward_nthOrderNeighbourhoodInclusion_iso
      hX Z n M.obj.property h
    exact ⟨⟨N, hN⟩, ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e)⟩⟩

private theorem essImage_supportedPush_mono {n m : ℕ} (h : n ≤ m) :
    (supportedPush hX Z n).essImage ≤ (supportedPush hX Z m).essImage := fun M hM ↦
  (essImage_supportedPush_iff hX Z m M).2 <| le_bot_iff.1 <|
    (idealPowSubmodule_antitone _ _ (Nat.succ_le_succ h)).trans
      ((essImage_supportedPush_iff hX Z n M).1 hM).le

private theorem exists_essImage_supportedPush (M : (cohSupported X (points Z)).FullSubcategory) :
    ∃ n, (supportedPush hX Z n).essImage M := by
  obtain ⟨n, hn⟩ := (cohSupported_iff_exists_idealPowSubmodule_eq_bot hX Z M.obj).1 M.property
  exact ⟨n, (essImage_supportedPush_iff hX Z n M).2 (le_bot_iff.1
    ((idealPowSubmodule_antitone _ _ n.le_succ).trans hn.le))⟩

private def supportedPushCompιIso (n : ℕ) :
    supportedPush hX Z n ⋙ (cohSupported X (points Z)).ι ≅
      cohPush hX.2.2 (nthOrderNeighbourhoodInclusion B S hS X Z n)
        (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n) :=
  Iso.refl _

private instance (n : ℕ) : (supportedPush hX Z n).Additive :=
  have : (supportedPush hX Z n ⋙ (cohSupported X (points Z)).ι).Additive :=
    additive_cohPush hX.2.2 _ (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n)
  Functor.additive_of_comp_faithful _ (cohSupported X (points Z)).ι

private instance (n : ℕ) : (supportedPush hX Z n).Full :=
  have := full_cohPush hX.2.2 _ (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n)
  Functor.Full.of_comp_faithful_iso (supportedPushCompιIso hX Z n)

private instance (n : ℕ) : (supportedPush hX Z n).Faithful :=
  have := faithful_cohPush hX.2.2 _ (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n)
  Functor.Faithful.of_comp_iso (supportedPushCompιIso hX Z n)

private instance (n : ℕ) : PreservesFiniteLimits (supportedPush hX Z n) :=
  have : PreservesFiniteLimits (supportedPush hX Z n ⋙ (cohSupported X (points Z)).ι) :=
    preservesFiniteLimits_cohPush hX.2.2 _ (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n)
  preservesFiniteLimits_of_reflects_of_preserves _ (cohSupported X (points Z)).ι

private instance (n : ℕ) : PreservesFiniteColimits (supportedPush hX Z n) :=
  have : PreservesFiniteColimits (supportedPush hX Z n ⋙ (cohSupported X (points Z)).ι) :=
    preservesFiniteColimits_cohPush hX.2.2 _ (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n)
  preservesFiniteColimits_of_reflects_of_preserves _ (cohSupported X (points Z)).ι

/-- The functor `D(Coh(Zₙ)) ⥤ D(Coh_Z(X))` is compatible with the direct image. -/
private def supportedPushDerivedIso (n : ℕ) :
    (supportedPush hX Z n).mapDerivedCategory ⋙ (cohSupported X (points Z)).ι.mapDerivedCategory ⋙
        (isCoherent.{u, u} B S hS X.1 X.2).ι.mapDerivedCategory ≅
      (isCoherent.{u, u} B S hS (closedSubspaceSpace B S hS X
          (nthOrderNeighbourhood B S hS X Z n)).1 _).ι.mapDerivedCategory ⋙
        push (nthOrderNeighbourhoodInclusion B S hS X Z n) :=
  haveI := additive_cohPush hX.2.2 _ (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n)
  haveI := preservesFiniteLimits_cohPush hX.2.2 _
    (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n)
  haveI := preservesFiniteColimits_cohPush hX.2.2 _
    (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n)
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _).symm ≪≫
        DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
          (supportedPushCompιIso hX Z n)) _ ≪≫
    cohPushDerivedIso hX.2.2 _ (nthOrderNeighbourhood B S hS X Z n).2.2

/-- The infinitesimal neighbourhoods of a closed subspace of a Noetherian space are Noetherian. -/
theorem isNoetherianSpace_nthOrderNeighbourhood (n : ℕ) :
    IsNoetherianSpace (closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n)) :=
  isNoetherian_closedSubfunctor B S hS X hX
    (nthOrderNeighbourhood B S hS X Z n).2

omit hX in
/-- A morphism between objects of `Dᵇ_coh(V)` comes from `Dᵇ(Coh(V))`. -/
private theorem exists_arrow_iso_cohDerived {V : AlgebraicSpaces B S hS} (hV : IsNoetherianSpace V)
    {A A' : D B S hS V} (hA : DbCoh V A) (hA' : DbCoh V A') (φ : A ⟶ A') :
    ∃ (K K' : DerivedCategory.Bounded (CoherentModules.{u, u} B S hS V.1 V.2)) (ψ : K ⟶ K'),
      Nonempty (Arrow.mk ((isCoherent.{u, u} B S hS V.1 V.2).ι.mapDerivedCategory.map ψ.hom) ≅
        Arrow.mk φ) := by
  have := isEquivalence_cohDerivedBoundedToDbCoh hV
  let G := cohDerivedBoundedToDbCoh hV
  let φ' : (⟨A, hA⟩ : (DbCoh V).FullSubcategory) ⟶ ⟨A', hA'⟩ := ObjectProperty.homMk φ
  let e := G.mapArrow.objObjPreimageIso (Arrow.mk φ')
  exact ⟨_, _, (G.mapArrow.objPreimage (Arrow.mk φ')).hom, ⟨(ObjectProperty.ι _).mapArrow.mapIso e⟩⟩

/-- The same for the objects with support in the closed subspace `Z`. -/
private theorem exists_arrow_iso_cohSupportedDerived {A A' : D B S hS X}
    (hA : DbCohSupported X (points Z) A) (hA' : DbCohSupported X (points Z) A') (φ : A ⟶ A') :
    ∃ (K K' : DerivedCategory.Bounded (cohSupported X (points Z)).FullSubcategory) (ψ : K ⟶ K'),
      Nonempty (Arrow.mk (((cohSupported X (points Z)).ι.mapDerivedCategory ⋙
        (isCoherent.{u, u} B S hS X.1 X.2).ι.mapDerivedCategory).map ψ.hom) ≅ Arrow.mk φ) := by
  have := isEquivalence_cohSupportedDerivedBoundedToDbCohSupported hX Z
  let G := cohSupportedDerivedBoundedToDbCohSupported hX (points Z)
  let φ' : (⟨A, hA⟩ : (DbCohSupported X (points Z)).FullSubcategory) ⟶ ⟨A', hA'⟩ :=
    ObjectProperty.homMk φ
  let e := G.mapArrow.objObjPreimageIso (Arrow.mk φ')
  exact ⟨_, _, (G.mapArrow.objPreimage (Arrow.mk φ')).hom, ⟨(ObjectProperty.ι _).mapArrow.mapIso e⟩⟩

/-- **Lemma 7.1 (2)** (`lem:towers-representatives-morphisms`).  Let `X` be a Noetherian algebraic
space and `Z` a closed subspace with infinitesimal neighbourhoods `iₙ : Zₙ ⟶ X`.  Every morphism `φ`
between objects of `Dᵇ_coh(X)` with support in `|Z|` is isomorphic to `R(iₙ)_*(φₙ)` for some `n` and
some morphism `φₙ` of `Dᵇ_coh(Zₙ)`.

Source statement: "Let $\varphi$ be a morphism of $D^b_{\operatorname{coh},W}(V)$.  Then
$\varphi$ is isomorphic to $\mathbf{R}(i_c)_\ast(\varphi_c)$ for some $c \geq 1$ and morphism
$\varphi_c$ of $D^b_{\operatorname{coh}}(V_c)$."

The space `Zₙ` is defined by `Iⁿ⁺¹`, so `n ≥ 0` here is the printed `c = n + 1 ≥ 1`.  The proof uses
AxiomMath's Tag 05RW (fractions of bounded complexes), Tag 07UK (a coherent module with support in
`|Z|` is annihilated by a power of `I`) and Tag 04CJ (direct images along closed immersions). -/
@[paper Lan26m "lem:towers-representatives-morphisms"]
theorem exists_arrow_iso_push_nthOrderNeighbourhood {A A' : D B S hS X}
    (hA : DbCohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) A)
    (hA' : DbCohSupported X (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) A') (φ : A ⟶ A') :
    ∃ (n : ℕ) (C C' : D B S hS (closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n)))
      (φn : C ⟶ C'), DbCoh _ C ∧ DbCoh _ C' ∧
        Nonempty (Arrow.mk ((push (nthOrderNeighbourhoodInclusion B S hS X Z n)).map φn) ≅
          Arrow.mk φ) := by
  obtain ⟨K, K', ψ, ⟨e⟩⟩ := exists_arrow_iso_cohSupportedDerived hX Z hA hA' φ
  obtain ⟨n, L, L', ψn, hL, hL', ⟨e'⟩⟩ := Functor.exists_arrow_iso_mapDerivedCategory_map
    (J := supportedPush hX Z) (fun _ _ ↦ essImage_supportedPush_mono hX Z)
    (exists_essImage_supportedPush hX Z) K.property K'.property ψ.hom
  have hZ := isNoetherianSpace_nthOrderNeighbourhood hX Z n
  refine ⟨n, _, _, (isCoherent.{u, u} B S hS _ _).ι.mapDerivedCategory.map ψn,
    ((cohDerivedBoundedToDbCoh hZ).obj ⟨L, hL⟩).property,
    ((cohDerivedBoundedToDbCoh hZ).obj ⟨L', hL'⟩).property, ⟨?_⟩⟩
  exact Arrow.isoOfNatIso (supportedPushDerivedIso hX Z n).symm (Arrow.mk ψn) ≪≫
    ((cohSupported X (points Z)).ι.mapDerivedCategory ⋙
      (isCoherent.{u, u} B S hS X.1 X.2).ι.mapDerivedCategory).mapArrow.mapIso e' ≪≫ e

/-- A morphism of `Dᵇ(Coh(Zₙ))` with zero direct image in `D(𝒪_X)` has zero image in
`D(Coh_Z(X))`. -/
private theorem supportedPush_map_eq_zero (n : ℕ)
    {K K' : DerivedCategory.Bounded (CoherentModules.{u, u} B S hS _
      (closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n)).2)} (ψ : K ⟶ K')
    (h : (push (nthOrderNeighbourhoodInclusion B S hS X Z n)).map
      ((isCoherent.{u, u} B S hS _ _).ι.mapDerivedCategory.map ψ.hom) = 0) :
    (supportedPush hX Z n).mapDerivedCategory.map ψ.hom = 0 := by
  have := isEquivalence_cohSupportedDerivedBoundedToDbCohSupported hX Z
  let G := cohSupportedDerivedBoundedToDbCohSupported hX (points Z)
  let ψ' := (supportedPush hX Z n).mapDerivedCategoryBounded.map ψ
  have h' : G.map ψ' = 0 := ObjectProperty.hom_ext _ (Arrow.eq_zero_of_iso
    (Arrow.isoOfNatIso (supportedPushDerivedIso hX Z n).symm (Arrow.mk ψ.hom)) h)
  exact congrArg (·.hom) (G.map_injective (h'.trans (G.map_zero _ _).symm))

/-- **Lemma 7.1 (3)** (`lem:towers-representatives-zero`).  Let `X` be a Noetherian algebraic space
and `Z` a closed subspace with infinitesimal neighbourhoods `iₙ : Zₙ ⟶ X`.  If a morphism `φ` of
`Dᵇ_coh(Zₙ)` has `R(iₙ)_*(φ) = 0`, then its direct image along `Zₙ ⟶ Zₘ` is zero for some `m ≥ n`.

Source statement: "Let $c \geq 1$ be an integer and $\varphi_c$ a morphism of
$D^b_{\operatorname{coh}}(V_c)$ with $\mathbf{R}(i_c)_\ast(\varphi_c) = 0$.  Then there exists
$c^\prime \geq c$ with $\mathbf{R}(i_{cc^\prime})_\ast(\varphi_c) = 0$."

The space `Zₙ` is defined by `Iⁿ⁺¹`, so `n ≥ 0` here is the printed `c = n + 1 ≥ 1`. -/
@[paper Lan26m "lem:towers-representatives-zero"]
theorem exists_push_nthOrderNeighbourhoodMap_eq_zero (n : ℕ)
    {C C' : D B S hS (closedSubspaceSpace B S hS X (nthOrderNeighbourhood B S hS X Z n))}
    (hC : DbCoh _ C) (hC' : DbCoh _ C') (φ : C ⟶ C')
    (hφ : (push (nthOrderNeighbourhoodInclusion B S hS X Z n)).map φ = 0) :
    ∃ (m : ℕ) (h : n ≤ m), (push (nthOrderNeighbourhoodMap Z h)).map φ = 0 := by
  have hZ := isNoetherianSpace_nthOrderNeighbourhood hX Z
  obtain ⟨K, K', ψ, ⟨e⟩⟩ := exists_arrow_iso_cohDerived (hZ n) hC hC' φ
  have h₁ : (supportedPush hX Z n).mapDerivedCategory.map ψ.hom = 0 :=
    supportedPush_map_eq_zero hX Z n ψ (Arrow.eq_zero_of_iso
      ((push (nthOrderNeighbourhoodInclusion B S hS X Z n)).mapArrow.mapIso e.symm) hφ)
  obtain ⟨m, hm, h⟩ := Functor.exists_mapDerivedCategory_map_eq_zero
    (J := supportedPush hX Z)
    (fun _ _ ↦ essImage_supportedPush_mono hX Z) (exists_essImage_supportedPush hX Z) n
    K.property K'.property ψ.hom h₁
  refine ⟨m, hm, Arrow.eq_zero_of_iso ((push (nthOrderNeighbourhoodMap Z hm)).mapArrow.mapIso e) ?_⟩
  have hi := isClosedImmersion_nthOrderNeighbourhoodMap Z hm
  let T := cohPush (hZ m).2.2 (nthOrderNeighbourhoodMap Z hm) hi
  have : T.Additive := additive_cohPush _ _ hi
  have : PreservesFiniteLimits T := preservesFiniteLimits_cohPush _ _ hi
  have : PreservesFiniteColimits T := preservesFiniteColimits_cohPush _ _ hi
  have hT : T ⋙ supportedPush hX Z m ≅ supportedPush hX Z n :=
    Functor.fullyFaithfulCancelRight (cohSupported X (points Z)).ι
      (cohPushCompIso hX.2.2 (nthOrderNeighbourhoodInclusion B S hS X Z m)
        (isClosedImmersion_nthOrderNeighbourhoodInclusion Z m) (hZ m).2.2 _ hi
        (isClosedImmersion_nthOrderNeighbourhoodInclusion Z n)
        (nthOrderNeighbourhoodMap_comp_inclusion Z hm))
  have h₂ := h T ⟨hT⟩
  exact Arrow.eq_zero_of_iso (Arrow.isoOfNatIso (cohPushDerivedIso _ _ hi) (Arrow.mk ψ.hom))
    ((congrArg (isCoherent.{u, u} B S hS _ _).ι.mapDerivedCategory.map h₂).trans
      (Functor.map_zero _ _ _))

end DCAG.AlgebraicSpace
