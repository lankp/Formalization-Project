/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.DbCoh
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.InfinitesimalNeighbourhood
public import Preliminaries.Tags.Attribute

import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.Support
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Modules
import Preliminaries.DerivedCategories.SerreSubcategoryPlus

/-!
# The bounded derived category of coherent modules with support in a closed subset

Let `V` be a Noetherian algebraic space and `W ⊆ |V|` the support of `𝒪_V/I` for an ideal sheaf
`I`.  The canonical functor $D^b(\operatorname{Coh}_W(V)) \to D^b_{\operatorname{coh},W}(V)$ is an
equivalence.

## Main definitions

* `DCAG.AlgebraicSpace.cohSupportedDerivedBoundedToDbCohSupported`: the canonical functor.

## Main results

* `DCAG.AlgebraicSpace.isEquivalence_cohSupportedDerivedBoundedToDbCohSupported`: it is an
  equivalence.

## References

* [Lan26m] Lemma 7.1 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07UK, 07UL, 0FCL.

## Tags

coherent module, support, derived category
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V : AlgebraicSpaces B S hS}

/-- The functor `Dᵇ(Coh_W(V)) ⥤ Dᵇ(Coh(V))` induced by the inclusion of the coherent modules
supported on `W`. -/
def cohSupportedDerivedBounded (V : AlgebraicSpaces B S hS) (W : Set (Pts V)) :
    DerivedCategory.Bounded (cohSupported V W).FullSubcategory ⥤
      DerivedCategory.Bounded (CoherentModules.{u, u} B S hS V.1 V.2) :=
  ObjectProperty.lift _ (DerivedCategory.Bounded.ι ⋙ (cohSupported V W).ι.mapDerivedCategory)
    fun K ↦ ⟨(DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).1
        ((DerivedCategoryB.isBoundedBelow_mapDerivedCategory_obj_iff _ K.obj).2
          ((DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2 K.property.1)),
      (DerivedCategoryB.isBoundedAbove_iff_exists_isLE _).1
        ((DerivedCategoryB.isBoundedAbove_mapDerivedCategory_obj_iff _ K.obj).2
          ((DerivedCategoryB.isBoundedAbove_iff_exists_isLE _).2 K.property.2))⟩

/-- For a Noetherian algebraic space `V`, the image in `D(𝒪_V)` of a bounded complex `K` of coherent
modules is supported on `W` if and only if the cohomology modules of `K` are. -/
theorem supp_cohDerivedBoundedToDbCoh_subset_iff (hV : IsNoetherianSpace V) (W : Set (Pts V))
    (K : DerivedCategory.Bounded (CoherentModules.{u, u} B S hS V.1 V.2)) :
    supp V ((cohDerivedBoundedToDbCoh hV).obj K).obj ⊆ W ↔
      ∀ i, cohSupported V W ((DerivedCategory.homologyFunctor _ i).obj K.obj) := by
  have := supportedModules_isSerreClass B S hS V W
  refine Set.iUnion_subset_iff.trans (forall_congr' fun i ↦ ?_)
  exact (supportedModules B S hS V W).prop_iff_of_iso
    (((isCoherent.{u, u} B S hS V.1 V.2).ι.mapDerivedCategoryHomologyIso i).app K.obj)

/-- The canonical functor `Dᵇ(Coh_W(V)) ⥤ Dᵇ_{coh,W}(V)` for a Noetherian algebraic space `V` and
`W ⊆ |V|`. -/
def cohSupportedDerivedBoundedToDbCohSupported (hV : IsNoetherianSpace V) (W : Set (Pts V)) :
    DerivedCategory.Bounded (cohSupported V W).FullSubcategory ⥤
      (DbCohSupported V W).FullSubcategory :=
  (DbCohSupported V W).lift
    (cohSupportedDerivedBounded V W ⋙ cohDerivedBoundedToDbCoh hV ⋙ ObjectProperty.ι _)
    fun K ↦ ⟨((cohDerivedBoundedToDbCoh hV).obj _).property,
      (supp_cohDerivedBoundedToDbCoh_subset_iff hV W _).2 fun i ↦
        (cohSupported V W).prop_of_iso
          (((cohSupported V W).ι.mapDerivedCategoryHomologyIso i).app K.obj).symm
          ((DerivedCategory.homologyFunctor _ i).obj K.obj).property⟩

/-- On a Noetherian algebraic space, a monomorphism from a coherent module with support in a closed
subspace stays a monomorphism after composition with a morphism to such a module, by the Artin-Rees
lemma. -/
private theorem exists_mono_comp_cohSupported (hV : IsNoetherianSpace V)
    (Z : ClosedSubspaces B S hS V.1) ⦃G F : CoherentModules.{u, u} B S hS V.1 V.2⦄ (k : G ⟶ F)
    (_ : Mono k) (hG : cohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) G) :
    ∃ (F' : CoherentModules.{u, u} B S hS V.1 V.2) (g : F ⟶ F'),
      cohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) F' ∧ Mono (k ≫ g) := by
  have : Fact (HasEtaleLocalProperty B S hS V.1 fun U : Scheme.{u} ↦ IsLocallyNoetherian U) :=
    ⟨hV.2.2⟩
  obtain ⟨N, n, _, hN, h⟩ := exists_mono_cokernel_cohSupported hV Z k hG
  refine ⟨cokernel n, cokernel.π n, hN, Preadditive.mono_of_cancel_zero _ fun b hb ↦ ?_⟩
  have ha : Abelian.monoLift n (b ≫ k) (by simpa using hb) ≫ n = b ≫ k := Abelian.monoLift_comp ..
  exact (cancel_mono k).1 (by rw [← ha, h _ b ha, zero_comp, zero_comp])

/-- **Lemma 7.1 (1)** (`lem:towers-representatives-equivalence`).  Let `V` be a Noetherian algebraic
space and `W ⊆ |V|` the point set of a closed subspace `Z`.  The canonical functor
`Dᵇ(Coh_W(V)) ⥤ Dᵇ_{coh,W}(V)` is an equivalence.

Source statement: "Let $V$ be a Noetherian algebraic space, $\mathcal{I} \subseteq \mathcal{O}_V$
an ideal, and $W \subseteq |V|$ the support of $\mathcal{O}_V/\mathcal{I}$.  Denote by
$\operatorname{Coh}_W(V)$ the category of coherent $\mathcal{O}_V$-modules with support in $W$.
[…]  The canonical functor
$D^b(\operatorname{Coh}_W(V)) \to D^b_{\operatorname{coh},W}(V)$ is an equivalence."

The ideal is given by the closed subspace `Z` which it defines, whose point set is the support of
`𝒪_V/I`.  The proof uses AxiomMath's Tag 0FCL for the opposite categories, and its Tags 07UK and
07UL in `DCAG.AlgebraicSpace.exists_mono_cokernel_cohSupported`. -/
@[paper Lan26m "lem:towers-representatives-equivalence"]
theorem isEquivalence_cohSupportedDerivedBoundedToDbCohSupported (hV : IsNoetherianSpace V)
    (Z : ClosedSubspaces B S hS V.1) :
    (cohSupportedDerivedBoundedToDbCohSupported hV
      (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))).IsEquivalence := by
  set W := Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)
  obtain ⟨_, _, h⟩ := ObjectProperty.full_faithful_essImage_bounded_mapDerivedCategory
    (P := cohSupported V W) (exists_mono_comp_cohSupported hV Z)
  have := isEquivalence_cohDerivedBoundedToDbCoh hV
  have : (cohSupportedDerivedBounded V W).Full :=
    Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)
  have : (cohSupportedDerivedBounded V W).Faithful :=
    Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)
  have : (cohSupportedDerivedBoundedToDbCohSupported hV W).Full :=
    Functor.Full.of_comp_faithful_iso (ObjectProperty.liftCompιIso _ _ _)
  have : (cohSupportedDerivedBoundedToDbCohSupported hV W).Faithful :=
    Functor.Faithful.of_comp_iso (ObjectProperty.liftCompιIso _ _ _)
  have : (cohSupportedDerivedBoundedToDbCohSupported hV W).EssSurj := ⟨fun K ↦ by
    obtain ⟨Y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := cohDerivedBoundedToDbCoh hV)
      ⟨K.obj, K.property.1⟩
    have e' := (ObjectProperty.ι _).mapIso e
    obtain ⟨Y', ⟨e''⟩⟩ := (h Y.obj).2 ⟨Y.property,
      (supp_cohDerivedBoundedToDbCoh_subset_iff hV W Y).1
        ((supp_eq_of_iso e').trans_subset K.property.2)⟩
    exact ⟨Y', ⟨ObjectProperty.isoMk _
      ((isCoherent.{u, u} B S hS V.1 V.2).ι.mapDerivedCategory.mapIso e'' ≪≫ e')⟩⟩⟩
  exact { }

end DCAG.AlgebraicSpace
