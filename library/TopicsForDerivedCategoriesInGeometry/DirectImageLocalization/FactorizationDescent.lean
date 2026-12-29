/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.PhantomCriterion
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Basic
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PushComp
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.PullbackPushforward
import Preliminaries.Categories.Adjunction.SplitUnit
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatPullbackEquivalence
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.IsoTransport

/-!
# Descent of factorizations through objects killed by the direct image

Let `f : Y ⟶ X` be a proper morphism with `𝒪_X ≅ Rf_*𝒪_Y`.  The functor `Φ^T_f` is fully faithful if
and only if every morphism killed by `Rf_*` factors through an object killed by `Rf_*`.  Such a
factorization on a space `Y'` proper over `Y` gives one on `Y` if the unit of `Y' ⟶ Y` has a left
inverse.  In particular, the property that `Φ^T_f` is fully faithful is invariant under isomorphisms
of `Y` over `X`.

## Main results

* `DCAG.DirectImageLocalization.exists_comp_eq_of_pull`: the descent of a factorization.
* `DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_iso`: the invariance under
  isomorphisms.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, proof of Lemma 5.5.

## Tags

derived direct image, Verdier quotient, fully faithful, descent
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' Y Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {T : Set (Pts X)}

/-- Let `q : Y' ⟶ Y` be proper with `q ≫ f = p ≫ g`, and `α : E ⟶ F` a morphism of
`D^b_{coh,|f|⁻¹(T)}(Y)` such that the unit `F ⟶ Rq_*Lq^*F` has a left inverse.  If `Lq^*α` factors
through a bounded coherent object with support over `T` that is killed by `Rp_*`, then `α` factors
through an object killed by `Rf_*`. -/
theorem exists_comp_eq_of_pull (hY : IsNoetherianSpace Y) (hT : IsClosed T) {q : Y' ⟶ Y}
    (hq : IsProperHom q) {p : Y' ⟶ X'} {g : X' ⟶ X} (w : q ≫ f = p ≫ g)
    {E F : (DbCohSupported Y (ptsMap f ⁻¹' T)).FullSubcategory} (α : E ⟶ F)
    [IsSplitMono ((pullPushAdj q).unit.app F.obj)] {C : D B S hS Y'}
    (hC : DbCohSupported Y' (ptsMap q ⁻¹' (ptsMap f ⁻¹' T)) C) (hC₀ : IsZero ((push p).obj C))
    {γ : (pull q).obj E.obj ⟶ C} {β : C ⟶ (pull q).obj F.obj} (h : γ ≫ β = (pull q).map α.hom) :
    ∃ (K : _) (_ : supportedKernel f T K) (a : E ⟶ K) (b : K ⟶ F), a ≫ b = α := by
  obtain ⟨a, b, hab⟩ := (pullPushAdj q).exists_comp_eq_of_isSplitMono_unit_app α.hom h
  refine ⟨⟨_, dbCohSupported_push _ hY hq (hT.preimage (continuous_pointsMap B S hS f.hom)) _ hC⟩,
    ?_, ObjectProperty.homMk a, ObjectProperty.homMk b, ObjectProperty.hom_ext _ hab⟩
  have : (push g).PreservesZeroMorphisms :=
    have := (pullPushAdj g).isRightAdjoint
    Functor.preservesZeroMorphisms_of_isRightAdjoint _
  exact ((push g).map_isZero hC₀).of_iso ((BaseChange.canonicalPushComp q f).symm.app C ≪≫
    (eqToIso (congrArg push w)).app C ≪≫ (BaseChange.canonicalPushComp p g).app C)

/-- The property that `Φ^T_f` is fully faithful depends only on the isomorphism class of `Y` over
`X`. -/
theorem full_and_faithful_quotientPush_of_iso {f' : Y' ⟶ X} (i : Y' ≅ Y) (w : i.hom ≫ f = f')
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hf' : IsProperHom f')
    (h : IsStructureUnitIso f) (h' : IsStructureUnitIso f') (hT : IsClosed T)
    (H : (quotientPush f' hX hf' hT).Full ∧ (quotientPush f' hX hf' hT).Faithful) :
    (quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful := by
  subst w
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hY' := BaseChange.isNoetherianSpace_of_isProperHom _ hX hf'
  rw [full_and_faithful_quotientPush_iff hX hf h hT]
  intro E F α hα
  have hs : ptsMap (i.hom ≫ f) ⁻¹' T = ptsMap i.hom ⁻¹' (ptsMap f ⁻¹' T) := by
    ext y
    exact iff_of_eq (congrArg (· ∈ T) (congrFun (pointsMap_comp B S hS _ i.hom.hom f.hom) y))
  have hi := dbCohSupported_le_inverseImage_pull_of_isFlatHom hY hY'
    (Openness.isFlatHom_of_iso i) (ptsMap f ⁻¹' T)
  have hu : IsIso (pullPushAdj i.hom).unit := inferInstance
  have h₀ := (pullPushAdj i.hom).map_map_eq_zero (BaseChange.canonicalPushComp i.hom f) hα
  obtain ⟨K, hK, γ, β, h₁⟩ := (full_and_faithful_quotientPush_iff hX hf' h' hT).1 H
    ⟨_, hs ▸ hi _ E.property⟩ ⟨_, hs ▸ hi _ F.property⟩
    (ObjectProperty.homMk ((pull i.hom).map α.hom)) h₀
  have hq : IsProperHom i.hom :=
    have : IsIso i.hom.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map i.hom))
    isProper_of_isIso B S hS i.hom.hom
  exact exists_comp_eq_of_pull hY hT hq (Category.comp_id _).symm α (hs ▸ K.property) hK
    (congrArg (·.hom) h₁)

end DCAG.DirectImageLocalization
