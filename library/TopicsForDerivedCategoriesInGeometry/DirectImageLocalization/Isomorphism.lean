/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Composition
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.IsoTransport

/-!
# The localization of the direct image along isomorphisms

For the identity of a Noetherian algebraic space `X` and a closed subset `T` of `|X|`, the kernel of
`R(id)_*` on `D^b_{coh,T}(X)` consists of the zero objects, and `Φ^T_id` is an equivalence.
Consequently, for a proper morphism `p : Z ⟶ X` with `𝒪_X ≅ Rp_*𝒪_Z` such that `Lp^*` preserves
bounded coherent complexes supported over `T`, the functor `Φ^T_p` is an equivalence.  Moreover,
whether `Φ^T_f` is fully faithful depends only on the isomorphism class of `f` over `X`.

## Main results

* `DCAG.DirectImageLocalization.isEquivalence_quotientPush_id`: the identity.
* `DCAG.DirectImageLocalization.IsStructureUnitIso.isEquivalence_quotientPush`: the
  consequence.
* `DCAG.DirectImageLocalization.full_and_faithful_quotientPush_congr`: isomorphic morphisms.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemmas 3.15 and 4.6.

## Tags

derived direct image, Verdier quotient, equivalence
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform Pretriangulated

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Z : AlgebraicSpaces B S hS}
  (hX : IsNoetherianSpace X) {T : Set (Pts X)} (hT : IsClosed T)

/-- The functor `R(id)_* : D^b_{coh,T}(X) ⥤ D^b_{coh,T}(X)` is an equivalence. -/
theorem isEquivalence_supportedPush_id (hi : IsProperHom (𝟙 X)) :
    (supportedPush (𝟙 X) hX hi hT).IsEquivalence := by
  let i : push (𝟙 X) ≅ 𝟭 _ := (BaseChange.pullPseudofunctor B S hS).pushId X
  have e : supportedPush (𝟙 X) hX hi hT ⋙ (DbCohSupported X T).ι ≅
      (DbCohSupported X (ptsMap (𝟙 X) ⁻¹' T)).ι :=
    Functor.isoWhiskerLeft (DbCohSupported X (ptsMap (𝟙 X) ⁻¹' T)).ι i ≪≫ Functor.rightUnitor _
  have := Functor.Faithful.of_comp_iso e
  have := Functor.Full.of_comp_faithful_iso e
  have hs : (supportedPush (𝟙 X) hX hi hT).EssSurj := ⟨fun E ↦
    ⟨⟨E.obj, E.property.1, fun x hx ↦ by
      simpa only [Set.mem_preimage, ptsMap, ObjectProperty.FullSubcategory.id_hom,
        pointsMap_id, id] using E.property.2 hx⟩,
      ⟨ObjectProperty.isoMk _ (i.app E.obj)⟩⟩⟩
  exact { }

/-- The kernel of `R(id)_*` consists of the zero objects. -/
theorem isZero_of_supportedKernel_id
    {E : (DbCohSupported X (ptsMap (𝟙 X) ⁻¹' T)).FullSubcategory}
    (hE : supportedKernel (𝟙 X) T E) : IsZero E :=
  IsZero.of_full_of_faithful_of_isZero (DbCohSupported X _).ι E
    (IsZero.of_iso hE (((BaseChange.pullPseudofunctor B S hS).pushId X).app E.obj).symm)

/-- For the identity of a Noetherian algebraic space, the functor `Φ^T_id` is an equivalence. -/
theorem isEquivalence_quotientPush_id (hi : IsProperHom (𝟙 X)) :
    (quotientPush (𝟙 X) hX hi hT).IsEquivalence := by
  let K := supportedKernel (𝟙 X) T
  have hK : K.trW ≤ MorphismProperty.isomorphisms _ := fun _ _ s ⟨_, _, _, hd, hC⟩ ↦
    (Triangle.isZero₃_iff_isIso₁ _ hd).1 (isZero_of_supportedKernel_id hC)
  have := Functor.IsLocalization.for_id K.trW hK
  have : (toSupportedQuotient (𝟙 X) T).IsEquivalence := Functor.isEquivalence_of_iso
    ((Functor.leftUnitor _).symm ≪≫ Localization.compUniqFunctor (𝟭 _) (toSupportedQuotient _ T)
      K.trW)
  have := isEquivalence_supportedPush_id hX hT hi
  have := Functor.isEquivalence_of_iso (quotientPushIso (𝟙 X) hX hi hT).symm
  exact Functor.isEquivalence_of_comp_left (toSupportedQuotient (𝟙 X) T) _

/-- Let `p : Z ⟶ X` be a proper morphism to a Noetherian algebraic space with `𝒪_X ≅ Rp_*𝒪_Z`, and
let `T` be a closed subset of `|X|` such that `Lp^*` maps `D^b_{coh,T}(X)` into `D^b_coh(Z)`.  Then
`Φ^T_p` is an equivalence: Lemma 3.15 for `p` and the identity. -/
theorem IsStructureUnitIso.isEquivalence_quotientPush {p : Z ⟶ X} (h : IsStructureUnitIso p)
    (hp : IsProperHom p) (H : DbCohSupported X T ≤ (DbCoh Z).inverseImage (pull p)) :
    (quotientPush p hX hp hT).IsEquivalence := by
  have hi : IsProperHom (𝟙 X) := isProperHom_id X
  have hp' : IsProperHom (p ≫ 𝟙 X) := by rwa [Category.comp_id]
  have hq (q : Z ⟶ X) (hq : q = p) (hq' : IsProperHom q)
      (h' : (quotientPush q hX hq' hT).IsEquivalence) :
      (quotientPush p hX hp hT).IsEquivalence := by
    subst hq
    exact h'
  refine hq (p ≫ 𝟙 X) (Category.comp_id p) hp' ((h.quotientPush_comp_iff hX hp
    (fun E hE ↦ H E ⟨hE.1, fun x hx ↦ ?_⟩) hX hi hT).2.2
      (isEquivalence_quotientPush_id hX hT hi))
  simpa only [Set.mem_preimage, ptsMap, ObjectProperty.FullSubcategory.id_hom,
    pointsMap_id, id] using hE.2 hx

/-- An isomorphism `e : Z ≅ Y` satisfies `𝒪_Y ≅ Re_*𝒪_Z`. -/
theorem isStructureUnitIso_of_isomorphism {Y : AlgebraicSpaces B S hS} (e : Z ≅ Y) :
    IsStructureUnitIso e.hom := by
  have : IsIso (pullPushAdj e.hom).unit := inferInstance
  exact IsIso.comp_isIso' inferInstance
    ((push e.hom).mapIso (Elliptic.pullStructureIso e.hom)).isIso_hom

/-- Let `f : Y ⟶ X` and `g : Z ⟶ X` be proper morphisms to a Noetherian algebraic space and
`e : Z ≅ Y` an isomorphism over `X`.  Then `Φ^T_g` is fully faithful if and only if `Φ^T_f` is. -/
theorem full_and_faithful_quotientPush_congr {Y : AlgebraicSpaces B S hS} (e : Z ≅ Y) {f : Y ⟶ X}
    {g : Z ⟶ X} (h : e.hom ≫ f = g) (hf : IsProperHom f) (hg : IsProperHom g) :
    ((quotientPush g hX hg hT).Full ∧ (quotientPush g hX hg hT).Faithful) ↔
      (quotientPush f hX hf hT).Full ∧ (quotientPush f hX hf hT).Faithful := by
  subst h
  have he : IsIso e.hom.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.hom))
  exact ((isStructureUnitIso_of_isomorphism e).quotientPush_comp_iff
    (BaseChange.isNoetherianSpace_of_isProperHom f hX hf) (Space.isProper_of_isIso B S hS e.hom.hom)
    (fun _ hE ↦ Openness.dbCoh_pull_iso e hE.1) hX hf hT).1

end DCAG.DirectImageLocalization
