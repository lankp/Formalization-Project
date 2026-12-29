/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatBaseChange
public import TriangulatedCategories.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.SingleModule
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.ClosedSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.FlatPullback
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SupportDevissage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.UnitTensor
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Cube
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Properness.PreservesPerfect
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Generation
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureCone
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.BoundedBelow
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperShriekPullback
import TriangulatedCategories.ConservativeFunctor

/-!
# Flat morphisms that are isomorphisms over a closed subspace

Let `q : Y' ⟶ Y` be a flat morphism of Noetherian algebraic spaces and `i : Z ⟶ Y` a closed
immersion such that the base change of `q` along `i` is an isomorphism, that is, `i` factors through
a closed immersion `i' : Z ⟶ Y'` and `Z = Y' ×_Y Z`.  Then `Lq^*` restricts to an equivalence
between the bounded coherent complexes supported in the image of `i` and those supported in the
image of `i'`.

The cone `K` of the unit `𝒪_Y ⟶ Rq_*𝒪_{Y'}` satisfies `Li^*K = 0`, and the unit is an isomorphism at
the complexes supported in the image of `i`.

## Main results

* `DCAG.DirectImageLocalization.isIso_unit_app_of_dbCohSupported`: the unit.
* `DCAG.DirectImageLocalization.isEquivalenceOn_pull_of_isPullback`: the equivalence.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, the proof of
  Proposition 5.4 (1).

## Tags

flat base change, support, equivalence of derived categories, dévissage
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries DCAG.Equivalence
  DCAG.Examples.Elliptic DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y Y' Z : AlgebraicSpaces B S hS} {q : Y' ⟶ Y} {i : Z ⟶ Y} {i' : Z ⟶ Y'}

/-- For a flat morphism `q : Y' ⟶ Y` of Noetherian algebraic spaces, `Lq^*` maps the objects of
`D^b_coh(Y)` supported in `T` to objects of `D^b_coh(Y')` supported in `|q|⁻¹(T)`. -/
theorem dbCohSupported_le_inverseImage_pull_of_isFlatHom (hY : IsNoetherianSpace Y)
    (hY' : IsNoetherianSpace Y') (hq : IsFlatHom q) (T : Set (Pts Y)) :
    DbCohSupported Y T ≤ (DbCohSupported Y' (ptsMap q ⁻¹' T)).inverseImage (pull q) := by
  rintro E ⟨hE, hs⟩
  obtain ⟨hE', n, hn⟩ := (Invariance.dbCoh_iff_dminusCoh_and_isGE hY E).1 hE
  exact ⟨(Invariance.dbCoh_iff_dminusCoh_and_isGE hY' _).2 ⟨dminusCoh_pull _ hY' hY E hE', n,
    (isLE_and_isGE_pull_of_isFlatHom hq (BaseChange.dqc_of_dminusCoh hE') n).2.2 hn⟩,
    supp_pull_subset _ hs⟩

/-- The identity satisfies `𝒪_Z ≅ R𝟙_*𝒪_Z`. -/
private theorem isIso_structureUnit_id (Z : AlgebraicSpaces B S hS) :
    IsIso (structureUnit (𝟙 Z)) := by
  rw [structureUnit]
  infer_instance

/-- If the base change of the flat morphism `q` along `i` is the identity, then `Li^*` of the unit
`𝒪_Y ⟶ Rq_*𝒪_{Y'}` is an isomorphism. -/
private theorem isIso_pull_map_structureUnit (sq : IsPullback i' (𝟙 Z) q i) (hq : IsFlatHom q)
    (hqc : IsQuasiCompact B S hS q.hom) (hqs : IsQuasiSeparated B S hS q.hom) :
    IsIso ((pull i).map (structureUnit q)) := by
  have h := structureUnit_baseChange (f := q) (g := i) sq.w
  have := isIso_smallEtaleDerivedBaseChangeMap_of_isFlat sq hqc hqs hq _
    (Dqc_structureObj Y')
  have := isIso_structureUnit_id Z
  have h₁ := IsIso.of_isIso_fac_right h
  exact h₁

/-- Under the same hypotheses, `K ⊗^L Ri_*G = 0` for `G ∈ D_qc(Z)` and a cone `K` of the unit
`𝒪_Y ⟶ Rq_*𝒪_{Y'}`, by the projection formula. -/
private theorem isZero_tensorObj_push (sq : IsPullback i' (𝟙 Z) q i) (hq : IsFlatHom q)
    (hqc : IsQuasiCompact B S hS q.hom) (hqs : IsQuasiSeparated B S hS q.hom)
    (hi : IsProperHom i) {K : D B S hS Y} {k : (push q).obj (structureObj Y') ⟶ K}
    {d : K ⟶ (structureObj Y)⟦(1 : ℤ)⟧}
    (hK : Triangle.mk (structureUnit q) k d ∈ distTriang _) {G : D B S hS Z} (hG : Dqc Z G) :
    IsZero (tensorObj K ((push i).obj G)) := by
  have hKq : Dqc Y K := by
    have := isClosedUnderIsomorphisms_dqc Y
    exact (Dqc Y).ext_of_isTriangulatedClosed₃ _ hK (Dqc_structureObj Y)
      (qcohDerived_derivedModulePushforward_obj B S hS q hqc hqs _ (Dqc_structureObj Y'))
  have := isIso_pull_map_structureUnit sq hq hqc hqs
  have h₀ : IsZero ((pull i).obj K) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((pull i).map_distinguished _ hK)).2 this
  have := isIso_projectionFormulaMap i hi hG hKq
  exact (((push i).map_isZero (((tensor Z).obj G).map_isZero h₀)).of_iso
    (asIso (smallEtaleProjectionFormulaMap B S hS i G K))).of_iso
      (((tensorBraiding Y).app K).app ((push i).obj G))

/-- **The unit.**  Let `q : Y' ⟶ Y` be a flat, quasi-compact and quasi-separated morphism to a
Noetherian algebraic space and `i : Z ⟶ Y` a closed immersion such that the base change of `q` along
`i` is the identity.  The unit `D ⟶ Rq_*Lq^*D` is an isomorphism for `D ∈ D^b_coh(Y)` supported in
the image of `i`. -/
theorem isIso_unit_app_of_dbCohSupported (hY : IsNoetherianSpace Y)
    (sq : IsPullback i' (𝟙 Z) q i) (hq : IsFlatHom q) (hqc : IsQuasiCompact B S hS q.hom)
    (hqs : IsQuasiSeparated B S hS q.hom) (hi : IsClosedImmersion B S hS i.hom) {E : D B S hS Y}
    (hE : DbCohSupported Y (Set.range (ptsMap i)) E) : IsIso ((pullPushAdj q).unit.app E) := by
  have hip := isProper_of_isClosedImmersion B S hS Z.2 Y.2 i.hom hi
  have hZ := BaseChange.isNoetherianSpace_of_isProperHom i hY hip
  obtain ⟨K, k, d, hK⟩ := distinguished_cocone_triangle (structureUnit q)
  have := RelativelyQuasiPerfect.tensorObj_isTriangulated K
  have := (Functor.isTriangulated_and_isSaturated_kernel ((tensor Y).obj K)).1
  have h : DbCohSupported Y (Set.range (ptsMap i)) ≤ ((tensor Y).obj K).kernel :=
    dbCohSupported_range_le_of_forall_push_single hY i hi _ fun G hG ↦
      isZero_tensorObj_push sq hq hqc hqs hip hK ((BaseChange.dbCoh_iff_of_isNoetherian hZ _).2
          (BaseChange.dbCohC_singleFunctor_obj hG)).1.2
  obtain ⟨b, c, hT⟩ := exists_distinguished_unit_app_tensorObj q hqc hqs hK hE.1.1.2
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (h E hE)

/-- The functor `Lq^*` is fully faithful on the objects at which the unit is an isomorphism. -/
private theorem bijective_pull_map {E F : D B S hS Y} (hF : IsIso ((pullPushAdj q).unit.app F)) :
    Function.Bijective ((pull q).map : (E ⟶ F) → _) := by
  have h : ((pullPushAdj q).homEquiv E ((pull q).obj F)) ∘ (pull q).map =
      (asIso ((pullPushAdj q).unit.app F)).homToEquiv (Z := E) := by
    ext φ
    simp [Adjunction.homEquiv_unit]
  exact (Equiv.comp_bijective _ _).1 (h ▸ Equiv.bijective _)

/-- Flat base change for the square with sides `q` and `i`: `Lq^*Ri_*G ≅ Ri'_*G` for
`G ∈ D_qc(Z)`. -/
private noncomputable def pullPushIso (sq : IsPullback i' (𝟙 Z) q i) (hq : IsFlatHom q)
    (hi : IsProperHom i) {G : D B S hS Z} (hG : Dqc Z G) :
    (pull q).obj ((push i).obj G) ≅ (push i').obj G :=
  have : IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS i q i' (𝟙 Z) sq.flip.w G) :=
    BaseChange.flatBaseChangePulled B S hS sq.flip (isQuasiCompact_of_isProper hi)
      (isQuasiSeparated_of_isProper hi) hq G hG
  asIso (smallEtaleDerivedModuleBaseChangeMap B S hS i q i' (𝟙 Z) sq.flip.w G) ≪≫
    (push i').mapIso ((smallEtaleDerivedModulePullbackIdIso B S hS Z).app G)

/-- The direct image of an object of `D^b_coh(Z)` along a closed immersion `i : Z ⟶ Y` lies in
`D^b_coh(Y)` and is supported in the image of `i`. -/
private theorem dbCohSupported_push_of_isClosedImmersion (hY : IsNoetherianSpace Y)
    (hi : IsClosedImmersion B S hS i.hom) {G : D B S hS Z} (hG : DbCoh Z G) :
    DbCohSupported Y (Set.range (ptsMap i)) ((push i).obj G) := by
  rw [← Set.image_univ]
  exact BaseChange.dbCohSupported_push_of_isProper i hY
    (isProper_of_isClosedImmersion B S hS Z.2 Y.2 i.hom hi) isClosed_univ ⟨hG, Set.subset_univ _⟩

/-- For a pullback square, the image of the base change `i` of `t` along `f` is the inverse image of
the image of `t` ([Stacks, Tag 03H4]). -/
theorem range_ptsMap_of_isPullback {Z Y V X : AlgebraicSpaces B S hS} {i : Z ⟶ Y} {g : Z ⟶ V}
    {f : Y ⟶ X} {t : V ⟶ X} (sq : IsPullback i g f t) {W : Set (Pts X)}
    (hW : Set.range (ptsMap t) = W) : Set.range (ptsMap i) = ptsMap f ⁻¹' W := by
  have h := preimage_image_pointsMap_of_isPullback B S hS
    (AlgebraicSpaces.isPullback_hom B S hS sq).flip Set.univ
  rw [Set.image_univ, Set.preimage_univ, Set.image_univ] at h
  exact h.symm.trans (congrArg _ hW)

/-- **The equivalence.**  Let `q : Y' ⟶ Y` be a flat morphism of Noetherian algebraic spaces, and
`i : Z ⟶ Y` and `i' : Z ⟶ Y'` closed immersions such that the base change of `q` along `i` is the
identity, with `i'` as the projection to `Y'`.  Then `Lq^*` restricts to an equivalence between the
objects of `D^b_coh(Y)` supported in the image of `i` and the objects of `D^b_coh(Y')` supported in
the image of `i'`. -/
theorem isEquivalenceOn_pull_of_isPullback (hY : IsNoetherianSpace Y) (hY' : IsNoetherianSpace Y')
    (sq : IsPullback i' (𝟙 Z) q i) (hq : IsFlatHom q) (hi : IsClosedImmersion B S hS i.hom)
    (hi' : IsClosedImmersion B S hS i'.hom) :
    IsEquivalenceOn (DbCohSupported Y (Set.range (ptsMap i)))
      (DbCohSupported Y' (Set.range (ptsMap i'))) (pull q) := by
  have hqc := isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal Y.2 hY.2.1 hY'.1
    q.hom
  have hqs := isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal
    Y'.2 hY'.2.1 q.hom
  have hm (E : D B S hS Y) (hE : DbCohSupported Y (Set.range (ptsMap i)) E) :
      DbCohSupported Y' (Set.range (ptsMap i')) ((pull q).obj E) := by
    rw [range_ptsMap_of_isPullback sq rfl]
    exact dbCohSupported_le_inverseImage_pull_of_isFlatHom hY hY' hq _ E hE
  have hip := isProper_of_isClosedImmersion B S hS Z.2 Y.2 i.hom hi
  have hZ := BaseChange.isNoetherianSpace_of_isProperHom i hY hip
  have hff : FullyFaithfulOn (DbCohSupported Y (Set.range (ptsMap i)))
      (DbCohSupported Y' (Set.range (ptsMap i'))) (pull q) :=
    fullyFaithfulOn_of_bijective hm fun _ _ _ hF ↦
      bijective_pull_map (isIso_unit_app_of_dbCohSupported hY sq hq hqc hqs hi hF)
  have := isTriangulated_dbCohSupported Y (Set.range (ptsMap i))
  have := isTriangulated_dbCohSupported Y' (Set.range (ptsMap i'))
  let Φ := (DbCohSupported Y' (Set.range (ptsMap i'))).lift
    ((DbCohSupported Y (Set.range (ptsMap i))).ι ⋙ pull q) fun X ↦ hm X.obj X.property
  have : Φ.Full := hff.choose_spec.1
  have : Φ.Faithful := hff.choose_spec.2
  have := (Φ.faithful_and_isTriangulated_essImage).2
  have h := dbCohSupported_range_le_of_forall_push_single hY' i' hi'
    (Φ.essImage.map (DbCohSupported Y' (Set.range (ptsMap i'))).ι) fun G hG ↦ by
      have hG' := (BaseChange.dbCoh_iff_of_isNoetherian hZ _).2
        (BaseChange.dbCohC_singleFunctor_obj hG)
      refine ⟨Φ.obj ⟨_, dbCohSupported_push_of_isClosedImmersion hY hi hG'⟩,
        Φ.obj_mem_essImage _, ⟨pullPushIso sq hq hip hG'.1.2⟩⟩
  refine isEquivalenceOn_of_fullyFaithfulOn hff fun E hE ↦ ?_
  obtain ⟨X, ⟨A, ⟨a⟩⟩, ⟨e⟩⟩ := h E hE
  exact ⟨A.obj, A.property, ⟨e.symm ≪≫
    (DbCohSupported Y' (Set.range (ptsMap i'))).ι.mapIso a.symm⟩⟩

end DCAG.DirectImageLocalization
