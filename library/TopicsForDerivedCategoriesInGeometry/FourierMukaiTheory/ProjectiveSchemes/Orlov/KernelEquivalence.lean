/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.Perfect.QcqsPerfectGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AmplePowers
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TwistHomShift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.SiblingFunctors.InclusionTriangulated
public import Preliminaries.DerivedCategories.Triangulated.Generators
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.TwistedStages
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.QuasiCoherentCoproducts

/-!
# Fourier–Mukai functors that agree with an equivalence on high twists

Let `X` and `Y` be proper schemes over a field, `𝓛` an ample invertible module on `X` and
`F : D_perf(X) ⥤ D_perf(Y)` an exact equivalence. If `E` is an object of `D_QCoh(X ×_k Y)` whose
Fourier–Mukai functor `Φ_E` is isomorphic to `F` on the full subcategory of the modules `𝓛^l`, `l`
large, then `Φ_E : D_QCoh(X) ⥤ D_QCoh(Y)` is an equivalence.

## Main results

* `AlgebraicGeometry.isEquivalence_fourierMukaiQCoh_of_twistPerfect`: the statement above.

## References

* [Bal09, Lemma 7.12]
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Ample DCAG.Duality
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A B : Over (Spec (.of k))} [IsProper A.hom] [IsProper B.hom]
  (L : A.left.Modules) [IsInvertibleModule A.left L]
  (F : PerfectDerivedCategory A.left ⥤ PerfectDerivedCategory B.left)
  (E : DerivedCategory (pullback A.hom B.hom).Modules)
  (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (pullback A.hom B.hom).Modules j).obj
    E).IsQuasicoherent)

omit [IsProper B.hom] in
/-- If `F` is fully faithful and `Φ_E` is isomorphic to it on the objects `𝓛^a` and `𝓛^b`,
compatibly with the morphisms `𝓛^a ⟶ 𝓛^b`, then `Φ_E` is bijective on these morphisms. -/
theorem bijective_map_fourierMukaiQCoh [F.Full] [F.Faithful] {a b : ℤ}
    (e : (F.obj (twistPerfect L a)).obj ≅
      (fourierMukai A.hom B.hom E).obj (twistPerfect L a).obj)
    (e' : (F.obj (twistPerfect L b)).obj ≅
      (fourierMukai A.hom B.hom E).obj (twistPerfect L b).obj)
    (he : ∀ α : twistPerfect L a ⟶ twistPerfect L b,
      (F.map α).hom ≫ e'.hom = e.hom ≫ (fourierMukai A.hom B.hom E).map α.hom) :
    Function.Bijective ((fourierMukaiQCoh A.hom B.hom E hE).map :
      (tensorPowQCoh L a ⟶ tensorPowQCoh L b) → _) := by
  refine ⟨fun g g' h ↦ ?_, fun g ↦ ?_⟩
  · let α : twistPerfect L a ⟶ twistPerfect L b := ObjectProperty.homMk g.hom
    let α' : twistPerfect L a ⟶ twistPerfect L b := ObjectProperty.homMk g'.hom
    have h' : (fourierMukai A.hom B.hom E).map α.hom = (fourierMukai A.hom B.hom E).map α'.hom :=
      congrArg (fun t ↦ t.hom) h
    have hα : F.map α = F.map α' := ObjectProperty.hom_ext _
      ((cancel_mono e'.hom).1 ((he α).trans ((congrArg (e.hom ≫ ·) h').trans (he α').symm)))
    exact ObjectProperty.hom_ext _
      (congrArg (fun t ↦ t.hom) (F.map_injective hα))
  · obtain ⟨α, hα⟩ := F.map_surjective (ObjectProperty.homMk (e.hom ≫ g.hom ≫ e'.inv) :
      F.obj (twistPerfect L a) ⟶ F.obj (twistPerfect L b))
    refine ⟨ObjectProperty.homMk α.hom, ObjectProperty.hom_ext _ ((cancel_epi e.hom).1 ?_)⟩
    refine (he α).symm.trans ?_
    rw [hα]
    exact (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (g.hom ≫ ·) e'.inv_hom_id).trans
        (Category.comp_id _))))

omit [IsProper B.hom] in
/-- If `F` is a full functor which commutes with the shifts, and `Φ_E` is isomorphic to it on the
objects `𝓛^a` and `𝓛^b`, then `Φ_E` is bijective on the morphisms `𝓛^a ⟶ 𝓛^b[n]` when the source is
zero. -/
theorem bijective_map_shift_fourierMukaiQCoh [F.CommShift ℤ] [F.Full] {a b n : ℤ}
    (e : (F.obj (twistPerfect L a)).obj ≅
      (fourierMukai A.hom B.hom E).obj (twistPerfect L a).obj)
    (e' : (F.obj (twistPerfect L b)).obj ≅
      (fourierMukai A.hom B.hom E).obj (twistPerfect L b).obj)
    (h : Subsingleton ((twistPerfect L a).obj ⟶ (twistPerfect L b).obj⟦n⟧)) :
    Function.Bijective ((fourierMukaiQCoh A.hom B.hom E hE).map :
      (tensorPowQCoh L a ⟶ (tensorPowQCoh L b)⟦n⟧) → _) := by
  let Φ := fourierMukaiQCoh A.hom B.hom E hE
  have h₁ : Subsingleton (tensorPowQCoh L a ⟶ (tensorPowQCoh L b)⟦n⟧) :=
    (ObjectProperty.subsingleton_hom_shift_iff _ _ _ n).2 h
  have h₂ : Subsingleton (twistPerfect L a ⟶ (twistPerfect L b)⟦n⟧) :=
    (ObjectProperty.subsingleton_hom_shift_iff _ _ _ n).2 h
  have h₃ : Subsingleton (F.obj (twistPerfect L a) ⟶ (F.obj (twistPerfect L b))⟦n⟧) :=
    ((F.commShiftIso n).app (twistPerfect L b)).homToEquiv.subsingleton_congr.1
      F.map_surjective.subsingleton
  have h₄ : Subsingleton (Φ.obj (tensorPowQCoh L a) ⟶ (Φ.obj (tensorPowQCoh L b))⟦n⟧) :=
    (ObjectProperty.subsingleton_hom_shift_iff _ _ _ n).2
      ((Iso.homCongr e ((shiftFunctor _ n).mapIso e')).subsingleton_congr.1
        ((ObjectProperty.subsingleton_hom_shift_iff _ _ _ n).1 h₃))
  have h₅ : Subsingleton (Φ.obj (tensorPowQCoh L a) ⟶ Φ.obj ((tensorPowQCoh L b)⟦n⟧)) :=
    ((Φ.commShiftIso n).app (tensorPowQCoh L b)).homToEquiv.subsingleton_congr.2 h₄
  exact ⟨fun x y _ ↦ h₁.elim x y, fun y ↦ ⟨0, h₅.elim _ _⟩⟩

section Agreement

variable [F.CommShift ℤ] {N : ℕ}
  (e : ∀ l : ℕ, N ≤ l → ((F.obj (twistPerfect L l)).obj ≅
    (fourierMukai A.hom B.hom E).obj (twistPerfect L l).obj))
  (he : ∀ (l l' : ℕ) (hl : N ≤ l) (hl' : N ≤ l') (α : twistPerfect L l ⟶ twistPerfect L l'),
    (F.map α).hom ≫ (e l' hl').hom = (e l hl).hom ≫ (fourierMukai A.hom B.hom E).map α.hom)

include e he in
/-- **[Bal09, Lemma 7.12], full faithfulness.** If `Φ_E` is isomorphic to a fully faithful exact
functor `D_perf(X) ⥤ D_perf(Y)` on the full subcategory of the modules `𝓛^l` with `l ≥ N`, then
`Φ_E : D_QCoh(X) ⥤ D_QCoh(Y)` is fully faithful. -/
theorem full_and_faithful_fourierMukaiQCoh (hL : IsAmple A.left L) [F.Full] [F.Faithful] :
    (fourierMukaiQCoh A.hom B.hom E hE).Full ∧
      (fourierMukaiQCoh A.hom B.hom E hE).Faithful := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  have : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  have : QuasiSeparatedSpace B.left := quasiSeparatedSpace_of_quasiSeparated B.hom
  have : HasCoproducts.{u} (quasiCoherentDerivedCategory A.left) :=
    hasCoproducts_quasicoherentDerivedCategory A.left
  have : HasCoproducts.{u} (quasiCoherentDerivedCategory B.left) :=
    hasCoproducts_quasicoherentDerivedCategory B.left
  obtain ⟨d, hd⟩ := exists_forall_subsingleton_hom_tensorPowModule_shift A.hom L hL
  refine (fourierMukaiQCoh A.hom B.hom E hE).full_and_faithful_of_localizingClosure.{u}
    (localizingClosure_tensorPowQCoh L hL N) ?_ ?_ ?_
  · rintro _ ⟨l⟩
    exact isCompactObject_tensorPowQCoh L _
  · rintro _ ⟨l⟩
    exact DCAG.Duality.isCompactObject_of_isPerfect _
      (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := B.left.toRingedSpace)
        (e (N + l.down) (by lia)) (F.obj _).property)
  · rintro _ ⟨l⟩
    refine ⟨_, localizingClosure_tensorPowQCoh L hL (N + l.down + d), ?_⟩
    rintro _ ⟨m⟩ n
    have hm : N ≤ N + l.down + d + m.down := by lia
    by_cases hn : n = 0
    · subst hn
      exact Functor.bijective_map_of_retract_right _
        (.ofIso ((shiftFunctorZero _ ℤ).app _))
        (bijective_map_fourierMukaiQCoh L F E hE (e _ (by lia)) (e _ hm) (he _ _ _ hm))
    · exact bijective_map_shift_fourierMukaiQCoh L F E hE (e _ (by lia)) (e _ hm)
        (hd _ _ n (by push_cast; lia) hn)

/-- The high powers of an ample module finitely build the perfect complexes, in the category of
perfect complexes. -/
theorem triangEnvelope_twistPerfect_eq_top (hL : IsAmple A.left L) (N : ℕ) :
    (ObjectProperty.ofObj fun l : ULift.{u} ℕ ↦
      twistPerfect L (N + l.down : ℕ)).triangEnvelope = ⊤ := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : QuasiSeparatedSpace A.left := quasiSeparatedSpace_of_quasiSeparated A.hom
  have : HasCoproducts.{u} (quasiCoherentDerivedCategory A.left) :=
    hasCoproducts_quasicoherentDerivedCategory A.left
  let G := fun l : ULift.{u} ℕ ↦ tensorPowQCoh L (N + l.down : ℕ)
  let R := DerivedCategoryB.derivedCategoryB (A := A.left.Modules)
    (SheafOfModules.isQuasicoherent A.left.ringCatSheaf)
  let Q := ObjectProperty.ofObj fun l : ULift.{u} ℕ ↦ twistPerfect L (N + l.down : ℕ)
  refine top_le_iff.1 fun P _ ↦ ?_
  have hP := ObjectProperty.triangEnvelope_ofObj_of_isCompactObject.{u} G
    (fun _ ↦ isCompactObject_tensorPowQCoh L _) (isWeakTriangulatedGenerator_tensorPowQCoh L hL N)
    (DCAG.Duality.isCompactObject_of_isPerfect ⟨P.obj, isQCohAll_of_isPerfect P.property⟩
      P.property)
  have hne : (ObjectProperty.ofObj G).Nonempty :=
    ObjectProperty.nonempty_of_prop (ObjectProperty.ofObj_apply G ⟨0⟩)
  have h := ObjectProperty.triangEnvelope_le_inverseImage_triangEnvelope_map _ R.ι _ hP
  refine ObjectProperty.triangEnvelope_of_triangEnvelope_map_ι _ Q ?_
  have hne' : (Q.map (ObjectProperty.ι _)).Nonempty :=
    ObjectProperty.nonempty_of_prop (Q.prop_map_obj _ (ObjectProperty.ofObj_apply _ ⟨0⟩))
  have hne'' : ((ObjectProperty.ofObj G).map R.ι).Nonempty :=
    ObjectProperty.nonempty_of_prop ((ObjectProperty.ofObj G).prop_map_obj _
      (ObjectProperty.ofObj_apply G ⟨0⟩))
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_ _ h
  rintro _ ⟨_, ⟨l⟩, ⟨i⟩⟩
  exact ObjectProperty.prop_of_iso _ i (ObjectProperty.le_triangEnvelope _ _
    (Q.prop_map_obj _ (ObjectProperty.ofObj_apply _ l)))

/-- The perfect complexes generate `D_QCoh(𝒪_X)` as a localizing subcategory. -/
theorem localizingClosure_isPerfect (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] :
    ObjectProperty.localizingClosure.{u}
      (fun K : quasiCoherentDerivedCategory X ↦ IsPerfect (X := X.toRingedSpace) K.obj) = ⊤ := by
  have : HasCoproducts.{u} (quasiCoherentDerivedCategory X) :=
    hasCoproducts_quasicoherentDerivedCategory X
  obtain ⟨G, hG, h⟩ := DCAG.SheafOfModules.exists_isPerfect_generator_modules X
  let G' : quasiCoherentDerivedCategory X := ⟨G, isQCohAll_of_isPerfect hG⟩
  have h' := ObjectProperty.localizingClosure_ofObj_eq_top.{u} (fun _ : PUnit.{u + 1} ↦ G')
    (fun _ ↦ DCAG.Duality.isCompactObject_of_isPerfect G' hG) fun K hK ↦ ?_
  · refine top_le_iff.1 (h'.ge.trans (ObjectProperty.monotone_localizingClosure ?_))
    rintro _ ⟨_⟩
    exact hG
  · rw [rightOrthogonal_shiftClosure_ofObj_iff] at hK
    exact ObjectProperty.isZero_fullSubcategory_of_isZero_obj (h K.obj K.property fun n ↦
      (ObjectProperty.forall_hom_shift_eq_zero_iff _ G' K n).1 (hK ⟨⟩ n))

include e he in
/-- **[Bal09, Lemma 7.12].** Let `𝓛` be an ample invertible module on `X` and
`F : D_perf(X) ⥤ D_perf(Y)` an exact equivalence, for `X` and `Y` proper over a field. If the
Fourier–Mukai functor `Φ_E` is isomorphic to `F` on the full subcategory of the modules `𝓛^l` with
`l ≥ N`, then `Φ_E : D_QCoh(X) ⥤ D_QCoh(Y)` is an equivalence.

Source statement: "Let $F\colon D_{perf}(X)\to D_{perf}(Y)$ be an equivalence and let $E$ be as
constructed above. Assume there is natural isomorphism of $F$ with $\Phi_E$ on the full subcategory
formed by $\{\mathcal{O}_X(l)\}_{l>N}$. Then, $\Phi_E\colon D(X)\to D(Y)$ is an equivalence." -/
@[paper Bal09 "7.12" "proper schemes"]
theorem isEquivalence_fourierMukaiQCoh_of_twistPerfect (hL : IsAmple A.left L)
    [F.IsTriangulated] [F.IsEquivalence] :
    (fourierMukaiQCoh A.hom B.hom E hE).IsEquivalence := by
  obtain ⟨_, _⟩ := full_and_faithful_fourierMukaiQCoh L F E hE e he hL
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  have : QuasiSeparatedSpace B.left := quasiSeparatedSpace_of_quasiSeparated B.hom
  have : HasCoproducts.{u} (quasiCoherentDerivedCategory A.left) :=
    hasCoproducts_quasicoherentDerivedCategory A.left
  have : HasCoproducts.{u} (quasiCoherentDerivedCategory B.left) :=
    hasCoproducts_quasicoherentDerivedCategory B.left
  let Φ := fourierMukaiQCoh A.hom B.hom E hE
  refine Φ.isEquivalence_of_localizingClosure.{u} (localizingClosure_isPerfect B.left) ?_
  have := Φ.essImage.isStableUnderRetracts_of_isClosedUnderCoproducts.{u}
  let J : PerfectDerivedCategory B.left ⥤ quasiCoherentDerivedCategory B.left :=
    ObjectProperty.ιOfLE fun _ h ↦ isQCohAll_of_isPerfect h
  let _ : J.CommShift ℤ := ObjectProperty.instCommShiftιOfLE _
  have : J.IsTriangulated := ObjectProperty.isTriangulated_ιOfLE _
  let G := fun l : ULift.{u} ℕ ↦ twistPerfect L (N + l.down : ℕ)
  have : (ObjectProperty.ofObj G).Nonempty :=
    ObjectProperty.nonempty_of_prop (ObjectProperty.ofObj_apply G ⟨0⟩)
  have hG := (F ⋙ J).prop_obj_of_triangEnvelope_eq_top (triangEnvelope_twistPerfect_eq_top L hL N)
    Φ.essImage (by
      rintro _ ⟨l⟩
      exact ⟨tensorPowQCoh L (N + l.down : ℕ),
        ⟨ObjectProperty.isoMk _ (e (N + l.down) (by lia)).symm⟩⟩)
  intro K hK
  let K' : PerfectDerivedCategory B.left := ⟨K.obj, hK⟩
  exact Φ.essImage.prop_of_iso (J.mapIso (F.objObjPreimageIso K')) (hG (F.objPreimage K'))

end Agreement

end AlgebraicGeometry
