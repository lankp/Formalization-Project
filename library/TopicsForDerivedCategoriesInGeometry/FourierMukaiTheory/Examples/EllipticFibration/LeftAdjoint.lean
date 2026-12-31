/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Triangulated
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Basic
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.BetaBaseChangeMap
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.AdjointKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.TwistRestriction

/-!
# The left adjoint of an integral transform over a base with `π^×𝒪 ≅ 𝒪[1]`

Let `π : C ⟶ P` be a proper flat morphism of Noetherian algebraic spaces with `π^×𝒪_P ≅ 𝒪_C[1]`,
for instance a proper Gorenstein curve of genus one over a field.  Let `K` be a pseudo-coherent
complex on `C ×_P C`, relatively perfect over both factors.  The left and the right adjoint of `Φ_K`
on `D_qc(C)` are the integral transforms with kernels `K^ℓ = 𝐑𝓗om(K, p₁^×𝒪_C)` and
`K^r = 𝐑𝓗om(K, p₂^×𝒪_C)`.  Here `p_i^×𝒪_C ≅ 𝒪[1]` by base change, so `K^ℓ ≅ K^r`, and the left
adjoint restricts to `D^b_coh(C)` as the right one does.  This is used for `K = C_π` in the proof
of [GL26, Theorem 1.7] (`thm:elliptic_fibration_autoequivalence`).

## Main results

* `nonempty_upperTimes_structureQcObj_iso`: `π^×𝒪 ≅ 𝒪[1]` is stable under flat base change
  ([GL26, Lemma 9.1]).
* `nonempty_leftAdjointKernel_iso_rightAdjointKernel`: `K^ℓ ≅ K^r`.
* `isRightAdjoint_resFunctor_transformOver`: `Φ_K` has a left adjoint on `D^b_coh(C)`
  ([GL26, Lemma 9.5 and Corollary 9.4]).
* `hom_push_structureObj_shift_eq_zero`: if `Hom(F, 𝒪_C[n]) = 0` for all `n`, then
  `Hom(Rπ_*F, 𝒪_P[m]) = 0` for all `m`.
* `hom_structureObj_shift_eq_zero_of_forall_hom`: for `F ∈ D^b_coh(C)` with
  `Hom(F, 𝒪_C[n]) = 0` for all `n`, also `Hom(𝒪_C[n], F) = 0` for all `n`.

## References

* [GL26, §9 and the proof of Theorem 1.7]

## Tags

integral transform, left adjoint, dualizing complex, bounded coherent complex
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.IntegralTransform.Elliptic

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.Duality
  DCAG.IntegralTransform DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section BaseChange

/-- **`π^×𝒪 ≅ 𝒪[1]` is stable under flat base change**: for a fibered square `g' ≫ π = f' ≫ g`
of Noetherian algebraic spaces with `π` proper and flat, an isomorphism `π^×𝒪_P ≅ 𝒪_C[1]` gives
`f'^×𝒪_{P'} ≅ L(g')^*π^×𝒪_P ≅ 𝒪_W[1]` ([GL26, Lemma 9.1],
`BaseChange.isIso_upperTimesBeta_app_of_isProper`). -/
theorem nonempty_upperTimes_structureQcObj_iso {W C P P' : AlgebraicSpaces B S hS} {g' : W ⟶ C}
    {f' : W ⟶ P'} {π : C ⟶ P} {g : P' ⟶ P} (sq : IsPullback g' f' π g)
    (hP : IsNoetherianSpace P) (hP' : IsNoetherianSpace P') (hπ : IsProperHom π)
    (hfl : IsFlatHom π) (hq : IsQcqsHom π) (hq' : IsQcqsHom f')
    (e : ((upperTimes π hq).obj (structureQcObj P)).obj ≅ (structureObj C)⟦(1 : ℤ)⟧) :
    Nonempty (((upperTimes f' hq').obj (structureQcObj P')).obj ≅ (structureObj W)⟦(1 : ℤ)⟧) := by
  have hC := isNoetherianSpace_of_isProperHom π hP hπ
  have hf' : IsProperHom f' := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hπ
  have hW := isNoetherianSpace_of_isProperHom f' hP' hf'
  let f₀ : spOfNoetherian hC ⟶ spOfNoetherian hP := ObjectProperty.homMk π
  let g₀ : spOfNoetherian hP' ⟶ spOfNoetherian hP := ObjectProperty.homMk g
  let f₁ : spOfNoetherian hW ⟶ spOfNoetherian hP' := ObjectProperty.homMk f'
  let g₁ : spOfNoetherian hW ⟶ spOfNoetherian hC := ObjectProperty.homMk g'
  have sq' : IsPullback g₁.hom f₁.hom f₀.hom g₀.hom := sq
  have hθ := Mates.isIso_theta_of_torIndep sq'
    (Mates.torIndep_iff.2 <| Space.torIndependent_of_isFlat_left f₀.hom g₀.hom hfl)
  have := DCAG.BaseChange.isIso_upperTimesBeta_app_of_isProper sq' hP hP' hπ hfl
    (isNoethSepFpHom_of_isProperHom hC hP hπ).finitePresentation hθ (structureQcObj P)
  have : IsIso (betaStructure sq' hθ) := by
    rw [betaStructure_eq]
    exact IsIso.comp_isIso' this
      (((upperTimes f' hq').mapIso (pullStructureQcIso g)).isIso_hom)
  exact ⟨((Dqc W).ι.mapIso (asIso (betaStructure sq' hθ))).symm ≪≫ (pull g').mapIso e ≪≫
    ((pull g').commShiftIso (1 : ℤ)).app _ ≪≫
      (shiftFunctor (D B S hS W) (1 : ℤ)).mapIso (pullStructureIso g')⟩

end BaseChange

section Adjoint

variable {C P : AlgebraicSpaces B S hS} (π : C ⟶ P)
  (hP : IsNoetherianSpace P) (hπ : IsProperHom π) (hfl : IsFlatHom π) (hq : IsQcqsHom π)
  (e : ((upperTimes π hq).obj (structureQcObj P)).obj ≅ (structureObj C)⟦(1 : ℤ)⟧)

include hP hπ hfl hq e in
/-- **`K^ℓ ≅ K^r`** for kernels on `C ×_P C`, if `π^×𝒪_P ≅ 𝒪_C[1]`: both `p₁^×𝒪_C` and `p₂^×𝒪_C`
are isomorphic to `𝒪[1]`. -/
theorem nonempty_leftAdjointKernel_iso_rightAdjointKernel (hp₁ : IsQcqsHom (pullback.fst π π))
    (hp₂ : IsQcqsHom (pullback.snd π π))
    {Q : D B S hS (pullback π π) ⥤ (Dqc (pullback π π)).FullSubcategory}
    (adjZ : (Dqc (pullback π π)).ι ⊣ Q) (K : (Dqc (pullback π π)).FullSubcategory) :
    Nonempty (leftAdjointKernel π π hp₁ adjZ K ≅ rightAdjointKernel π π hp₂ adjZ K) := by
  have hC := isNoetherianSpace_of_isProperHom π hP hπ
  obtain ⟨e₁⟩ := nonempty_upperTimes_structureQcObj_iso (IsPullback.of_hasPullback π π).flip hP hC
    hπ hfl hq hp₁ e
  obtain ⟨e₂⟩ := nonempty_upperTimes_structureQcObj_iso (IsPullback.of_hasPullback π π) hP hC
    hπ hfl hq hp₂ e
  exact ⟨(qcHom adjZ K).mapIso ((Dqc _).isoMk (e₁ ≪≫ e₂.symm))⟩

include hP hπ hfl hq e in
/-- **`Φ_K` has a left adjoint on `D^b_coh(C)`**, if `π : C ⟶ P` is proper and flat with
`π^×𝒪_P ≅ 𝒪_C[1]` and `K` is pseudo-coherent and relatively perfect over both factors: the left
adjoint `Φ_{K^ℓ}` on `D_qc(C)` ([GL26, Lemma 9.5], `exists_adjunction_leftAdjointKernel`) is
isomorphic to the right adjoint `Φ_{K^r}`, which preserves `D^b_coh(C)` ([GL26, Corollary 9.4],
`dbCoh_obj_of_rightAdjointKernel`). -/
theorem isRightAdjoint_resFunctor_transformOver (K : (Dqc (pullback π π)).FullSubcategory)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ K.obj) (h₁ : IsRelPerfOverFst π π K.obj)
    (h₂ : IsRelPerfOverSnd π π K.obj)
    (hT : ∀ F, DbCoh C F → DbCoh C ((transformOver π π K.obj).obj F)) :
    (Mates.resFunctor (transformOver π π K.obj) hT).IsRightAdjoint := by
  have hC := isNoetherianSpace_of_isProperHom π hP hπ
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd π π) hC (isProperHom_snd hπ)
  have hp₁ := isQcqsHom_fst π π hC hW hπ
  have hp₂ := isQcqsHom_snd π π hC hW hπ
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let Kl := leftAdjointKernel π π hp₁ adjZ K
  let L := BaseChange.transform (pullback.snd π π) (pullback.fst π π) hp₁.qc hp₁.qs Kl
  let F := BaseChange.transform (pullback.fst π π) (pullback.snd π π) hp₂.qc hp₂.qs K
  obtain ⟨adj⟩ := (exists_adjunction_leftAdjointKernel π π hP hπ hπ K hKpc h₁ hp₁ adjZ).1 L F
    (BaseChange.transformCompιIso _ _ _ _ _) (BaseChange.transformCompιIso _ _ _ _ _)
  obtain ⟨κ⟩ := nonempty_leftAdjointKernel_iso_rightAdjointKernel π hP hπ hfl hq e hp₁ hp₂ adjZ K
  have hL (A : (Dqc C).FullSubcategory) (hA : DbCoh C A.obj) : DbCoh C (L.obj A).obj :=
    dbCoh_obj_of_rightAdjointKernel π π hP hπ hπ K hKpc h₂ hp₂ adjZ L
      (BaseChange.transformCompιIso _ _ _ _ _ ≪≫ Functor.isoWhiskerLeft (Dqc C).ι
        (spanTransformMapIso _ _ ((Dqc _).ι.mapIso κ))) A hA
  let i : (DbCoh C).FullSubcategory ⥤ (Dqc C).FullSubcategory :=
    ObjectProperty.ιOfLE (dbCoh_le_dqc (X := C))
  let L' : (DbCoh C).FullSubcategory ⥤ (DbCoh C).FullSubcategory :=
    (DbCoh C).lift (i ⋙ L ⋙ (Dqc C).ι) fun A ↦ hL (i.obj A) A.property
  have hi : i.FullyFaithful := ObjectProperty.fullyFaithfulιOfLE _
  let c : i ⋙ F ≅ Mates.resFunctor (transformOver π π K.obj) hT ⋙ i :=
    ((Dqc C).fullyFaithfulι.whiskeringRight _).preimageIso
      (Functor.isoWhiskerLeft i (BaseChange.transformCompιIso _ _ hp₂.qc hp₂.qs K))
  exact (adj.restrictFullyFaithful (L := L') hi hi (Iso.refl _) c).isRightAdjoint

include e in
/-- `Hom(Rπ_*F, 𝒪_P) = 0` for `F ∈ D_qc(C)` with `Hom(F, 𝒪_C[1]) = 0`, if `π^×𝒪_P ≅ 𝒪_C[1]`: by
adjunction, `Hom(Rπ_*F, 𝒪_P) ≅ Hom(F, π^×𝒪_P)`. -/
theorem hom_push_structureObj_eq_zero {F : D B S hS C} (hF : Dqc C F)
    (h : ∀ b : F ⟶ (structureObj C)⟦(1 : ℤ)⟧, b = 0) (c : (push π).obj F ⟶ structureObj P) :
    c = 0 := by
  let F' : (Dqc C).FullSubcategory := ⟨F, hF⟩
  let c' : (pushQc π hq.qc hq.qs).obj F' ⟶ structureQcObj P := ObjectProperty.homMk c
  have hz : (upperTimesAdj π hq).homEquiv F' (structureQcObj P) c' =
      (upperTimesAdj π hq).homEquiv F' (structureQcObj P) (ObjectProperty.homMk 0) := by
    ext
    rw [← Iso.cancel_iso_hom_right _ _ e, h (_ ≫ e.hom), h (_ ≫ e.hom)]
  exact congrArg InducedCategory.Hom.hom (((upperTimesAdj π hq).homEquiv F' _).injective hz)

include e in
/-- If `π^×𝒪_P ≅ 𝒪_C[1]` and `F ∈ D^b_coh(C)` has `Hom(F, 𝒪_C[n]) = 0` for all `n`, then
`Hom(Rπ_*F, 𝒪_P[m]) = 0` for all `m`: `hom_push_structureObj_eq_zero` for the shifts of `F`. -/
theorem hom_push_structureObj_shift_eq_zero {F : D B S hS C} (hF : DbCoh C F)
    (h : ∀ (n : ℤ) (b : F ⟶ (structureObj C)⟦n⟧), b = 0) (m : ℤ)
    (c : (push π).obj F ⟶ (structureObj P)⟦m⟧) : c = 0 := by
  have hb (b : F⟦-m⟧ ⟶ (structureObj C)⟦(1 : ℤ)⟧) : b = 0 := by
    apply (shiftFunctor (D B S hS C) m).map_injective
    let i₁ := (shiftFunctorCompIsoId (D B S hS C) (-m) m (by lia)).app F
    let i₂ := (shiftFunctorAdd (D B S hS C) (1 : ℤ) m).app (structureObj C)
    rw [← cancel_epi i₁.inv, ← Iso.cancel_iso_inv_right _ _ i₂, Functor.map_zero, comp_zero,
      zero_comp]
    exact h _ _
  have hc := hom_push_structureObj_eq_zero π hq e
    (dbCoh_le_dqc _ (dbCoh_shift hF (-m))) hb
    (((push π).commShiftIso (-m)).hom.app F ≫ c⟦-m⟧' ≫
      ((shiftFunctorCompIsoId (D B S hS P) m (-m) (by lia)).app (structureObj P)).hom)
  apply (shiftFunctor (D B S hS P) (-m)).map_injective
  rw [← cancel_epi (((push π).commShiftIso (-m)).hom.app F), ← Iso.cancel_iso_hom_right _ _
    ((shiftFunctorCompIsoId (D B S hS P) m (-m) (by lia)).app (structureObj P)),
    Category.assoc, hc, Functor.map_zero, comp_zero, zero_comp]

include e in
/-- **The converse of Serre vanishing**: if `π^×𝒪_P ≅ 𝒪_C[1]` and every object of `D^b_coh(P)` is a
finite coproduct of objects `𝒪_P[n]`, then for `F ∈ D^b_coh(C)` with `Hom(F, 𝒪_C[n]) = 0` for all
`n`, also `Hom(𝒪_C[n], F) = 0` for all `n`.  Indeed
`Hom(F, 𝒪_C[n]) ≅ Hom(Rπ_*F, 𝒪_P[n - 1])`, so `Rπ_*F ≅ 0`. -/
theorem hom_structureObj_shift_eq_zero_of_forall_hom
    (hpush : ∀ F, DbCoh C F → DbCoh P ((push π).obj F))
    (hsplit : ∀ V : D B S hS P, DbCoh P V →
      ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (a : ∀ i, (structureObj P)⟦n i⟧ ⟶ V),
        Nonempty (IsColimit (Cofan.mk V a)))
    (F : D B S hS C) (hF : DbCoh C F) (h : ∀ (n : ℤ) (b : F ⟶ (structureObj C)⟦n⟧), b = 0)
    (n : ℤ) (a : (structureObj C)⟦n⟧ ⟶ F) : a = 0 := by
  -- `Rπ_*F ≅ 0`, since `Hom(Rπ_*F, 𝒪_P[m]) = 0` for all `m`
  have hz : IsZero ((push π).obj F) := by
    classical
    obtain ⟨ι, _, k, s, ⟨hc⟩⟩ := hsplit _ (hpush F hF)
    refine (IsZero.iff_id_eq_zero _).2 (Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_)
    have hs : s i = 0 := by
      let p : (push π).obj F ⟶ (structureObj P)⟦k i⟧ := Cofan.IsColimit.desc hc fun j ↦
        if hj : j = i then eqToHom (by rw [hj]) else 0
      have hp : s i ≫ p = 𝟙 _ := (Cofan.IsColimit.fac hc _ i).trans (by simp)
      rw [← Category.id_comp (s i), ← hp,
        hom_push_structureObj_shift_eq_zero π hq e hF h _ p, comp_zero, zero_comp]
    rw [cofan_mk_inj, hs, zero_comp, zero_comp]
  let i := ((pull π).commShiftIso n).app (structureObj P) ≪≫
    (shiftFunctor (D B S hS C) n).mapIso (pullStructureIso π)
  rw [← cancel_epi i.hom, comp_zero]
  exact ((pullPushAdj π).homEquiv _ _).injective (hz.eq_of_tgt _ _)

end Adjoint

end DCAG.Examples.Elliptic
