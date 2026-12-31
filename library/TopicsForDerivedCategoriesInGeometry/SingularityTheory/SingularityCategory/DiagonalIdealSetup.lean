/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHomTriangulated
public import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriekNatural
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Characterizations
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.DiagonalIdealLocus
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.GermwiseCriterion
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.KernelPreservation
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.PerfectKernel

/-!
# The right adjoint of the transform of the ideal sheaf of the diagonal

Let `f : Y ⟶ S'` be proper and Gorenstein with `S'` Noetherian, and let `𝓘` be the ideal sheaf of
its diagonal.  The kernel `𝓘_R = 𝐑𝓗om(𝓘, p₂^!𝒪_Y)` of the right adjoint of `Φ_𝓘` is relatively
perfect over each factor.  This follows from the triangle
`𝓘 ⟶ 𝒪_{Y ×_{S'} Y} ⟶ (Δ_f)_*𝒪_Y ⟶ 𝓘[1]`, since the corresponding statement holds for the other two
kernels.  A quasi-compact, quasi-separated and quasi-excellent `S'` is regular if and only if there
is such an `f` with `𝒪_{S'} ⟶ Rf_*𝒪_Y` an isomorphism for which `Φ_𝓘^sg` is an autoequivalence of
`D_sg(Y)`.

## Main results

* `DCAG.SingularityCategory.isRelPerfOver_properRightAdjointKernel_of_distinguished`: the
  two-out-of-three property for the kernels of the right adjoints.
* `DCAG.SingularityCategory.isRelPerfOver_properRightAdjointKernel_idealSheaf`: `𝓘_R` is relatively
  perfect over each factor (Proposition 7.5).
* `DCAG.SingularityCategory.isRegularSpace_iff_exists_isEquivalence_transformSg_idealSheaf`: the
  criterion for `S'` to be regular (Corollary 1.11).

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Propositions 1.10 and 7.5,
  Corollary 1.11.
* [GL26, Corollary 1.4, Proposition 9.3, Lemma 11.1].

## Tags

diagonal, ideal sheaf, right adjoint, relatively perfect, regular
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace DCAG.SingularityCategory

open DCAG.BaseChange DCAG.IntegralTransform DCAG.RelativelyPerfect
open AlgebraicSpace DCAG.AlgebraicSpace.Elliptic DCAG.Examples.Elliptic
  DCAG.IntegralTransform.Elliptic
open DCAG.BaseChange (properRightAdjointKernel isQcqsHom_snd_of_isProperHom)

open scoped CategoryTheory.Pretriangulated.Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Distinguished

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- Let `T` be a distinguished triangle of kernels and `M` a further object of `D(𝒪)` on
`Y₁ ×_{S'} Y₂`, and let `P` be a triangulated subcategory of `D(𝒪_{Y₁})`.  If the transforms from
`Y₂` to `Y₁` with kernels `R𝓗om(T₂, M)` and `R𝓗om(T₃, M)` send `A` into `P`, then so does the one
with kernel `R𝓗om(T₁, M)`. -/
theorem prop_spanTransform_sheafHomObj_of_distinguished {T : Triangle (D B S hS (pullback f₁ f₂))}
    (hT : T ∈ distTriang (D B S hS (pullback f₁ f₂))) (M : D B S hS (pullback f₁ f₂))
    (P : ObjectProperty (D B S hS Y₁)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {A : D B S hS Y₂}
    (h₂ : P ((spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
      (sheafHomObj T.obj₂ M)).obj A))
    (h₃ : P ((spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
      (sheafHomObj T.obj₃ M)).obj A)) :
    P ((spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) (sheafHomObj T.obj₁ M)).obj A) := by
  rw [spanTransform_obj] at h₂ h₃ ⊢
  exact P.ext_of_isTriangulatedClosed₃ _
    ((kernelFunctor (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) A).map_distinguished _
      (((smallEtaleDerivedSheafHom B S hS (pullback f₁ f₂)).flip.obj M).map_distinguished _
        (op_distinguished T hT))) h₃ h₂

variable (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)

/-- For `f_i` proper, `S'` Noetherian and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over `Y₂`,
the kernel `𝐑𝓗om(E, p₂^!𝒪_{Y₂})` is `R𝓗om(E, p₂^!𝒪_{Y₂})` ([GL26, Lemma 2.11]). -/
theorem nonempty_properRightAdjointKernel_iso_sheafHomObj
    (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
    (h : IsRelPerfOverSnd f₁ f₂ E.obj) :
    Nonempty ((properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj ≅
      sheafHomObj E.obj ((Duality.upperTimes (pullback.snd f₁ f₂)
        (isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂)).obj
          (IntegralTransform.structureQcObj Y₂)).obj) := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hqp := (BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh _ hY₂ hW
    (isProperHom_snd hf₁) E.obj
    (BaseChange.dminusCoh_of_isPseudoCoherent hW E.property hE.isPseudoCoherent)).1.1 h
  exact ⟨qcHomObjIso adjZ _ _ <|
    (RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_structureQcObj (pullback.snd f₁ f₂)
      (isQcqsHom_snd_of_isProperHom f₁ f₂ hS' hf₁ hf₂) hY₂.1 hqp hE.isPseudoCoherent).2⟩

/-- **Two out of three for the kernels of the right adjoints.**  Let `f_i : Y_i ⟶ S'` be proper with
`S'` Noetherian, and let `E₁ ⟶ E₂ ⟶ E₃ ⟶ E₁[1]` be a distinguished triangle of objects of
`D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over `Y₂`.  If the kernels `𝐑𝓗om(E₂, p₂^!𝒪_{Y₂})` and
`𝐑𝓗om(E₃, p₂^!𝒪_{Y₂})` are relatively perfect over each `Y_i`, then so is `𝐑𝓗om(E₁, p₂^!𝒪_{Y₂})`,
by [GL26, Corollary 1.4]. -/
theorem isRelPerfOver_properRightAdjointKernel_of_distinguished
    (E₁ E₂ E₃ : (Dqc (pullback f₁ f₂)).FullSubcategory) {a : E₁.obj ⟶ E₂.obj} {b : E₂.obj ⟶ E₃.obj}
    {c : E₃.obj ⟶ E₁.obj⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a b c ∈ distTriang (D B S hS (pullback f₁ f₂)))
    (hE₁ : DbCoh _ E₁.obj) (hE₂ : DbCoh _ E₂.obj) (hE₃ : DbCoh _ E₃.obj)
    (h₁ : IsRelPerfOverSnd f₁ f₂ E₁.obj) (h₂ : IsRelPerfOverSnd f₁ f₂ E₂.obj)
    (h₃ : IsRelPerfOverSnd f₁ f₂ E₃.obj)
    (hR₂ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E₂).obj ∧
      IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E₂).obj)
    (hR₃ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E₃).obj ∧
      IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E₃).obj) :
    IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E₁).obj ∧
      IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E₁).obj := by
  obtain ⟨e₁⟩ := nonempty_properRightAdjointKernel_iso_sheafHomObj f₁ f₂ hS' hf₁ hf₂ adjZ E₁ hE₁ h₁
  obtain ⟨e₂⟩ := nonempty_properRightAdjointKernel_iso_sheafHomObj f₁ f₂ hS' hf₁ hf₂ adjZ E₂ hE₂ h₂
  obtain ⟨e₃⟩ := nonempty_properRightAdjointKernel_iso_sheafHomObj f₁ f₂ hS' hf₁ hf₂ adjZ E₃ hE₃ h₃
  have hd₁ := dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E₁ hE₁ h₁ adjZ
  have hd₂ := dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E₂ hE₂ h₂ adjZ
  have hd₃ := dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E₃ hE₃ h₃ adjZ
  have hp₂ := dbCoh_le_and_perf_le_inverseImage_spanTransform f₁ f₂ hS' hf₁ hf₂ hd₂ hR₂.1 hR₂.2
  have hp₃ := dbCoh_le_and_perf_le_inverseImage_spanTransform f₁ f₂ hS' hf₁ hf₂ hd₃ hR₃.1 hR₃.2
  let k {K K' : D B S hS (pullback f₁ f₂)} (e : K ≅ K') :=
    spanTransformMapIso (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) e
  refine isRelPerfOver_of_spanTransform_preserves f₁ f₂ hS' hf₁ hf₂ hd₁ (fun A hA ↦ ?_)
    fun A hA ↦ ?_
  · exact (DbCoh Y₁).prop_of_iso ((k e₁.symm).app A)
      (prop_spanTransform_sheafHomObj_of_distinguished f₁ f₂ hT _ (DbCoh Y₁)
        ((DbCoh Y₁).prop_of_iso ((k e₂).app A) (hp₂.1 A hA))
        ((DbCoh Y₁).prop_of_iso ((k e₃).app A) (hp₃.1 A hA)))
  · exact (Perf Y₁).prop_of_iso ((k e₁.symm).app A)
      (prop_spanTransform_sheafHomObj_of_distinguished f₁ f₂ hT _ (Perf Y₁)
        ((Perf Y₁).prop_of_iso ((k e₂).app A) (hp₂.2 A hA))
        ((Perf Y₁).prop_of_iso ((k e₃).app A) (hp₃.2 A hA)))

end Distinguished

variable {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S') (hS' : IsNoetherianSpace S')
  (hf : IsProperHom f)

include hS' hf in
/-- For `f : Y ⟶ S'` proper with `S'` Noetherian, the kernel `R(Δ_f)_*𝒪_Y` lies in
`D^b_coh(Y ×_{S'} Y)` and is relatively perfect over each factor, since its transform is the
identity ([GL26, Corollary 1.4]). -/
theorem isRelPerfOver_diagKernel :
    DbCoh _ (diagKernel f) ∧ IsRelPerfOverFst f f (diagKernel f) ∧
      IsRelPerfOverSnd f f (diagKernel f) := by
  have hY := isNoetherianSpace_of_isProperHom f hS' hf
  have hP := isNoetherianSpace_of_isProperHom (pullback.snd f f) hY (isProperHom_snd hf)
  have hb := dbCoh_push_structureObj_of_isClosedImmersion hP (pullback.diagonal f)
    (isClosedImmersion_of_isSeparated_of_section B S hS (pullback.fst f f).hom
      (isProperHom_fst (f₁ := f) hf).1 (pullback.diagonal f).hom
      (congrArg (·.hom) (pullback.diagonal_fst f)))
  let e := diagKernelTransformIso f hf
  have h := isRelativelyPerfect_iff_transformOver_preserves f f hS' hf hf (diagKernel f)
    (BaseChange.dminusCoh_of_isPseudoCoherent hP hb.dqc hb.isPseudoCoherent)
  exact ⟨hb, h.1.2 fun A hA ↦ (DbCoh Y).prop_of_iso (e.app ⟨A, dbCoh_le_dqc _ hA⟩).symm hA,
    h.2.2 fun A hA ↦ (Perf Y).prop_of_iso
      (e.app ⟨A, qcohDerived_of_isPerfect_derivedCategoryB Y A hA⟩).symm hA⟩

variable {Q : D B S hS (pullback f f) ⥤ (Dqc (pullback f f)).FullSubcategory}
  (adjZ : (Dqc (pullback f f)).ι ⊣ Q)

/-- For `f : Y ⟶ S'` proper with `S'` Noetherian, the kernel `𝐑𝓗om(R(Δ_f)_*𝒪_Y, p₂^!𝒪_Y)` is
relatively perfect over each factor: its transform is right adjoint to the identity, hence
isomorphic to the identity. -/
theorem isRelPerfOver_properRightAdjointKernel_diagKernel
    (hKq : Dqc _ (diagKernel f)) :
    IsRelPerfOverFst f f
        (properRightAdjointKernel f f hS' hf hf adjZ ⟨diagKernel f, hKq⟩).obj ∧
      IsRelPerfOverSnd f f
        (properRightAdjointKernel f f hS' hf hf adjZ ⟨diagKernel f, hKq⟩).obj := by
  have h := isRelPerfOver_diagKernel f hS' hf
  obtain ⟨adj⟩ := nonempty_transform_adjunction f f hS' hf hf ⟨diagKernel f, hKq⟩ h.1 h.2.2 adjZ
  let e : qcTransform f f hS' hf hf ⟨diagKernel f, hKq⟩ ≅ 𝟭 _ :=
    ((Dqc Y).fullyFaithfulι.whiskeringRight _).preimageIso
      (transformCompιIso _ _ _ _ _ ≪≫ diagKernelTransformIso f hf ≪≫ (Functor.leftUnitor _).symm)
  let r := (transformCompιIso _ _ _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((adj.ofNatIsoLeft e).rightAdjointUniq Adjunction.id) (Dqc Y).ι
  exact isRelPerfOver_of_spanTransform_preserves f f hS' hf hf
    (dbCoh_rightAdjointKernel f f hS' hf hf ⟨diagKernel f, hKq⟩ h.1 h.2.2 adjZ)
    (fun A hA ↦ (DbCoh Y).prop_of_iso (r.app ⟨A, dbCoh_le_dqc _ hA⟩).symm hA)
    fun A hA ↦ (Perf Y).prop_of_iso
      (r.app ⟨A, qcohDerived_of_isPerfect_derivedCategoryB Y A hA⟩).symm hA

/-- **Proposition 7.5** (`prop:explicit_loci_diagonal`), the kernel of the right adjoint: let
`f : Y ⟶ S'` be proper and Gorenstein with `S'` Noetherian, and `𝓘` the ideal sheaf of its diagonal.
Then the kernel `𝐑𝓗om(𝓘, p₂^!𝒪_Y)` of the right adjoint of `Φ_𝓘` is relatively perfect over each
factor.  With `dbCoh_idealSheaf` and `isRelativelyPerfect_fst_snd_idealSheaf`, `f` and `𝓘` satisfy
the hypotheses of `nonempty_transformSg_adjunction`, so that `Φ_𝓘^sg` is left adjoint to
`Φ_{𝓘_R}^sg`; `adjZ` is a choice of the coherator.  The source statement is quoted at
`fullyFaithfulLocus_idealSheaf`. -/
@[paper Lan26g "prop:explicit_loci_diagonal" "(setup)",
  paper Lan26g "introprop:explicit_loci_diagonal" "(setup)"]
theorem isRelPerfOver_properRightAdjointKernel_idealSheaf (hg : IsGorensteinHom f)
    (hIq : Dqc _ (idealSheaf f)) :
    IsRelPerfOverFst f f
        (properRightAdjointKernel f f hS' hf hf adjZ ⟨idealSheaf f, hIq⟩).obj ∧
      IsRelPerfOverSnd f f
        (properRightAdjointKernel f f hS' hf hf adjZ ⟨idealSheaf f, hIq⟩).obj := by
  have hfl := isFlatHom_of_isGorensteinHom f hg
  have hY := isNoetherianSpace_of_isProperHom f hS' hf
  have hP := isNoetherianSpace_of_isProperHom (pullback.snd f f) hY (isProperHom_snd hf)
  obtain ⟨e⟩ := nonempty_diagIdeal_iso f hf
  obtain ⟨a, b, hab⟩ := exists_diagIdeal_distinguished f
  -- the triangle `𝓘 ⟶ 𝒪 ⟶ R(Δ_f)_*𝒪_Y ⟶ 𝓘[1]`
  have hT : Triangle.mk (e.inv ≫ a) (structureUnit (pullback.diagonal f))
      (b ≫ e.hom⟦(1 : ℤ)⟧') ∈ distTriang (D B S hS (pullback f f)) :=
    isomorphic_distinguished _ hab _
      (Triangle.isoMk _ _ e.symm (Iso.refl _) (Iso.refl _) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·)
          (((shiftFunctor _ (1 : ℤ)).mapIso e).hom_inv_id)).trans
            ((Category.comp_id _).trans (Category.id_comp _).symm))))
  have hO : Perf _ (structureObj (pullback f f)) := isPerfect_unit (pullback f f)
  have hΔ := isRelPerfOver_diagKernel f hS' hf
  let O : (Dqc (pullback f f)).FullSubcategory := ⟨structureObj (pullback f f), dqc_structureObj _⟩
  let K : (Dqc (pullback f f)).FullSubcategory := ⟨diagKernel f, hΔ.1.dqc⟩
  exact isRelPerfOver_properRightAdjointKernel_of_distinguished f f hS' hf hf adjZ
    ⟨idealSheaf f, hIq⟩ O K hT (dbCoh_idealSheaf f hS' hf) (Perfectness.perf_le_dbCoh hP.1 _ hO)
    hΔ.1 (isRelativelyPerfect_fst_snd_idealSheaf f hf hfl).2
    (isRelPerfOver_of_perf f f hS' hf hf hg hg hO).2 hΔ.2.2
    (isRelPerfOver_of_perf f f hS' hf hf hg hg
      (perf_properRightAdjointKernel f f hS' hf hf hg adjZ O hO))
    (isRelPerfOver_properRightAdjointKernel_diagKernel f hS' hf adjZ K.property)

/-- The identity of a Noetherian algebraic space is a Gorenstein morphism, since `𝟙^!𝒪 ≅ 𝒪` is
invertible ([GL26b, Lemma 4.3]). -/
theorem isGorensteinHom_id {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) :
    IsGorensteinHom (𝟙 X) := by
  let c := Duality.Compactification.ofIsProper (𝟙 X) (isProperHom_id X)
  obtain ⟨e⟩ := DCAG.Duality.nonempty_upperShriek_iso_id rfl c hX
  let _ := Mates.monoidalD X
  exact (Duality.isGorenstein_iff_isInvertible_upperShriek_structureQcObj hX (isProperHom_id X)
    (isFlat_id B S hS X.2) c).2 (MonoidalCategory.isInvertible_of_iso
      ((Dqc X).ι.mapIso (e.app (IntegralTransform.structureQcObj X))).symm
      (isInvertible_structureObj X))

/-- The canonical morphism `𝒪_X ⟶ R(𝟙)_*𝒪_X` is an isomorphism. -/
theorem isIso_structureUnit_id (X : AlgebraicSpaces B S hS) : IsIso (structureUnit (𝟙 X)) := by
  let e := smallEtaleDerivedModulePullbackIdIso B S hS X
  have : (pull (𝟙 X)).Full := Functor.Full.of_iso e.symm
  have : (pull (𝟙 X)).Faithful := Functor.Faithful.of_iso e.symm
  have : IsIso ((pullPushAdj (𝟙 X)).unit.app (structureObj X)) := inferInstance
  rw [IntegralTransform.Elliptic.structureUnit_eq]
  exact IsIso.comp_isIso' this inferInstance

/-- **Corollary 1.11** (`cor:autoequivalence_detects_regularity`): let `S'` be a quasi-compact
quasi-separated quasi-excellent algebraic space.  Then `S'` is regular if and only if there is a
proper Gorenstein morphism `f : Y ⟶ S'` such that `𝒪_{S'} ⟶ Rf_*𝒪_Y` is an isomorphism and
`Φ_𝓘^sg` is an autoequivalence of `D_sg(Y)`, for the ideal sheaf `𝓘` of the diagonal of `f`.

Source statement: "Let $S$ be a quasi-compact quasi-separated quasi-excellent algebraic space. Then
the following are equivalent: (1) $S$ is regular (2) there exists $f\colon Y \to S$ as in
\Cref{introprop:explicit_loci_diagonal} such that
$\Phi_{\mathcal{I}_{\Delta_f}}^{\operatorname{sg}}$ is an autoequivalence." -/
@[paper Lan26g "cor:autoequivalence_detects_regularity"]
theorem isRegularSpace_iff_exists_isEquivalence_transformSg_idealSheaf
    (hqc : IsQuasiCompactSpace B S hS S'.1) (hqs : IsQuasiSeparatedSpace S')
    (hqe : IsQuasiExcellentSpace S') :
    IsRegularSpace S' ↔
      ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ S') (hf : IsProperHom f) (hg : IsGorensteinHom f),
        IsIso (structureUnit f) ∧
          (transformSg f f (hqe.isNoetherianSpace hqc hqs) hf hf
            (dbCoh_idealSheaf f (hqe.isNoetherianSpace hqc hqs) hf)
            (isRelativelyPerfect_fst_snd_idealSheaf f hf (isFlatHom_of_isGorensteinHom f hg)).1
            (isRelativelyPerfect_fst_snd_idealSheaf f hf
              (isFlatHom_of_isGorensteinHom f hg)).2).IsEquivalence := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  constructor
  · intro hreg
    have hp : IsProperHom (𝟙 S') := isProperHom_id S'
    have hg : IsGorensteinHom (𝟙 S') := isGorensteinHom_id hS'
    exact ⟨S', 𝟙 S', hp, hg, isIso_structureUnit_id S',
      isEquivalence_transformSg_idealSheaf _ hS' hp _ _ _ (isFlatHom_of_isGorensteinHom _ hg) hreg⟩
  · rintro ⟨Y, f, hf, hg, hu, heq⟩
    have hfl := isFlatHom_of_isGorensteinHom f hg
    have hI := dbCoh_idealSheaf f hS' hf
    have hrel := isRelativelyPerfect_fst_snd_idealSheaf f hf hfl
    have hP := isNoetherianSpace_of_isProperHom (pullback.snd f f)
      (isNoetherianSpace_of_isProperHom f hS' hf) (isProperHom_snd hf)
    let adjZ := coheratorAdj (pullback f f) hP.1 hP.2.1
    have hR := isRelPerfOver_properRightAdjointKernel_idealSheaf f hS' hf adjZ hg hI.dqc
    have hall := ((tfae_isEquivalence_transformSg_of_isQuasiExcellentSpace f f hS' hf hfl hf hfl
      ⟨idealSheaf f, hI.dqc⟩ hI hrel.1 hrel.2 adjZ hR.1 hR.2 hqe).out 1 2).1 heq
    refine (AlgebraicSpace.isRegularSpace_iff_forall_isRegularAt hS'.2.2).2 fun p ↦ ?_
    have hp := hall p
    rw [equivalenceLocus_idealSheaf f hS' hf hfl hI hrel.1 hrel.2 hu] at hp
    exact AlgebraicSpace.mem_regularLocus.1 hp

end DCAG.SingularityCategory
