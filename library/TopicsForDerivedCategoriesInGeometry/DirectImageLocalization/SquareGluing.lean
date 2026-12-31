/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Basic
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Excision
public import TriangulatedCategories.ConservativeFunctor
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.OpenRestriction
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.DenseImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.OpenQuotient
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SmallerSupport
import TriangulatedCategories.VerdierLocalization.RetractClosure
import TriangulatedCategories.VerdierLocalization.VerdierQuotientRoofs

/-!
# Gluing full faithfulness of `Φ^Z_f` along an elementary distinguished square

Let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished square of Noetherian algebraic spaces with
`V` affine, `f : Y ⟶ X` a proper morphism with `𝒪_X ≅ Rf_*𝒪_Y`, and `Z` a closed subset of `|X|`.
If the functors `Φ` of the base changes of `f` to `U` and to `V`, for the preimages of `Z`, are
fully faithful, then so is `Φ^Z_f`.

## Main results

* `DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_square`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Theorem 4.14.

## Tags

Verdier quotient, elementary distinguished square, derived direct image, gluing
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform BigFppfOver

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology
attribute [local instance] isClosedUnderIsomorphisms_dbCohSupported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ X}

/-! ### The composite with the restriction to an open subspace -/

section Open

variable {U : AlgebraicSpaces B S hS} {i : U ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
  (hi : IsOpenImmersion B S hS i.hom) {Z : Set (Pts X)} (hZ : IsClosed Z)

include hX hi hZ in
/-- The restriction from `D^b_{coh,Z}(X)` to `D^b_{coh,Z'}(U)` with `Z' = |i|⁻¹(Z)` is the Verdier
localization at the complexes supported in `Z ∩ (|X| ∖ |U|)` (`isLocalization_supportedPull`). -/
theorem isLocalization_supportedPull_of_eq (hi' : IsFlatHom i) {Z' : Set (Pts U)}
    (h : ptsMap i ⁻¹' Z = Z') :
    (supportedPull i hi' h.subset).IsLocalization
      ((DbCohSupported X (Z ∩ (Set.range (ptsMap i))ᶜ)).inverseImage
        (DbCohSupported X Z).ι).trW := by
  subst h
  exact isLocalization_supportedPull hX i hi hZ

/-- Let `i : U ⟶ X` be an open immersion, `p : Y ×_X U ⟶ U` the projection, and `C` in
`D^b_{coh,|f|⁻¹(Z)}(Y)`.  The restriction of `C` to `Y ×_X U` has direct image zero under `p` if and
only if `Rf_*C` is supported in `Z ∩ (|X| ∖ |U|)`. -/
theorem supportedKernel_supportedPull_iff
    (C : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory) :
    supportedKernel (pullback.snd f i) (ptsMap i ⁻¹' Z)
        ((supportedPull (pullback.fst f i)
          (isFlatHom_fst (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hi)))
          (preimage_ptsMap_fst_eq f i Z).subset).obj C) ↔
      (DbCohSupported X (Z ∩ (Set.range (ptsMap i))ᶜ)).inverseImage (DbCohSupported X Z).ι
        ((supportedPush f hX hf hZ).obj C) := by
  have hi' := isEtale_of_isOpenImmersion B S hS hi
  have := isIso_baseChangeMap f i (isQuasiCompact_of_isProper hf) (isQuasiSeparated_of_isProper hf)
    (.inr (isFlat_of_isEtale B S hS hi')) C.property.1.1.2
  rw [inverseImage_kernel_pull_eq i hi' Z]
  exact (asIso (smallEtaleDerivedModuleBaseChangeMap B S hS f i (pullback.snd f i)
    (pullback.fst f i) pullback.condition C.obj)).isZero_iff.symm

/-- Let `T' ⊆ Z` be closed subsets of `|X|`.  Every object of the essential image of the quotient
for `T'` in that for `Z` is the image of a complex supported over `T'`. -/
theorem exists_iso_of_essImage_quotientInclusion {T' : Set (Pts X)} (h : T' ⊆ Z)
    {T : SupportedQuotient f Z} (hT : (quotientInclusion f h).essImage T) :
    ∃ E : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory,
      Nonempty ((toSupportedQuotient f Z).obj
        ((supportedInclusion (Set.preimage_mono h)).obj E) ≅ T) := by
  obtain ⟨E, ⟨e⟩⟩ := hT
  have := Localization.essSurj (toSupportedQuotient f T') (supportedKernel f T').trW
  exact ⟨_, ⟨((quotientInclusionIso f h).symm.app _) ≪≫
    (quotientInclusion f h).mapIso ((toSupportedQuotient f T').objObjPreimageIso E) ≪≫ e⟩⟩

/-- Let `T' ⊆ Z` be closed subsets of `|X|` such that `Φ^{T'}_f` is full.  For every bounded
coherent complex `n` on `X` supported in `T'`, the complex `n ⊞ n⟦1⟧` is isomorphic to `Φ^Z_f(E)`
for some `E` in the quotient for `T'`. -/
theorem exists_iso_biprod_shift (hf' : IsStructureUnitIso f) {T' : Set (Pts X)}
    (hT' : IsClosed T') (h : T' ⊆ Z) [(quotientPush f hX hf hT').Full]
    {n : (DbCohSupported X Z).FullSubcategory}
    (hn : (DbCohSupported X T').inverseImage (DbCohSupported X Z).ι n) :
    ∃ E : SupportedQuotient f T',
      Nonempty ((quotientPush f hX hf hZ).obj ((quotientInclusion f h).obj E) ≅
        n ⊞ n⟦(1 : ℤ)⟧) := by
  obtain ⟨_, hd⟩ :=
    isTriangulated_essImage_quotientPush_and_hasRetractDenseImage hX hf hf' hT'
  let n' : (DbCohSupported X T').FullSubcategory := ⟨n.obj, hn⟩
  let I := supportedInclusion h
  have := preservesBinaryBiproducts_of_preservesBiproducts I
  obtain ⟨E, ⟨e⟩⟩ := ObjectProperty.IsRetractDense.prop_biprod_shift hd n'
  exact ⟨E, ⟨(quotientInclusionCompQuotientPushIso f hX hf hT' hZ h).app E ≪≫ I.mapIso e ≪≫
    I.mapBiprod _ _ ≪≫ biprod.mapIso (Iso.refl _) ((I.commShiftIso (1 : ℤ)).app n')⟩⟩

/-- If `Φ^Z_f` is full, every morphism `u : Rf_*A ⟶ Rf_*D` is represented by a roof
`A ⟵ E ⟶ D` of bounded coherent complexes supported over `Z` whose first leg has a cone with direct
image zero. -/
theorem exists_trW_supportedPush_map_comp_eq [(quotientPush f hX hf hZ).Full]
    {A D : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory}
    (u : (supportedPush f hX hf hZ).obj A ⟶ (supportedPush f hX hf hZ).obj D) :
    ∃ (E : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory) (σ : E ⟶ A) (γ : E ⟶ D),
      (supportedKernel f Z).trW σ ∧
      (supportedPush f hX hf hZ).map σ ≫ u = (supportedPush f hX hf hZ).map γ := by
  let e := quotientPushIso f hX hf hZ
  obtain ⟨w, hw⟩ := (quotientPush f hX hf hZ).map_surjective (e.hom.app A ≫ u ≫ e.inv.app D)
  obtain ⟨φ, rfl⟩ :=
    Localization.exists_rightFraction (toSupportedQuotient f Z) (supportedKernel f Z).trW w
  refine ⟨φ.X', φ.s, φ.f, φ.hs, ?_⟩
  have h₁ := congrArg (quotientPush f hX hf hZ).map
    (φ.map_s_comp_map _ (Localization.inverts (toSupportedQuotient f Z) (supportedKernel f Z).trW))
  rw [Functor.map_comp, hw] at h₁
  have h₂ := e.hom.naturality φ.s
  have h₃ := e.hom.naturality φ.f
  dsimp only [Functor.comp_map] at h₂ h₃
  rw [← cancel_epi (e.hom.app φ.X'), ← h₃, ← h₁, ← reassoc_of% h₂]
  simp

include hi in
/-- Let `𝒜` be a triangulated subcategory of the quotient for `Z` such that `Φ^Z_f` is surjective on
the morphisms from its objects and that `n ⊞ n⟦1⟧` is the image of one of its objects for every `n`
supported in `Z ∩ (|X| ∖ |U|)`.  If the functor `Φ` of the projection `Y ×_X U ⟶ U` is full, then so
is every functor from the quotient by `𝒜` to `D^b_{coh,|i|⁻¹(Z)}(U)` induced by `Φ^Z_f` and the
restriction. -/
private theorem full_of_comp_iso_quotientPush_comp_supportedPull (hU : IsNoetherianSpace U)
    (HU : (quotientPush (pullback.snd f i) hU (BaseChange.isProperHom_snd hf)
        (hZ.preimage (continuous_pointsMap B S hS i.hom))).Full)
    (hi' : IsFlatHom i) (A : ObjectProperty (SupportedQuotient f Z)) [A.IsTriangulated]
    [A.IsClosedUnderIsomorphisms]
    (hA : ∀ T, A T → (quotientPush f hX hf hZ).fullFrom T)
    (hn : ∀ n, (DbCohSupported X (Z ∩ (Set.range (ptsMap i))ᶜ)).inverseImage
      (DbCohSupported X Z).ι n →
        ∃ T, A T ∧ Nonempty ((quotientPush f hX hf hZ).obj T ≅ n ⊞ n⟦(1 : ℤ)⟧))
    {G : A.trW.Localization ⥤ (DbCohSupported U (ptsMap i ⁻¹' Z)).FullSubcategory}
    (α : A.trW.Q ⋙ G ≅
      quotientPush f hX hf hZ ⋙ supportedPull i hi' (subset_refl (ptsMap i ⁻¹' Z))) :
    G.Full := by
  let q := toSupportedQuotient f Z
  let p := pullback.snd f i
  let L₁ := supportedPull (pullback.fst f i) (isFlatHom_fst (f := f) hi')
    (preimage_ptsMap_fst_eq f i Z).subset
  let K := supportedKernel p (ptsMap i ⁻¹' Z)
  let N := (DbCohSupported Y (ptsMap f ⁻¹' Z ∩
    (Set.range (ptsMap (pullback.fst f i)))ᶜ)).inverseImage (DbCohSupported Y (ptsMap f ⁻¹' Z)).ι
  have ho : IsOpenImmersion B S hS (pullback.fst f i).hom :=
    isOpenImmersion_of_isPullback B S hS (IsPullback.of_hasPullback f i).flip hi
  have : L₁.IsLocalization N.trW := isLocalization_supportedPull_of_eq
    (BaseChange.isNoetherianSpace_of_isProperHom f hX hf) ho
      (hZ.preimage (continuous_pointsMap B S hS f.hom)) _ (preimage_ptsMap_fst_eq f i Z)
  have hH : K.inverseImage L₁ ≤ (q ⋙ A.trW.Q).kernel := fun C hC ↦ by
    obtain ⟨T, hT, ⟨e⟩⟩ := hn _ ((supportedKernel_supportedPull_iff hX hf hi hZ C).1 hC)
    let e' := (quotientPushIso f hX hf hZ).app C
    exact Functor.isZero_obj_of_prop_obj A.trW.Q hA hT
      (e ≪≫ (biprod.mapIso e' ((shiftFunctor _ (1 : ℤ)).mapIso e')).symm)
  have := Localization.essSurj q (supportedKernel f Z).trW
  have := Localization.essSurj A.trW.Q A.trW
  exact Functor.full_of_forall_exists_roof L₁ N.trW (H := q ⋙ A.trW.Q)
    (P := supportedPush p hU (BaseChange.isProperHom_snd hf)
      (hZ.preimage (continuous_pointsMap B S hS i.hom)))
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft q α ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (quotientPushIso f hX hf hZ) _ ≪≫
      supportedPushCompSupportedPullIso hX hU hf hi' hZ)
    K.trW (fun _ _ σ hσ ↦ Functor.isInvertedBy_trW_comp_Q q A hH _
      ((ObjectProperty.inverseImage_trW_iff K L₁ σ).2 hσ))
    fun _ _ u ↦ exists_trW_supportedPush_map_comp_eq hU _ _ u

/-- A property of the images of the complexes supported over `T'` holds on the essential image of
the quotient for `T'`. -/
private lemma prop_of_essImage_quotientInclusion {f : Y ⟶ X} {Z T' : Set (Pts X)} (h : T' ⊆ Z)
    (P : ObjectProperty (SupportedQuotient f Z)) [P.IsClosedUnderIsomorphisms]
    (H : ∀ A : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory, supp Y A.obj ⊆ ptsMap f ⁻¹' T' →
      P ((toSupportedQuotient f Z).obj A)) {T : SupportedQuotient f Z}
    (hT : (quotientInclusion f h).essImage T) : P T := by
  obtain ⟨E, ⟨e⟩⟩ := exists_iso_of_essImage_quotientInclusion h hT
  exact P.prop_of_iso e (H _ E.property.2)

/-- If all sums `n ⊞ n[1]` are images of objects of `A`, then all `n` are retracts of such
images. -/
private lemma le_retractClosure_map_of_iso_biprod {C D : Type*} [Category* C] [Category* D]
    [Preadditive D] [HasBinaryBiproducts D] [HasShift D ℤ] {F : C ⥤ D} {A : ObjectProperty C}
    {Q : ObjectProperty D}
    (h : ∀ n, Q n → ∃ T, A T ∧ Nonempty (F.obj T ≅ n ⊞ n⟦(1 : ℤ)⟧)) :
    Q ≤ (A.map F).retractClosure := fun n hn ↦ by
  obtain ⟨T, hT, ⟨e⟩⟩ := h n hn
  exact ⟨_, ObjectProperty.prop_map_obj _ _ hT,
    ⟨Retract.trans ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ (.ofIso e.symm)⟩⟩

include hi in
/-- **Gluing full faithfulness along an open subspace** ([Lan26m, Theorem 4.14], the last step of
the proof).  Let `i : U ⟶ X` be an open immersion, and set
`T' = Z ∩ (|X| ∖ |U|)`.  Suppose that the functor `Φ` of the projection `Y ×_X U ⟶ U` for `|i|⁻¹(Z)`
and `Φ^{T'}_f` are full, that the quotient for `T'` is a full subcategory of that for `Z`, and that
`Φ^Z_f` is surjective on the morphisms from and to the complexes supported over `T'`.  Then `Φ^Z_f`
is fully faithful.  It is `CategoryTheory.Functor.full_and_faithful_of_full_of_isLocalization_trW`,
which tests a functor on a triangulated subcategory and on the quotients by it, for the quotient for
`T'` and `D^b_{coh,T'}(X)`. -/
theorem full_and_faithful_quotientPush_of_isOpenImmersion (h : IsStructureUnitIso f)
    (hU : IsNoetherianSpace U) (hT' : IsClosed (Z ∩ (Set.range (ptsMap i))ᶜ))
    (HU : (quotientPush (pullback.snd f i) hU (BaseChange.isProperHom_snd hf)
        (hZ.preimage (continuous_pointsMap B S hS i.hom))).Full)
    [(quotientPush f hX hf hT').Full]
    (HI : (quotientInclusion f (Set.inter_subset_left :
        Z ∩ (Set.range (ptsMap i))ᶜ ⊆ Z)).Full ∧
      (quotientInclusion f (Set.inter_subset_left : Z ∩ (Set.range (ptsMap i))ᶜ ⊆ Z)).Faithful)
    (H₁ : ∀ A : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory,
      supp Y A.obj ⊆ ptsMap f ⁻¹' (Z ∩ (Set.range (ptsMap i))ᶜ) →
        (quotientPush f hX hf hZ).fullFrom ((toSupportedQuotient f Z).obj A))
    (H₂ : ∀ A : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory,
      supp Y A.obj ⊆ ptsMap f ⁻¹' (Z ∩ (Set.range (ptsMap i))ᶜ) →
        (quotientPush f hX hf hZ).fullTo ((toSupportedQuotient f Z).obj A)) :
    (quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful := by
  obtain ⟨_, _⟩ := HI
  let T' := Z ∩ (Set.range (ptsMap i))ᶜ
  have hT'Z : T' ⊆ Z := Set.inter_subset_left
  have hi' : IsFlatHom i := isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hi)
  let I := quotientInclusion f hT'Z
  let c := quotientInclusionCompQuotientPushIso f hX hf hT' hZ hT'Z
  let Φ := quotientPush f hX hf hZ
  let A' := (DbCohSupported X T').inverseImage (DbCohSupported X Z).ι
  let A := I.essImage
  have hA₁ (T) (hT : A T) : Φ.fullFrom T := prop_of_essImage_quotientInclusion hT'Z _ H₁ hT
  have hA₂ (T) (hT : A T) : Φ.fullTo T := prop_of_essImage_quotientInclusion hT'Z _ H₂ hT
  have hA₃ (T) (hT : A T) : A' (Φ.obj T) := by
    obtain ⟨E, ⟨e⟩⟩ := hT
    exact A'.prop_of_iso (c.symm.app E ≪≫ Φ.mapIso e) ((quotientPush f hX hf hT').obj E).property
  have hn (n) (hn : A' n) : ∃ T, A T ∧ Nonempty (Φ.obj T ≅ n ⊞ n⟦(1 : ℤ)⟧) := by
    obtain ⟨E, e⟩ := exists_iso_biprod_shift hX hf hZ h hT' hT'Z hn
    exact ⟨_, I.obj_mem_essImage E, e⟩
  have hd := le_retractClosure_map_of_iso_biprod hn
  let r := supportedPull i hi' (subset_refl (ptsMap i ⁻¹' Z))
  have : r.IsLocalization A'.trW := isLocalization_supportedPull hX i hi hZ
  have hAr : A ≤ (Φ ⋙ r).kernel := fun T hT ↦
    le_kernel_supportedPull i (isEtale_of_isOpenImmersion B S hS hi) Z _ (hA₃ T hT)
  let G := (Φ ⋙ r).liftVerdierQuotient hAr A.trW.Q
  let α : A.trW.Q ⋙ G ≅ Φ ⋙ r := (Φ ⋙ r).liftVerdierQuotientIso hAr A.trW.Q
  have : G.Full :=
    full_of_comp_iso_quotientPush_comp_supportedPull hX hf hi hZ hU HU hi' A hA₁ hn α
  exact Functor.full_and_faithful_of_full_of_isLocalization_trW A.trW.Q r G α
    (fun T hT ↦ Functor.map_bijective_of_fullFrom (hA₁ T hT))
    (fun T hT ↦ Functor.map_bijective_of_fullTo (hA₂ T hT)) hd
    (kernel_quotientPush_le_isZero f hX hf hZ)

end Open

/-! ### The gluing -/

/-- **Theorem 4.14** (`thm:ed-gluing`): let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished
square with `V` affine, `f : Y ⟶ X` a proper morphism of Noetherian algebraic spaces with
`𝒪_X ≅ Rf_*𝒪_Y`, and `Z` a closed subset of `|X|`.  If the functors `Φ` of the projections
`Y ×_X U ⟶ U` and `Y ×_X V ⟶ V`, for the preimages of `Z`, are fully faithful, then `Φ^Z_f` is fully
faithful.

Source statement: "In [Setup 4.9], let $Z \subseteq |X|$ be closed. Denote by
$p^\prime\colon Y \times_X U \to U$ the projection. Suppose that $\Phi^{Z \cap |U|}_{p^\prime}$ and
$\Phi^{|j|^{-1}(Z)}_p$ are fully faithful. Then $\Phi^Z_f$ is fully faithful."

For `Y ×_X U ⟶ U` only fullness is used.  That `U` and `V` are Noetherian follows from `hX`; the
hypotheses `hU` and `hV` only name it. -/
@[paper Lan26m "thm:ed-gluing"]
theorem full_and_faithful_quotientPush_of_square {V : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj V)] {j : Affine.space V ⟶ X} {U : Subfunctor X.1}
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (hU : IsNoetherianSpace (edsOpen B S hS hsq)) (hV : IsNoetherianSpace (Affine.space V))
    (HU : (quotientPush (pullback.snd f (edsOpenHom B S hS hsq)) hU (BaseChange.isProperHom_snd hf)
        (hZ.preimage (continuous_pointsMap B S hS (edsOpenHom B S hS hsq).hom))).Full)
    (HV : (quotientPush (pullback.snd f j) hV (BaseChange.isProperHom_snd hf)
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Full ∧
      (quotientPush (pullback.snd f j) hV (BaseChange.isProperHom_snd hf)
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Faithful) :
    (quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful := by
  let i := edsOpenHom B S hS hsq
  have hi : IsOpenImmersion B S hS i.hom := hsq.isOpenSubspace.2
  have hT' : IsClosed (Z ∩ (Set.range (ptsMap i))ᶜ) := hZ.inter
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ hi).isOpen_range.isClosed_compl
  have hTU : Z ∩ (Set.range (ptsMap i))ᶜ ⊆ edsComplementPoints B S hS U := Set.inter_subset_right
  obtain ⟨_, _⟩ := (full_and_faithful_quotientPush_of_subset hsq hX hf hT' hTU hZ
    Set.inter_subset_left hV HV).2
  exact full_and_faithful_quotientPush_of_isOpenImmersion hX hf hi hZ h hU hT' HU
    (full_and_faithful_quotientInclusion hsq hX hf hT' hTU Set.inter_subset_left)
    (fun A hA ↦ fullFrom_quotientPush hsq hX hf hT' hTU hZ Set.inter_subset_left A hA)
    fun A hA ↦ fullTo_quotientPush hsq hX hf hT' hTU hZ Set.inter_subset_left A hA

end DCAG.DirectImageLocalization
