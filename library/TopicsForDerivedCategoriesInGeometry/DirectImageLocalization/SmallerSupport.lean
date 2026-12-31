/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Basic
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Excision
public import TriangulatedCategories.ConservativeFunctor
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleLocality
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NoetherianBaseChange
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Factorization
import TriangulatedCategories.VerdierLocalization.VerdierQuotientFullyFaithful

/-!
# The functor `Φ^Z_f` on complexes with smaller support

Let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished square of Noetherian algebraic spaces with
`V` affine, `f : Y ⟶ X` a proper morphism, and `T' ⊆ Z` closed subsets of `|X|` with
`T' ⊆ |X| ∖ |U|`.  The Verdier quotient of `D^b_{coh,|f|⁻¹(T')}(Y)` by the kernel of `Rf_*` is a
full subcategory of that for `Z`.  If `Φ^{T'}_f` is fully faithful, then `Φ^Z_f` is bijective on the
morphisms from and to complexes supported over `T'`.

## Main results

* `DCAG.DirectImageLocalization.isNoetherianRing_and_isProperHom_pullback_snd`: the setup
  passes to the base change to `V`.
* `DCAG.DirectImageLocalization.exists_supportedKernel_fac`: a morphism from a complex
  supported over `T'` to one with direct image zero factors through one with both properties.
* `DCAG.DirectImageLocalization.exists_trW_supportedKernel_map_comp_eq`: the morphisms of
  the quotient from a complex supported over `T'`.
* `DCAG.DirectImageLocalization.full_and_faithful_quotientInclusion`: the quotient for `T'`
  is a full subcategory of that for `Z`.
* `DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_subset`: `Φ^{T'}_f` is
  fully faithful if the functor `Φ` of the base change to `V` is so for `|j|⁻¹(Z)`.
* `DCAG.DirectImageLocalization.bijective_quotientPush_map`: `Φ^Z_f` on the morphisms from
  and to complexes supported over `T'`.

## Implementation notes

The source takes `T' = Z ∩ (|X| ∖ |U|)`.  All closed subsets of it are allowed here, which contains
the case of the square formed by `X ∖ T'` and the identity of an affine `X` without rewriting.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 4.10 and
  Lemma 4.12.

## Tags

Verdier quotient, support, elementary distinguished square, derived direct image
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform BigFppfOver

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

/-- The images of the two directions of an isomorphism of functors cancel. -/
private lemma map_inv_app_comp_map_hom_app {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D} (i : F ≅ G) (L : D ⥤ E) (X : C) :
    L.map (i.inv.app X) ≫ L.map (i.hom.app X) = 𝟙 _ :=
  (Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (Iso.inv_hom_id_app _ X)).trans (CategoryTheory.Functor.map_id _ _))

/-- A morphism is the composite `a ≫ b` if the images under a functor which is injective on such
morphisms agree, where the image of the first factor is given. -/
private lemma comp_eq_of_map_eq_left {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {X Y Z : C} (h : Function.Injective (F.map (X := X) (Y := Z))) {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ Z} {a' : F.obj X ⟶ F.obj Y} (ha : F.map a = a') (hc : a' ≫ F.map b = F.map c) :
    a ≫ b = c :=
  h ((F.map_comp _ _).trans ((congrArg (· ≫ _) ha).trans hc))

/-- A morphism is the composite `a ≫ b` if the images under a functor which is injective on such
morphisms agree, where the image of the second factor is given. -/
private lemma comp_eq_of_map_eq_right {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {X Y Z : C} (h : Function.Injective (F.map (X := X) (Y := Z))) {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ Z} {b' : F.obj Y ⟶ F.obj Z} (hb : F.map b = b') (hc : F.map a ≫ b' = F.map c) :
    a ≫ b = c :=
  h ((F.map_comp _ _).trans ((congrArg (_ ≫ ·) hb).trans hc))

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ X} {V : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj V)]
  {j : Affine.space V ⟶ X} {U : Subfunctor X.1}
  (hsq : IsElementaryDistinguishedSquare B S hS X.2 U j.hom) (hX : IsNoetherianSpace X)
  (hf : IsProperHom f) {T' Z : Set (Pts X)} (hT' : IsClosed T')
  (hT'U : T' ⊆ edsComplementPoints B S hS U)

omit [IsAffine ((toScheme B S hS).obj V)] in
/-- The complement of a closed subset `T'` of `|X|` and the identity of `X` form an elementary
distinguished square with closed complement `T'`. -/
theorem exists_isElementaryDistinguishedSquare_id (X : AlgebraicSpaces B S hS) {T' : Set (Pts X)}
    (hT' : IsClosed T') : ∃ U : Subfunctor X.1,
      IsElementaryDistinguishedSquare B S hS X.2 U (𝟙 X : X ⟶ X).hom ∧
        edsComplementPoints B S hS U = T' := by
  refine ⟨openSubspaceOfPoints B S hS X.1 T'ᶜ, isElementaryDistinguishedSquare_of_isOpenImmersion
    (isOpenSubspace_openSubspaceOfPoints B S hS X.2 _ hT'.isOpen_compl)
    (isOpenImmersion_of_isIso B S hS (𝟙 X.1)) ?_, ?_⟩
  · exact Set.eq_univ_of_forall fun x ↦ .inr ⟨x, by simp [ptsMap]⟩
  · rw [edsComplementPoints, range_pointsMap_ι_openSubspaceOfPoints, compl_compl]

omit [IsAffine ((toScheme B S hS).obj V)] in
/-- The inclusion of `D^b_{coh,T'}(X)` into `D^b_{coh,Z}(X)` is fully faithful. -/
theorem full_and_faithful_supportedInclusion {T' Z : Set (Pts X)} (h : T' ⊆ Z) :
    (supportedInclusion h).Full ∧ (supportedInclusion h).Faithful :=
  ⟨ObjectProperty.instFullFullSubcategoryLift .., ObjectProperty.instFaithfulFullSubcategoryLift ..⟩

omit [IsAffine ((toScheme B S hS).obj V)] in
include hf in
/-- The base change morphisms `Lj^*Rf_*E ⟶ Rp_*Lq^*E` for the projections `p` and `q` of `Y ×_X V`,
natural in `E` and invertible if `j` is flat and `E` has quasi-coherent cohomology. -/
private theorem exists_baseChange (hj : IsFlatHom j) :
    ∃ β : ∀ E : D B S hS Y, (pull j).obj ((push f).obj E) ⟶
        (push (pullback.snd f j)).obj ((pull (pullback.fst f j)).obj E),
      (∀ E, Dqc Y E → IsIso (β E)) ∧ ∀ {E E' : D B S hS Y} (a : E ⟶ E'),
        (pull j).map ((push f).map a) ≫ β E' =
          β E ≫ (push (pullback.snd f j)).map ((pull (pullback.fst f j)).map a) :=
  ⟨fun E ↦ smallEtaleDerivedModuleBaseChangeMap B S hS f j (pullback.snd f j) (pullback.fst f j)
      pullback.condition E,
    fun _ hE ↦ isIso_baseChangeMap f j (isQuasiCompact_of_isProper hf)
      (isQuasiSeparated_of_isProper hf) (.inr hj) hE,
    fun a ↦ baseChangeMap_naturality f j a⟩

/-! ### The setup -/

include hsq hX hf in
/-- **Remark 4.10** (`rem:pointwise-square`): let `(U ⊆ X, j : V ⟶ X)` be an elementary
distinguished square with `V = Spec A` affine, `f : Y ⟶ X` a proper morphism to a Noetherian
algebraic space with `𝒪_X ≅ Rf_*𝒪_Y`, and `p : Y ×_X V ⟶ V` the projection.  Then `A` is Noetherian,
`p` is a proper morphism to a Noetherian algebraic space with `𝒪_V ≅ Rp_*𝒪`, and Lemma 4.7 applies:
for every closed subset `T'` of `|X| ∖ |U|`, the restrictions to `V` and to `Y ×_X V` are
equivalences on the complexes supported over `T'` and on the Verdier quotients.

Source statement: "In [Setup 4.9], $A$ is Noetherian (see [Lemma 2.4 (5)]). Moreover, $p$ satisfies
[Setup 4.1] (see [Remark 4.2 (2)]) and [Lemma 4.7] applies." -/
@[paper Lan26m "rem:pointwise-square"]
theorem isNoetherianRing_and_isProperHom_pullback_snd (h : IsStructureUnitIso f) :
    IsNoetherianRing Γ((toScheme B S hS).obj V, ⊤) ∧
      (IsNoetherianSpace (Affine.space V) ∧ IsProperHom (pullback.snd f j) ∧
        IsStructureUnitIso (pullback.snd f j)) ∧
      ∀ {T' : Set (Pts X)}, IsClosed T' → T' ⊆ edsComplementPoints B S hS U →
        (supportedPull j (isFlat_of_isEtale B S hS hsq.isEtale)
          (subset_refl (ptsMap j ⁻¹' T'))).IsEquivalence ∧
        (supportedPull (pullback.fst f j)
          (isFlatHom_fst (f := f) (isFlat_of_isEtale B S hS hsq.isEtale))
          (preimage_ptsMap_fst_eq f j T').subset).IsEquivalence ∧
        (quotientPull hf (isFlat_of_isEtale B S hS hsq.isEtale) T').IsEquivalence := by
  have hV := BaseChange.isNoetherianSpace_yonedaSpace_of_isEtale hX V ‹_› j hsq.isEtale
  exact ⟨isNoetherianRing_of_isEtale hX.2.2 j hsq.isEtale,
    ⟨hV, BaseChange.isProperHom_snd hf, h.pullback_snd hf (isFlat_of_isEtale B S hS hsq.isEtale)⟩,
    fun hT' hT'U ↦ ⟨isEquivalence_supportedPull hsq hX hV hT' hT'U rfl,
      isEquivalence_supportedPull_pullback_fst hsq hf hX hV hT' hT'U,
      isEquivalence_quotientPull hsq hf hX hV hT' hT'U⟩⟩

/-! ### Factorizations -/

include hsq hX hf hT' hT'U

/-- Every bounded coherent complex on `Y ×_X V` supported over `|j|⁻¹(T')` is the restriction of a
bounded coherent complex on `Y` supported over `T'`, whose direct image is zero if that of the given
complex is so. -/
theorem exists_iso_pull_fst {M : D B S hS (pullback f j)}
    (hM : DbCohSupported _ (ptsMap (pullback.snd f j) ⁻¹' (ptsMap j ⁻¹' T')) M) :
    ∃ (K : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory)
      (_ : (pull (pullback.fst f j)).obj K.obj ≅ M),
        IsZero ((push (pullback.snd f j)).obj M) → supportedKernel f T' K := by
  have hV := BaseChange.isNoetherianSpace_yonedaSpace_of_isEtale hX V ‹_› j hsq.isEtale
  have := isEquivalence_supportedPull_pullback_fst hsq hf hX hV hT' hT'U
  let G := supportedPull (pullback.fst f j)
    (isFlatHom_fst (f := f) (isFlat_of_isEtale B S hS hsq.isEtale))
    (preimage_ptsMap_fst_eq f j T').subset
  let e := (ObjectProperty.ι _).mapIso (G.objObjPreimageIso ⟨M, hM⟩)
  refine ⟨G.objPreimage ⟨M, hM⟩, e, fun h ↦ ?_⟩
  rw [supportedKernel_eq_inverseImage hsq hf hX hV hT' hT'U]
  exact h.of_iso ((push (pullback.snd f j)).mapIso e)

/-- Let `A` and `D` be bounded coherent complexes on `Y`, with `A` supported over `T'`.  There is a
morphism `e : K ⟶ D` from a bounded coherent complex supported over `T'` such that `Rf_*K = 0` if
`Rf_*D = 0`, every morphism `A ⟶ D` factors through `e`, and the restriction to `V` of every
morphism `Rf_*A ⟶ Rf_*D` factors through that of `Rf_*e`. -/
theorem exists_supported_and_forall_exists_comp_eq {A D : D B S hS Y}
    (hA : DbCohSupported Y (ptsMap f ⁻¹' T') A) (hD : DbCoh Y D) :
    ∃ (K : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory) (e : K.obj ⟶ D),
      (IsZero ((push f).obj D) → supportedKernel f T' K) ∧
      (∀ φ : A ⟶ D, ∃ a, a ≫ e = φ) ∧
      ∀ u : (push f).obj A ⟶ (push f).obj D,
        ∃ s, s ≫ (pull j).map ((push f).map e) = (pull j).map u := by
  have hj : IsFlatHom j := isFlat_of_isEtale B S hS hsq.isEtale
  have hV := BaseChange.isNoetherianSpace_yonedaSpace_of_isEtale hX V ‹_› j hsq.isEtale
  obtain ⟨β, hβ, hn⟩ := exists_baseChange (f := f) hf hj
  have hAq := ((supportedPull (pullback.fst f j) (isFlatHom_fst (f := f) hj)
    (preimage_ptsMap_fst_eq f j T').subset).obj ⟨A, hA⟩).property
  obtain ⟨M, π, hM, hM₀, h₁, h₂⟩ := exists_dbCohSupported_and_forall_exists_comp_eq hV
    (BaseChange.isProperHom_snd hf) (hT'.preimage (continuous_pointsMap B S hS j.hom)) hAq
      (dbCoh_pull_of_isFlat (pullback.fst f j) (isFlatHom_fst hj) hD)
  obtain ⟨K, ε, hK⟩ := exists_iso_pull_fst hsq hX hf hT' hT'U hM
  have hq := isElementaryDistinguishedSquare_pullback_fst hsq f
  have hT'Y := preimage_subset_edsComplementPoints_preimage (f := f) hT'U
  have hbij {E : AlgebraicSpace.D B S hS Y} (hE : DbCohSupported Y (ptsMap f ⁻¹' T') E) :=
    bijective_pull_map_of_supp_subset_source hq (hE.2.trans hT'Y) D
  have := hβ _ hA.1.1.2
  have := hβ _ hD.1.2
  have := hβ _ K.property.1.1.2
  obtain ⟨e, he⟩ := (hbij K.property).2 (ε.hom ≫ π)
  refine ⟨K, e, fun h ↦ hK (hM₀ ((isZero_pull_obj j h).of_iso (asIso (β D)).symm)),
    fun φ ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h₁ ((pull (pullback.fst f j)).map φ)
    obtain ⟨a', ha'⟩ := (bijective_pull_map_of_supp_subset_source hq (hA.2.trans hT'Y) K.obj).2
      (a ≫ ε.inv)
    exact ⟨a', (hbij hA).1 (by simp_all)⟩
  · obtain ⟨w, hw⟩ := h₂ (inv (β A) ≫ (pull j).map u ≫ β D)
    refine ⟨β A ≫ w ≫ (push (pullback.snd f j)).map ε.inv ≫ inv (β K.obj), ?_⟩
    dsimp only at he
    refine (IsIso.mono_of_iso (β D)).right_cancellation _ _ ?_
    simp only [Category.assoc]
    rw [hn e, IsIso.inv_hom_id_assoc, he, ← Functor.map_comp,
      Iso.inv_hom_id_assoc, hw, IsIso.hom_inv_id_assoc]

/-- Let `A` and `D` be bounded coherent complexes on `Y`, with `A` supported over `T'`.  There is a
morphism `e : D ⟶ K` to a bounded coherent complex supported over `T'` such that the
restriction to `V` of every morphism `Rf_*D ⟶ Rf_*A` factors through that of `Rf_*e`. -/
theorem exists_supported_and_forall_exists_eq_comp {A D : D B S hS Y}
    (hA : DbCohSupported Y (ptsMap f ⁻¹' T') A) (hD : DbCoh Y D) :
    ∃ (K : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory) (e : D ⟶ K.obj),
      ∀ u : (push f).obj D ⟶ (push f).obj A,
        ∃ s, (pull j).map ((push f).map e) ≫ s = (pull j).map u := by
  have hj : IsFlatHom j := isFlat_of_isEtale B S hS hsq.isEtale
  have hV := BaseChange.isNoetherianSpace_yonedaSpace_of_isEtale hX V ‹_› j hsq.isEtale
  have hp : IsProperHom (pullback.snd f j) := BaseChange.isProperHom_snd hf
  obtain ⟨β, hβ, hn⟩ := exists_baseChange (f := f) hf hj
  have hAq := ((supportedPull (pullback.fst f j) (isFlatHom_fst (f := f) hj)
    (preimage_ptsMap_fst_eq f j T').subset).obj ⟨A, hA⟩).property
  obtain ⟨M, ι, hM, -, -, h₂⟩ := exists_dbCohSupported_and_forall_exists_eq_comp hV hp
    (hT'.preimage (continuous_pointsMap B S hS j.hom)) hAq
      (dbCoh_pull_of_isFlat (pullback.fst f j) (isFlatHom_fst hj) hD)
  obtain ⟨K, ε, -⟩ := exists_iso_pull_fst hsq hX hf hT' hT'U hM
  have := hβ _ hA.1.1.2
  have := hβ _ hD.1.2
  have := hβ _ K.property.1.1.2
  obtain ⟨e, he⟩ := (bijective_pull_map_of_supp_subset_target
    (isElementaryDistinguishedSquare_pullback_fst hsq f)
      (K.property.2.trans (preimage_subset_edsComplementPoints_preimage hT'U)) D).2 (ι ≫ ε.inv)
  refine ⟨K, e, fun u ↦ ?_⟩
  obtain ⟨w, hw⟩ := h₂ (inv (β D) ≫ (pull j).map u ≫ β A)
  refine ⟨β K.obj ≫ (push (pullback.snd f j)).map ε.hom ≫ w ≫ inv (β A), ?_⟩
  dsimp only at he
  rw [reassoc_of% (hn e), he,
    ← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, reassoc_of% hw]
  simp

/-- **Lemma 4.12** (`lem:cross`), (1): let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished
square with `V` affine, `f : Y ⟶ X` a proper morphism to a Noetherian algebraic space, and
`T' ⊆ |X| ∖ |U|` a closed subset.  Every morphism `A ⟶ K` of bounded coherent complexes on `Y` with
`A` supported over `T'` and `Rf_*K = 0` factors through a bounded coherent complex supported over
`T'` with direct image zero.

Source statement: "In [Setup 4.9], let $Z \subseteq |X|$ be closed. [...] Let
$B \in D^b_{\operatorname{coh},|f|^{-1}(Z \cap T)}(Y)$. Suppose that
$\kappa \in D^b_{\operatorname{coh}}(Y)$ satisfies $\mathbf{R}f_\ast\kappa = 0$. Then every morphism
$B \to \kappa$ factors through an object of $\mathcal{K}_{Z \cap T}$."  It is the case
`T' = Z ∩ (|X| ∖ |U|)`.  The isomorphism $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ of the
setup is not needed in this lemma. -/
@[paper Lan26m "lem:cross-factor"]
theorem exists_supportedKernel_fac {A K : D B S hS Y}
    (hA : DbCohSupported Y (ptsMap f ⁻¹' T') A) (hK : DbCoh Y K) (hK' : IsZero ((push f).obj K))
    (φ : A ⟶ K) :
    ∃ (E : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory) (_ : supportedKernel f T' E)
      (a : A ⟶ E.obj) (b : E.obj ⟶ K), a ≫ b = φ := by
  obtain ⟨E, e, hE, h, -⟩ :=
    exists_supported_and_forall_exists_comp_eq hsq hX hf hT' hT'U hA hK
  obtain ⟨a, ha⟩ := h φ
  exact ⟨E, hE hK', a, e, ha⟩

/-! ### The quotients -/

/-- The factorization of `exists_supportedKernel_fac` in the category of the complexes supported
over `Z`. -/
theorem exists_supportedKernel_map_comp_eq (h : T' ⊆ Z)
    (A : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory)
    ⦃K : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory⦄ (hK : supportedKernel f Z K)
    (φ : (supportedInclusion (Set.preimage_mono h)).obj A ⟶ K) :
    ∃ (E : _) (_ : supportedKernel f T' E) (a : A ⟶ E)
      (b : (supportedInclusion (Set.preimage_mono h)).obj E ⟶ K),
      (supportedInclusion (Set.preimage_mono h)).map a ≫ b = φ := by
  obtain ⟨E, hE, a, b, hab⟩ :=
    exists_supportedKernel_fac hsq hX hf hT' hT'U A.property K.property.1 hK φ.hom
  exact ⟨E, hE, ObjectProperty.homMk a, ObjectProperty.homMk b, ObjectProperty.hom_ext _ hab⟩

/-- **Lemma 4.12** (`lem:cross`), (2): in the situation of (1), let `Z` be a subset of `|X|` that
contains `T'`.  Every morphism `w : A ⟶ D` of the Verdier quotient of `D^b_{coh,|f|⁻¹(Z)}(Y)` by the
kernel of `Rf_*`, with `A` supported over `T'`, is represented by a roof `A ⟵ A' ⟶ D` whose first
leg is a morphism of `D^b_{coh,|f|⁻¹(T')}(Y)` with cone in the kernel of `Rf_*`.

Source statement: "Let $B \in D^b_{\operatorname{coh},|f|^{-1}(Z \cap T)}(Y)$ and
$D \in D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$. Then every morphism $B \to D$ of $\mathcal{Q}_Z$ is
represented by a roof $B \xleftarrow{\sigma} B^\prime \xrightarrow{v} D$ with
$B^\prime \in D^b_{\operatorname{coh},|f|^{-1}(Z \cap T)}(Y)$ and
$\operatorname{cone}(\sigma) \in \mathcal{K}_{Z \cap T}$." -/
@[paper Lan26m "lem:cross-roof"]
theorem exists_trW_supportedKernel_map_comp_eq (h : T' ⊆ Z)
    (A : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory)
    (D : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory)
    (w : (toSupportedQuotient f Z).obj ((supportedInclusion (Set.preimage_mono h)).obj A) ⟶
      (toSupportedQuotient f Z).obj D) :
    ∃ (A' : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory) (σ : A' ⟶ A)
      (v : (supportedInclusion (Set.preimage_mono h)).obj A' ⟶ D), (supportedKernel f T').trW σ ∧
        (toSupportedQuotient f Z).map ((supportedInclusion (Set.preimage_mono h)).map σ) ≫ w =
          (toSupportedQuotient f Z).map v :=
  Functor.exists_trW_map_comp_eq (A₀ := supportedKernel f T') (A := supportedKernel f Z)
    (F := supportedInclusion (Set.preimage_mono h)) (toSupportedQuotient f Z)
    (exists_supportedKernel_map_comp_eq hsq hX hf hT' hT'U h A) w

/-- **Lemma 4.12** (`lem:cross`), (3): in the situation of (1), let `Z` be a subset of `|X|` that
contains `T'`.  The functor from the Verdier quotient of `D^b_{coh,|f|⁻¹(T')}(Y)` by the kernel of
`Rf_*` to that of `D^b_{coh,|f|⁻¹(Z)}(Y)` induced by the inclusion is fully faithful.

Source statement: "The functor $\mathcal{Q}_{Z \cap T} \to \mathcal{Q}_Z$ induced by the inclusion
is fully faithful." -/
@[paper Lan26m "lem:cross-ff"]
theorem full_and_faithful_quotientInclusion (h : T' ⊆ Z) :
    (quotientInclusion f h).Full ∧ (quotientInclusion f h).Faithful := by
  obtain ⟨_, _⟩ := full_and_faithful_supportedInclusion (Set.preimage_mono (f := ptsMap f) h)
  exact Functor.full_and_faithful_of_exists_fac (A₀ := supportedKernel f T')
    (A := supportedKernel f Z)
    (F := supportedInclusion (Set.preimage_mono h)) (toSupportedQuotient f T')
    (toSupportedQuotient f Z) (quotientInclusion f h) (quotientInclusionIso f h)
    (exists_supportedKernel_map_comp_eq hsq hX hf hT' hT'U h)

/-- In the situation of (1), let `Z` be a closed subset of `|X|` that contains `T'`.  If `Φ^Z_f` is
fully faithful, then so is `Φ^{T'}_f`. -/
theorem full_and_faithful_quotientPush_mono (hZ : IsClosed Z) (h : T' ⊆ Z)
    (H : (quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful) :
    (quotientPush f hX hf hT').Full ∧ (quotientPush f hX hf hT').Faithful := by
  obtain ⟨_, _⟩ := H
  obtain ⟨_, _⟩ := full_and_faithful_quotientInclusion hsq hX hf hT' hT'U h
  let e := quotientInclusionCompQuotientPushIso f hX hf hT' hZ h
  obtain ⟨_, _⟩ := full_and_faithful_supportedInclusion h
  have := Functor.Full.of_iso e
  have := Functor.Faithful.of_iso e
  exact ⟨Functor.Full.of_comp_faithful _ (supportedInclusion h),
    Functor.Faithful.of_comp _ (supportedInclusion h)⟩

omit hsq hX hf hT' hT'U in
/-- Let `p : Q ⟶ V` be a proper morphism to a Noetherian affine scheme and `T' ⊆ Z` closed subsets
of `|V|`.  If `Φ^Z_p` is fully faithful, then so is `Φ^{T'}_p`. -/
theorem full_and_faithful_quotientPush_mono_of_isAffine {Q : AlgebraicSpaces B S hS}
    {p : Q ⟶ Affine.space V} (hV : IsNoetherianSpace (Affine.space V)) (hp : IsProperHom p)
    {T' Z : Set (Pts (Affine.space V))} (hT' : IsClosed T') (hZ : IsClosed Z) (h : T' ⊆ Z)
    (H : (quotientPush p hV hp hZ).Full ∧ (quotientPush p hV hp hZ).Faithful) :
    (quotientPush p hV hp hT').Full ∧ (quotientPush p hV hp hT').Faithful := by
  obtain ⟨U, hU, hUT'⟩ := exists_isElementaryDistinguishedSquare_id (Affine.space V) hT'
  exact full_and_faithful_quotientPush_mono hU hV hp hT' hUT'.ge hZ h H

/-- **Lemma 4.12** (`lem:cross`), (4): in the situation of (1), let `Z` be a closed subset of `|X|`
that contains `T'`, and let `p : Y ×_X V ⟶ V` be the projection.  If the functor `Φ` of `p` for
`|j|⁻¹(Z)` is fully faithful, then so are the functor `Φ` of `p` for `|j|⁻¹(T')` and `Φ^{T'}_f`.

Source statement: "Suppose that $\Phi^{|j|^{-1}(Z)}_p$ is fully faithful. Then
$\Phi^{|j|^{-1}(Z \cap T)}_p$ and $\Phi^{Z \cap T}_f$ are fully faithful."

That `V` is Noetherian follows from `hX`; the hypothesis `hV` only names it. -/
@[paper Lan26m "lem:cross-restrict"]
theorem full_and_faithful_quotientPush_of_subset (hZ : IsClosed Z) (h : T' ⊆ Z)
    (hV : IsNoetherianSpace (Affine.space V))
    (H : (quotientPush (pullback.snd f j) hV (BaseChange.isProperHom_snd hf)
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Full ∧
      (quotientPush (pullback.snd f j) hV (BaseChange.isProperHom_snd hf)
        (hZ.preimage (continuous_pointsMap B S hS j.hom))).Faithful) :
    ((quotientPush (pullback.snd f j) hV (BaseChange.isProperHom_snd hf)
        (hT'.preimage (continuous_pointsMap B S hS j.hom))).Full ∧
      (quotientPush (pullback.snd f j) hV (BaseChange.isProperHom_snd hf)
        (hT'.preimage (continuous_pointsMap B S hS j.hom))).Faithful) ∧
      (quotientPush f hX hf hT').Full ∧ (quotientPush f hX hf hT').Faithful := by
  have h₁ := full_and_faithful_quotientPush_mono_of_isAffine hV (BaseChange.isProperHom_snd hf)
    (hT'.preimage (continuous_pointsMap B S hS j.hom))
      (hZ.preimage (continuous_pointsMap B S hS j.hom)) (Set.preimage_mono h) H
  have h₂ := quotientPush_iff_quotientPush_pullback_snd hsq hf hX hV hT' hT'U
  exact ⟨h₁, h₂.1.2 h₁.1, h₂.2.1.2 h₁.2⟩

omit hsq hX hf hT' hT'U in
/-- Cancellation of four pairs of mutually inverse morphisms in a composite. -/
private theorem comp_eq_of_comp_eq_id {C : Type*} [Category* C] {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : C}
    {a : X₁ ⟶ X₂} {a' : X₂ ⟶ X₁} {m : X₁ ⟶ X₃} {b : X₃ ⟶ X₄} {b' : X₄ ⟶ X₃} {s : X₃ ⟶ X₅}
    {c : X₅ ⟶ X₆} {c' : X₆ ⟶ X₅} {n : X₅ ⟶ X₇} {d : X₇ ⟶ X₈} {d' : X₈ ⟶ X₇} (ha : a ≫ a' = 𝟙 _)
    (hb : b ≫ b' = 𝟙 _) (hc : c ≫ c' = 𝟙 _) (hd : d ≫ d' = 𝟙 _) :
    a ≫ a' ≫ m ≫ b ≫ b' ≫ s ≫ c ≫ c' ≫ n ≫ d ≫ d' = m ≫ s ≫ n := by
  rw [reassoc_of% ha, reassoc_of% hb, reassoc_of% hc, hd, Category.comp_id]

omit [IsAffine ((toScheme B S hS).obj V)] in
/-- In the situation of (1), let `Z` be a closed subset of `|X|` that contains `T'`, and suppose
that the functor `Φ` of the projection `Y ×_X V ⟶ V` for `|j|⁻¹(T')` is full.  For bounded coherent
complexes `A` and `K` supported over `T'`, every morphism `s` between the restrictions of `Rf_*A`
and `Rf_*K` to `V` is the restriction of the image under `Φ^Z_f` of a morphism `w` of the Verdier
quotient for `Z`. -/
theorem exists_quotientPush_map_eq (hZ : IsClosed Z) (h : T' ⊆ Z)
    (hV : IsNoetherianSpace (Affine.space V))
    [(quotientPush (pullback.snd f j) hV (BaseChange.isProperHom_snd hf)
      (hT'.preimage (continuous_pointsMap B S hS j.hom))).Full]
    (A K : (DbCohSupported Y (ptsMap f ⁻¹' T')).FullSubcategory)
    (s : (pull j).obj ((push f).obj A.obj) ⟶ (pull j).obj ((push f).obj K.obj)) :
    ∃ (t : (push f).obj A.obj ⟶ (push f).obj K.obj)
      (w : (toSupportedQuotient f Z).obj ((supportedInclusion (Set.preimage_mono h)).obj A) ⟶
        (toSupportedQuotient f Z).obj ((supportedInclusion (Set.preimage_mono h)).obj K)),
      (pull j).map t = s ∧
        (quotientPush f hX hf hZ).map w = (quotientPushIso f hX hf hZ).hom.app _ ≫
          (supportedInclusion h).map (X := (supportedPush f hX hf hT').obj A)
            (Y := (supportedPush f hX hf hT').obj K) (ObjectProperty.homMk t) ≫
              (quotientPushIso f hX hf hZ).inv.app _ := by
  have hj : IsFlatHom j := isFlat_of_isEtale B S hS hsq.isEtale
  let r := supportedPull j hj (subset_refl (ptsMap j ⁻¹' T'))
  have := isEquivalence_quotientPull hsq hf hX hV hT' hT'U
  have : (quotientPush f hX hf hT' ⋙ r).Full :=
    .of_iso (quotientPushCompSupportedPullIso hX hV hf hj hT').symm
  let i := quotientPushIso f hX hf hT'
  let s' : r.obj ((supportedPush f hX hf hT').obj A) ⟶ r.obj ((supportedPush f hX hf hT').obj K) :=
    ObjectProperty.homMk s
  obtain ⟨w, hw'⟩ := (quotientPush f hX hf hT' ⋙ r).map_surjective
    (r.map (i.hom.app A) ≫ s' ≫ r.map (i.inv.app K))
  let t' := i.inv.app A ≫ (quotientPush f hX hf hT').map w ≫ i.hom.app K
  have hw : (quotientPush f hX hf hT').map w = i.hom.app A ≫ t' ≫ i.inv.app K := by simp [t']
  have ht : r.map t' = s' := by
    dsimp only [Functor.comp_map] at hw'
    simp only [t', Functor.map_comp, hw', Category.assoc]
    simp [← Functor.map_comp, ← Functor.map_comp_assoc]
  refine ⟨t'.hom, (quotientInclusionIso f h).inv.app A ≫ (quotientInclusion f h).map w ≫
    (quotientInclusionIso f h).hom.app K,
    congrArg (fun m ↦ m.hom) ht, ?_⟩
  let c := quotientInclusionCompQuotientPushIso f hX hf hT' hZ h
  have hc : (quotientPush f hX hf hZ).map ((quotientInclusion f h).map w) = c.hom.app _ ≫
      (supportedInclusion h).map ((quotientPush f hX hf hT').map w) ≫ c.inv.app _ := by
    rw [← Functor.comp_map, ← Functor.comp_map, ← c.hom.naturality_assoc, Iso.hom_inv_id_app,
      Category.comp_id]
  have hk := map_inv_app_comp_map_hom_app (quotientInclusionIso f h) (quotientPush f hX hf hZ)
  have hi := map_inv_app_comp_map_hom_app (quotientPushIso f hX hf hT') (supportedInclusion h)
  rw [Functor.map_comp, Functor.map_comp, hc, hw, quotientInclusionCompQuotientPushIso_hom_app,
    quotientInclusionCompQuotientPushIso_inv_app]
  simp only [Functor.map_comp, Category.assoc]
  exact comp_eq_of_comp_eq_id (hk A) (hi A) (hi K) (hk K)

/-- In the situation of (1), let `Z` be a closed subset of `|X|` that contains `T'`, and suppose
that `Φ^{T'}_f` is full.  Then `Φ^Z_f` is surjective on the morphisms from every complex supported
over `T'`. -/
theorem fullFrom_quotientPush (hZ : IsClosed Z) (h : T' ⊆ Z) [(quotientPush f hX hf hT').Full]
    (A : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory)
    (hA : supp Y A.obj ⊆ ptsMap f ⁻¹' T') :
    (quotientPush f hX hf hZ).fullFrom ((toSupportedQuotient f Z).obj A) := by
  intro D' u
  have hV := BaseChange.isNoetherianSpace_yonedaSpace_of_isEtale hX V ‹_› j hsq.isEtale
  have := (quotientPush_iff_quotientPush_pullback_snd hsq hf hX hV hT' hT'U).1.1 inferInstance
  have := Localization.essSurj (toSupportedQuotient f Z) (supportedKernel f Z).trW
  let q := toSupportedQuotient f Z
  let i := quotientPushIso f hX hf hZ
  let D := q.objPreimage D'
  let e₀ := q.objObjPreimageIso D'
  let u' := i.inv.app A ≫ u ≫ (quotientPush f hX hf hZ).map e₀.inv ≫ i.hom.app D
  obtain ⟨K, e, -, -, he⟩ := exists_supported_and_forall_exists_comp_eq hsq hX hf hT' hT'U
    (A := A.obj) ⟨A.property.1, hA⟩ D.property.1
  obtain ⟨s, hs⟩ := he u'.hom
  obtain ⟨t, w, hts, hw⟩ :=
    exists_quotientPush_map_eq hsq hX hf hT' hT'U hZ h hV ⟨A.obj, A.property.1, hA⟩ K s
  -- the morphisms on `X` agree because their restrictions to `V` do
  have ht := comp_eq_of_map_eq_left (F := pull j) (bijective_pull_map_of_supp_subset_source hsq
    ((dbCohSupported_push f hX hf hT' _ ⟨A.property.1, hA⟩).2.trans hT'U) _).1 hts hs
  let e' : (supportedInclusion (Set.preimage_mono h)).obj K ⟶ D := ObjectProperty.homMk e
  let t' : (supportedPush f hX hf hT').obj ⟨A.obj, A.property.1, hA⟩ ⟶
    (supportedPush f hX hf hT').obj K := ObjectProperty.homMk t
  have ht' : (supportedInclusion h).map t' ≫ (supportedPush f hX hf hZ).map e' = u' :=
    ObjectProperty.hom_ext _ ht
  refine ⟨w ≫ q.map e' ≫ e₀.hom, ?_⟩
  have hn := i.inv.naturality e'
  dsimp only [Functor.comp_map] at hn
  rw [Functor.map_comp, Functor.map_comp, hw, Category.assoc, Category.assoc,
    ← reassoc_of% hn, reassoc_of% ht']
  simp only [u', Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]
  exact i.hom_inv_id_app_assoc A u

/-- In the situation of (1), let `Z` be a closed subset of `|X|` that contains `T'`, and suppose
that `Φ^{T'}_f` is full.  Then `Φ^Z_f` is surjective on the morphisms to every complex supported
over `T'`. -/
theorem fullTo_quotientPush (hZ : IsClosed Z) (h : T' ⊆ Z) [(quotientPush f hX hf hT').Full]
    (D : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory)
    (hD : supp Y D.obj ⊆ ptsMap f ⁻¹' T') :
    (quotientPush f hX hf hZ).fullTo ((toSupportedQuotient f Z).obj D) := by
  intro A' u
  have hV := BaseChange.isNoetherianSpace_yonedaSpace_of_isEtale hX V ‹_› j hsq.isEtale
  have := (quotientPush_iff_quotientPush_pullback_snd hsq hf hX hV hT' hT'U).1.1 inferInstance
  have := Localization.essSurj (toSupportedQuotient f Z) (supportedKernel f Z).trW
  let q := toSupportedQuotient f Z
  let i := quotientPushIso f hX hf hZ
  let A := q.objPreimage A'
  let e₀ := q.objObjPreimageIso A'
  let u' := i.inv.app A ≫ (quotientPush f hX hf hZ).map e₀.hom ≫ u ≫ i.hom.app D
  obtain ⟨K, e, he⟩ := exists_supported_and_forall_exists_eq_comp hsq hX hf hT' hT'U
    (A := D.obj) ⟨D.property.1, hD⟩ A.property.1
  obtain ⟨s, hs⟩ := he u'.hom
  obtain ⟨t, w, hts, hw⟩ :=
    exists_quotientPush_map_eq hsq hX hf hT' hT'U hZ h hV K ⟨D.obj, D.property.1, hD⟩ s
  -- the morphisms on `X` agree because their restrictions to `V` do
  have ht := comp_eq_of_map_eq_right (F := pull j) (bijective_pull_map_of_supp_subset_target hsq
    ((dbCohSupported_push f hX hf hT' _ ⟨D.property.1, hD⟩).2.trans hT'U) _).1 hts hs
  let e' : A ⟶ (supportedInclusion (Set.preimage_mono h)).obj K := ObjectProperty.homMk e
  have ht' : (supportedPush f hX hf hZ).map e' ≫ (supportedInclusion h).map
      (X := (supportedPush f hX hf hT').obj K)
        (Y := (supportedPush f hX hf hT').obj ⟨D.obj, D.property.1, hD⟩)
          (ObjectProperty.homMk t) = u' :=
    ObjectProperty.hom_ext _ ht
  refine ⟨e₀.inv ≫ q.map e' ≫ w, ?_⟩
  have hn := i.hom.naturality e'
  dsimp only [Functor.comp_map] at hn
  rw [Functor.map_comp, Functor.map_comp, hw, reassoc_of% hn, reassoc_of% ht']
  simp only [u', Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact (congrArg (u ≫ ·) (i.hom_inv_id_app D)).trans (Category.comp_id u)

/-- **Lemma 4.12** (`lem:cross`), (5): in the situation of (1), let `Z` be a closed subset of `|X|`
that contains `T'`, and suppose that `Φ^{T'}_f` is fully faithful.  Let `A` and `D` be bounded
coherent complexes on `Y` supported over `Z`, one of them supported over `T'`.  Then `Φ^Z_f` is
bijective on the morphisms from `A` to `D`.

Source statement: "Suppose that $\Phi^{Z \cap T}_f$ is fully faithful. Let
$B, D \in D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$ be such that $B$ or $D$ is supported in
$|f|^{-1}(Z \cap T)$. Then the map
$\operatorname{Hom}_{\mathcal{Q}_Z}(B, D) \to \operatorname{Hom}_{D(X)}(\mathbf{R}f_\ast B,
\mathbf{R}f_\ast D)$ induced by $\Phi^Z_f$ is bijective."  Only the fullness of `Φ^{T'}_f` is
used. -/
@[paper Lan26m "lem:cross-bij"]
theorem bijective_quotientPush_map (hZ : IsClosed Z) (h : T' ⊆ Z)
    [(quotientPush f hX hf hT').Full]
    (A D : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory)
    (hAD : supp Y A.obj ⊆ ptsMap f ⁻¹' T' ∨ supp Y D.obj ⊆ ptsMap f ⁻¹' T') :
    Function.Bijective ((quotientPush f hX hf hZ).map :
      ((toSupportedQuotient f Z).obj A ⟶ (toSupportedQuotient f Z).obj D) → _) :=
  hAD.elim
    (fun hA ↦ Functor.map_bijective_of_fullFrom
      (fullFrom_quotientPush hsq hX hf hT' hT'U hZ h A hA) _)
    fun hD ↦ Functor.map_bijective_of_fullTo
      (fullTo_quotientPush hsq hX hf hT' hT'U hZ h D hD) _

end DCAG.DirectImageLocalization
