/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.AdicRestrictScalars
import FourierMukai.ForStacks.CategoryTheory.Triangulated.KernelEnvelope
import FourierMukai.ForStacks.CategoryTheory.Triangulated.ThickTensor
import FourierMukai.Mates.Dualizable
import FourierMukai.Openness.IsoTransport
import FourierMukai.Perfectness.AffineSupport
import FourierMukai.Perfectness.PushforwardVanishing
import FourierMukai.Perfectness.ResidueFieldVanishing
import FourierMukai.Tags.Attribute

/-!
# Thick subcategories of perfect objects on an affine Noetherian space

Let `X` be an affine Noetherian algebraic space and let `P` be perfect.  A perfect object whose
support lies in that of `P` is finitely built from `P`, so the objects finitely built from `P` are
the perfect objects supported on `Supp(P)`.

## Main results

* `FourierMukai.Perfectness.triangEnvelope_of_supp_subset`: the statement for the space
  represented by an affine object of the site.
* `FourierMukai.Perfectness.triangEnvelope_singleton_eq_perf_inf_dbCohSupported`: the equality
  of the two subcategories.

## References

* [GL26] F. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Example 2.1.
* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Lemma 1.2.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.Pretriangulated AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

open FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] Mates.monoidalD

section General

variable {X : AlgebraicSpaces B S hS}

/-- The fibre of the coevaluation of a perfect object is perfect. -/
theorem perf_of_distinguished_coevaluation {P M : D B S hS X} (hP : Perf X P)
    {h : M ⟶ 𝟙_ (D B S hS X)} {δ}
    (hT : Triangle.mk h (Mates.exactPairingD P hP).coevaluation' δ ∈ distTriang (D B S hS X)) :
    Perf X M := by
  have : (Perf X).IsClosedUnderIsomorphisms := perfectProperty_isClosedUnderIsomorphisms X
  have : (Perf X).IsTriangulated := perfectProperty_isTriangulated X
  exact (Perf X).ext_of_isTriangulatedClosed₁ _ hT (RelativelyQuasiPerfect.perf_structureObj X)
    (RelativelyQuasiPerfect.perf_tensorObj hP (perf_dual hP))

/-- **Objects killed by a tensor power** ([Nee92], the proof of Lemma 1.2): let `X` be affine, let
`P` and `K` be perfect, and let `h : M ⟶ 𝒪_X` be the fibre of the coevaluation
`𝒪_X ⟶ P ⊗^L P^∨`.  If `K ⊗^L h^{⊗ n} = 0`, then `K` is finitely built from `P`. -/
theorem triangEnvelope_of_whiskerLeft_unitPowMap_coevaluation_eq_zero
    (hX : IsAffineSpace B S hS X.1) {P K M : D B S hS X} (hP : Perf X P) (hK : Perf X K)
    {h : M ⟶ 𝟙_ (D B S hS X)} {δ}
    (hT : Triangle.mk h (Mates.exactPairingD P hP).coevaluation' δ ∈ distTriang (D B S hS X))
    (n : ℕ) (h0 : K ◁ unitPowMap h n = 0) :
    (ObjectProperty.singleton P).triangEnvelope K := by
  let _ := (Mates.symmetricD X).toBraidedCategory
  have he : (ObjectProperty.singleton (𝟙_ (D B S hS X))).triangEnvelope = Perf X :=
    triangEnvelope_structureObj_eq_perf hX
  exact ObjectProperty.triangEnvelope_of_whiskerLeft_unitPowMap_eq_zero hT
    (by rw [he]; exact perf_dual hP) (by rw [he]; exact perf_of_distinguished_coevaluation hP hT)
    (by rw [he]; exact hK) n h0

/-- If `K' ⊗ h = 0` and `K' ≅ K`, then `K ⊗ h = 0`. -/
theorem whiskerLeft_eq_zero_of_iso {K K' M N : D B S hS X} (e : K' ≅ K) {h : M ⟶ N}
    (h0 : ((AlgebraicSpace.tensor X).obj K').map h = 0) : K ◁ h = 0 := by
  have h1 : K' ◁ h = 0 := h0
  have h2 : K ◁ h = e.inv ▷ M ≫ K' ◁ h ≫ e.hom ▷ N := by
    rw [whisker_exchange, ← comp_whiskerRight_assoc, e.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  rw [h2, h1, zero_comp, comp_zero]

end General

/-- A morphism that vanishes in `Q(R ⧸ I)` vanishes in every object isomorphic to `Q(N)`, for a
module `N` killed by `I`. -/
private theorem comp_eq_zero_of_comp_map_mkQ_eq_zero {R : Type u} [CommRing R] {C : Type*}
    [Category* C] [Preadditive C] (Q : ModuleCat.{u} R ⥤ C) [Q.Full] {A Z : C}
    (e : Q.obj (ModuleCat.of R R) ≅ A) (I : Ideal R) {N : ModuleCat.{u} R}
    (hN : ∀ r ∈ I, ∀ x : N, r • x = 0) (e' : Q.obj N ≅ Z) {M : C} (h : M ⟶ A)
    (h0 : h ≫ e.inv ≫ Q.map (ModuleCat.ofHom I.mkQ) = 0) (v : A ⟶ Z) : h ≫ v = 0 := by
  obtain ⟨f, hf⟩ := Q.map_surjective (e.hom ≫ v ≫ e'.inv)
  have hI : I ≤ LinearMap.ker f.hom := fun r hr ↦ by
    have : f.hom (r • (1 : R)) = r • f.hom (1 : R) := f.hom.map_smul r 1
    rw [LinearMap.mem_ker, ← hN r hr (f.hom (1 : R)), ← this, smul_eq_mul, mul_one]
  have hf' : f = ModuleCat.ofHom I.mkQ ≫ ModuleCat.ofHom (I.liftQ f.hom hI) :=
    ModuleCat.hom_ext (Submodule.liftQ_mkQ _ _ _).symm
  have hv : v = (e.inv ≫ Q.map (ModuleCat.ofHom I.mkQ)) ≫
      Q.map (ModuleCat.ofHom (I.liftQ f.hom hI)) ≫ e'.hom := by
    rw [Category.assoc, ← Q.map_comp_assoc, ← hf', hf]
    simp
  rw [hv, ← Category.assoc, h0, zero_comp]

section Affine

variable (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]

attribute [local instance] monoidalDYonedaSpace monoidalPreadditiveDYonedaSpace

/-- The spectrum of a quotient of the ring of `T` lies in the site. -/
theorem contains_spec_quotient (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    B.Contains (Spec (.of (_ ⧸ I))) :=
  BigFppfSite.contains_spec_of_mk_lt_cutoff B
    ((Cardinal.mk_le_of_surjective (Ideal.Quotient.mk_surjective (I := I))).trans_lt
      (BigFppfSite.mk_lt_cutoff_of_contains_spec B (contains_spec_top T)))

/-- The closed immersion `Spec (R ⧸ I) ⟶ T` of an ideal `I` of `R`, for `T = Spec R` affine. -/
abbrev quotientHom (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    specOver T (contains_spec_quotient T I) (Ideal.Quotient.mk I) ⟶ T :=
  specOverHom T (contains_spec_quotient T I) (Ideal.Quotient.mk I)

/-- The ring map of `Spec (R ⧸ I) ⟶ T` is surjective. -/
theorem surjective_quotientHom (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    Function.Surjective (representedAffineCommRingCatHom B S hS (quotientHom T I)).hom := by
  have h := representedAffineCommRingCatHom_specOverHom T (contains_spec_quotient T I)
    (Ideal.Quotient.mk I)
  exact h ▸ (specOverRingEquiv T _ _).surjective.comp Ideal.Quotient.mk_surjective

private theorem ker_comp_mk {R V : Type u} [CommRing R] [CommRing V] (I : Ideal R)
    (e : (R ⧸ I) ≃+* V) {φ : R →+* V} (hφ : φ = e.toRingHom.comp (Ideal.Quotient.mk I)) :
    RingHom.ker φ = I := by
  subst hφ
  ext r
  rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff e e.injective

/-- The kernel of the ring map of `Spec (R ⧸ I) ⟶ T` is `I`. -/
theorem ker_quotientHom (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    RingHom.ker (representedAffineCommRingCatHom B S hS (quotientHom T I)).hom = I :=
  ker_comp_mk I _ (representedAffineCommRingCatHom_specOverHom T (contains_spec_quotient T I)
    (Ideal.Quotient.mk I))

/-- **Vanishing over a closed subscheme**: let `i : Spec (R ⧸ I) ⟶ T`.  A morphism to `𝒪_T` that
vanishes in `R ⧸ I` vanishes in `Ri_* Li^* 𝒪_T`. -/
theorem comp_unit_app_eq_zero_of_comp_moduleObj_mkQ
    (I : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))
    {M : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)} (h : M ⟶ 𝟙_ _)
    (h0 : h ≫ (moduleObjUnitIso T).inv ≫ (moduleObj T).map (ModuleCat.ofHom I.mkQ) = 0) :
    h ≫ (pullPushAdj (representedSpaceMap B S hS (quotientHom T I))).unit.app (𝟙_ _) = 0 := by
  let i := representedSpaceMap B S hS (quotientHom T I)
  let V := specOver T (contains_spec_quotient T I) (Ideal.Quotient.mk I)
  let N₀ := ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)
  let _ := Mates.pullMonoidal i
  obtain ⟨e⟩ := nonempty_push_moduleObj_iso (quotientHom T I) N₀
  let e' := e.symm ≪≫ (push i).mapIso (moduleObjUnitIso V ≪≫ Functor.Monoidal.εIso (pull i))
  refine comp_eq_zero_of_comp_map_mkQ_eq_zero (moduleObj T) (moduleObjUnitIso T) I ?_ e' h h0 _
  intro r hr x
  have hr' : (representedAffineCommRingCatHom B S hS (quotientHom T I)).hom r = 0 := by
    rw [← RingHom.mem_ker, ker_quotientHom]
    exact hr
  exact (congrArg (· • (show N₀ from x)) hr').trans (zero_smul _ _)

variable [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]

omit [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] in
/-- If the derived sections of `K ∈ D_qc(T)` are the restriction of scalars of a complex `L` along
`g : V ⟶ T`, then `K` is the direct image of the object given by `L`. -/
theorem nonempty_push_iso_of_restrictScalars_iso {V : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] (g : V ⟶ T)
    {K : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)} (hK : Dqc _ K)
    (L : DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)))
    (e : ((ModuleCat.restrictScalars
      (representedAffineCommRingCatHom B S hS g).hom).mapDerivedCategory).obj L ≅
        (representedAffineDerivedSections B S hS T).obj K) :
    Nonempty ((push (representedSpaceMap B S hS g)).obj
      ((representedAffineDerivedAssociated B S hS V).obj L) ≅ K) := by
  obtain ⟨e'⟩ := nonempty_push_representedAffineDerivedAssociated_iso g
    (isAffineHom_representedSpaceMap g) L
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS T K hK
  let c := asIso ((representedAffineDerivedAdjunction B S hS T).counit.app K)
  exact ⟨e' ≪≫ (representedAffineDerivedAssociated B S hS T).mapIso e ≪≫ c⟩

/-- **Objects supported on `V(J)` come from a closed subscheme**: let `K ∈ D^b_coh(T)` and let `J`
be an ideal that kills the cohomology of `RΓ(T, K)`.  Then `K ≅ Ri_* K'` for the closed immersion
`i : Spec (R ⧸ J ^ n) ⟶ T`, for some `n` and some `K' ∈ D_qc`. -/
theorem exists_iso_push_quotientHom {K : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)}
    (hK : DbCoh _ K) (J : Ideal Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))
    (hJ : J ≤ ((representedAffineDerivedSections B S hS T).obj K).homologyAnnihilator) :
    ∃ n : ℕ, ∀ I, I = J ^ n → ∃ K' : D B S hS (AlgebraicGeometry.yonedaSpace B S hS
      (specOver T (contains_spec_quotient T I) (Ideal.Quotient.mk I))), Dqc _ K' ∧
        Nonempty ((push (representedSpaceMap B S hS (quotientHom T I))).obj K' ≅ K) := by
  obtain ⟨a, b, _, _⟩ := exists_isGE_isLE_sections T hK
  let N := (representedAffineDerivedSections B S hS T).obj K
  obtain ⟨n, hn⟩ := DerivedCategory.exists_iso_restrictScalars_of_pow N a b
    (fgHomology_sections T hK) J
    fun i r hr y ↦ DerivedCategory.mem_homologyAnnihilator_iff.1 (hJ hr) i y
  refine ⟨n, fun I hI ↦ ?_⟩
  obtain ⟨L, ⟨e⟩⟩ := hn _ (representedAffineCommRingCatHom B S hS (quotientHom T I)).hom
    (surjective_quotientHom T I) ((ker_quotientHom T I).trans hI)
  exact ⟨_, qcohDerived_representedAffineDerivedAssociated_obj B S hS _ L,
    nonempty_push_iso_of_restrictScalars_iso T (quotientHom T I) hK.1.2 L e⟩

/-- **[Nee92, Lemma 1.2]**: let `T` be the spectrum of a Noetherian ring and let `P` and `K` be
perfect with `Supp(K) ⊆ Supp(P)`.  Then `K` is finitely built from `P`. -/
theorem triangEnvelope_of_supp_subset
    {P K : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)} (hP : Perf _ P) (hK : Perf _ K)
    (hKP : supp _ K ⊆ supp _ P) : (ObjectProperty.singleton P).triangEnvelope K := by
  have hX : IsAffineSpace B S hS (AlgebraicGeometry.yonedaSpace B S hS T).1 :=
    isAffineSpace_yoneda B S hS T inferInstance
  have hXqc := (isNoetherianSpace_yonedaSpace (hS := hS) T).1
  obtain ⟨M, h, δ, hT⟩ :=
    distinguished_cocone_triangle₁ (Mates.exactPairingD P hP).coevaluation'
  have hM := perf_of_distinguished_coevaluation hP hT
  let J := ((representedAffineDerivedSections B S hS T).obj K).homologyAnnihilator
  obtain ⟨n, hn⟩ := exists_iso_push_quotientHom T (perf_le_dbCoh hXqc K hK) J le_rfl
  obtain ⟨I, hI⟩ : ∃ I, I = J ^ n := ⟨_, rfl⟩
  obtain ⟨K', hK', ⟨e⟩⟩ := hn I hI
  obtain ⟨m, hm⟩ := exists_unitPowMap_comp_moduleObj_eq_zero T h I fun p hp hJp ↦
    exists_comp_moduleObj_smul_mkQ_eq_zero T hM h p
      (pull_map_eq_zero_of_comp_coevaluation_eq_zero (isField_residueHom T p) _ hP
        (not_isZero_pull_residueHom_of_supp_subset T (perf_le_dbCoh hXqc K hK)
          (perf_le_dbCoh hXqc P hP) hKP p (hp.le_of_pow_le (hI ▸ hJp))) h
        (comp_distTriang_mor_zero₁₂ _ hT))
  have hi := isAffineHom_representedSpaceMap (quotientHom T I)
  have h₁ := tensor_push_map_eq_zero _ (isQuasiCompact_of_isAffineHom _ hi)
    (isQuasiSeparated_of_isAffineHom _ hi) (Dqc_structureObj _) _
    (comp_unit_app_eq_zero_of_comp_moduleObj_mkQ T I (unitPowMap h m) hm) hK'
  exact triangEnvelope_of_whiskerLeft_unitPowMap_coevaluation_eq_zero hX hP hK hT m
    (whiskerLeft_eq_zero_of_iso e h₁)

end Affine

/-! ### The statement on an affine space -/

section Space

variable {X : AlgebraicSpaces B S hS}

/-- On a Noetherian space the support of an object of `D^b_coh` is the set of the points at which
its derived fibre does not vanish (Lemma 2.9 of [GL26]). -/
theorem supp_eq_derivedFibreSupport_of_dbCoh {hZ : B.Contains (⊤_ Scheme.{u})}
    (hX : IsNoetherianSpace hZ X) {E : D B S hS X} (hE : DbCoh X E) :
    supp X E = AlgebraicSpace.derivedFibreSupport X E :=
  FourierMukai.AlgebraicSpace.supp_eq_derivedFibreSupport hZ X hX E hE.1.2 fun j ↦
    ⟨hE.1.2 j, ((isPseudoCoherent_iff_of_isNoetherian B S hS _ _ hZ hX E hE.1.2).1 hE.2).2 j⟩

/-- **Supports of objects finitely built from `P`**: on a Noetherian space the support of a perfect
object that is finitely built from the perfect object `P` lies in the support of `P`. -/
theorem supp_subset_of_triangEnvelope {hZ : B.Contains (⊤_ Scheme.{u})}
    (hX : IsNoetherianSpace hZ X) {P E : D B S hS X} (hP : Perf X P) (hE : Perf X E)
    (hPE : (ObjectProperty.singleton P).triangEnvelope E) : supp X E ⊆ supp X P := by
  have hP' := perf_le_dbCoh hX.1 P hP
  rw [supp_eq_derivedFibreSupport_of_dbCoh hX (perf_le_dbCoh hX.1 E hE),
    supp_eq_derivedFibreSupport_of_dbCoh hX hP']
  rintro p ⟨x, hx, hxE⟩
  let _ : (pull x.hom).CommShift ℤ := commShift_smallEtaleDerivedModulePullback B S hS x.hom
  have : (pull x.hom).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS x.hom
  exact ⟨x, hx, fun h ↦ hxE ((pull x.hom).isZero_obj_of_triangEnvelope_singleton h hPE)⟩

/-- The maps on points of an isomorphism and of its inverse are inverse to each other. -/
theorem pointsMap_hom_pointsMap_inv {Y : AlgebraicSpaces B S hS} (e : X ≅ Y)
    (q : points B S hS Y.1) :
    pointsMap B S hS X.1 e.hom.hom (pointsMap B S hS Y.1 e.inv.hom q) = q := by
  have h := congrArg (fun m : Y.1 ⟶ Y.1 ↦ pointsMap B S hS Y.1 m q)
    (congrArg (fun m : Y ⟶ Y ↦ m.hom) e.inv_hom_id)
  simpa only [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp, Function.comp_apply,
    ObjectProperty.FullSubcategory.id_hom, pointsMap_id, id] using h

/-- The support of an inverse image lies in the inverse image of the support. -/
theorem supp_pull_subset {Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS X) :
    supp Y ((pull f).obj E) ⊆ pointsMap B S hS Y.1 f.hom ⁻¹' supp X E :=
  (AlgebraicSpace.cohomologySupportedOn_iff_supp_subset _ _ _).1
    (cohomologySupportedOn_smallEtaleDerivedModulePullback f E
      ((AlgebraicSpace.cohomologySupportedOn_iff_supp_subset _ _ _).2 subset_rfl))

/-- **[Nee92, Lemma 1.2]**: let `X` be an affine Noetherian space and let `P` and `K` be perfect
with `Supp(K) ⊆ Supp(P)`.  Then `K` is finitely built from `P`. -/
theorem triangEnvelope_of_supp_subset_of_isAffineSpace {hZ : B.Contains (⊤_ Scheme.{u})}
    (hX : IsAffineSpace B S hS X.1) (hXN : IsNoetherianSpace hZ X) {P K : D B S hS X}
    (hP : Perf X P) (hK : Perf X K) (hKP : supp X K ⊆ supp X P) :
    (ObjectProperty.singleton P).triangEnvelope K := by
  obtain ⟨T, hT, ⟨e₀⟩⟩ := hX
  let e : X ≅ AlgebraicGeometry.yonedaSpace B S hS T := (ObjectProperty.isoMk _ e₀)
  have hTN : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun Y : Scheme.{u} ↦ IsLocallyNoetherian Y)
      X.2).1 hXN.2.2 T e₀.inv ((isEtale_iff_presheaf_of_yoneda B S hS e₀.inv).1
        (isEtale_of_isIso B S hS e₀.inv))
  have : IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  have hsub : supp _ ((pull e.inv).obj K) ⊆ supp _ ((pull e.inv).obj P) := by
    intro q hq
    have h₁ := supp_pull_subset e.hom ((pull e.inv).obj P)
    rw [AlgebraicSpace.supp_eq_of_iso (Openness.pullPullInvIso e P)] at h₁
    have h₂ : pointsMap B S hS X.1 e.hom.hom (pointsMap B S hS _ e.inv.hom q) = q :=
      pointsMap_hom_pointsMap_inv e q
    exact h₂ ▸ h₁ (hKP (supp_pull_subset e.inv K hq))
  have h := triangEnvelope_of_supp_subset T
    (isPerfect_smallEtaleDerivedModulePullback e.inv P hP)
    (isPerfect_smallEtaleDerivedModulePullback e.inv K hK) hsub
  have : (ObjectProperty.singleton ((pull e.inv).obj P)).Nonempty :=
    ObjectProperty.nonempty_of_prop ((ObjectProperty.singleton_iff _ _).2 rfl)
  let _ : (pull e.hom).CommShift ℤ := commShift_smallEtaleDerivedModulePullback B S hS e.hom
  have : (pull e.hom).IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS e.hom
  have h' := ObjectProperty.triangEnvelope_le_inverseImage_triangEnvelope_map _ (pull e.hom) _ h
  have : (ObjectProperty.singleton P).Nonempty :=
    ObjectProperty.nonempty_of_prop ((ObjectProperty.singleton_iff _ _).2 rfl)
  refine ObjectProperty.prop_of_iso _ (Openness.pullPullInvIso e K)
    ((ObjectProperty.triangEnvelope_le_iff _).2 ?_ _ h')
  rintro E ⟨_, ⟨⟩, ⟨i⟩⟩
  exact ObjectProperty.prop_of_iso _ ((Openness.pullPullInvIso e P).symm ≪≫ i)
    (ObjectProperty.le_triangEnvelope _ _ ((ObjectProperty.singleton_iff _ _).2 rfl))

/-- **Example 2.1** (`ex:regular_ring`), second claim: let `X` be an affine Noetherian algebraic
space and let `P` be perfect.  The objects finitely built from `P` are the perfect objects whose
support lies in that of `P` ([Nee92, Lemma 1.2]).

Source statement: More generally, let $X$ be an affine Noetherian scheme and $Z\subseteq X$ be
closed.  If $P\in \operatorname{Perf}(X)$ satisfies $\operatorname{Supp}(P)=Z$, then
$\langle P \rangle = \operatorname{Perf}(X)\cap D^b_{\operatorname{coh},Z}(X)$.  See
[Nee92, Lemma 1.2].

The statement is for any affine Noetherian algebraic space, with `Supp(P)` for `Z`; the printed form
is `triangEnvelope_singleton_eq_perf_inf_dbCohSupported_yonedaSpace`. -/
@[paper GL26 "ex:regular_ring" "(second claim)"]
theorem triangEnvelope_singleton_eq_perf_inf_dbCohSupported {hZ : B.Contains (⊤_ Scheme.{u})}
    (hX : IsAffineSpace B S hS X.1) (hXN : IsNoetherianSpace hZ X) {P : D B S hS X}
    (hP : Perf X P) :
    (ObjectProperty.singleton P).triangEnvelope =
      Perf X ⊓ AlgebraicSpace.DbCohSupported X (supp X P) := by
  refine le_antisymm (fun K hK ↦ ?_) fun K hK ↦
    triangEnvelope_of_supp_subset_of_isAffineSpace hX hXN hP hK.1 hK.2.2
  have : (Perf X).IsStableUnderRetracts := perfectProperty_isStableUnderRetracts X
  have : (Perf X).IsTriangulated := perfectProperty_isTriangulated X
  have hK' : Perf X K := (ObjectProperty.triangEnvelope_le_iff _).2 (by
    rintro _ ⟨⟩
    exact hP) K hK
  exact ⟨hK', perf_le_dbCoh hXN.1 K hK', supp_subset_of_triangEnvelope hXN hP hK' hK⟩

/-- **Example 2.1** (`ex:regular_ring`), second claim, as printed: let `T` be an object of the site
with $T = \operatorname{Spec}(R)$ affine and $R$ Noetherian, and let `X` be the represented space.
If `P` is perfect with $\operatorname{Supp}(P) = Z$, which is then closed, then
$\langle P \rangle = \operatorname{Perf}(X)\cap D^b_{\operatorname{coh},Z}(X)$. -/
theorem triangEnvelope_singleton_eq_perf_inf_dbCohSupported_yonedaSpace (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]
    {Z : Set (Pts (AlgebraicGeometry.yonedaSpace B S hS T))}
    {P : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)} (hP : Perf _ P) (hPZ : supp _ P = Z) :
    (ObjectProperty.singleton P).triangEnvelope = Perf _ ⊓ AlgebraicSpace.DbCohSupported _ Z := by
  rw [← hPZ]
  exact triangEnvelope_singleton_eq_perf_inf_dbCohSupported
    (isAffineSpace_yoneda B S hS T inferInstance) (isNoetherianSpace_yonedaSpace T) hP

end Space

end FourierMukai.Perfectness
