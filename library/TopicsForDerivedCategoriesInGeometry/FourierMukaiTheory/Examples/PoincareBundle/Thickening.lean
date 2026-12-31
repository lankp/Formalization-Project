/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImage
public import SchemeTheory.CohomologyOfSchemes.ProjectiveBundle.TrivialNearFibre
public import SchemeTheory.Divisors.ZeroSchemeFactorization
public import SchemeTheory.Divisors.ZeroSchemeProperties
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.GlobalSections
public import SchemeTheory.PropertiesOfSchemes.SpecFieldModules
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection

/-!
# Base change to a point, and sections over a first order thickening

Auxiliary results for the direct image of the Poincaré sheaf: base change squares of the
projections of a product, global sections of an invertible module over a thickening whose
restriction to the closed fibre is trivial, and the second infinitesimal neighbourhood of the
point of a discrete valuation ring as the spectrum of the dual numbers.

## Main results

* `AlgebraicGeometry.smul_eq_zero_of_not_trivial`
* `AlgebraicGeometry.exists_dualNumber_ringEquiv`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry
open scoped TensorProduct MonObj DualNumber
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)

universe u

namespace AlgebraicGeometry

/-- Base change of the first projection along `t : T ⟶ S` is the first projection of `T ⊗ A`. -/
theorem _root_.CategoryTheory.Over.isPullback_lift_prod
    {k : Type u} [Field k] {T S : Over (Spec (.of k))} (t : T ⟶ S)
    (A : Over (Spec (.of k))) :
    IsPullback (lift (fst T A ≫ t) (snd T A)).left (fst T A).left (fst S A).left t.left := by
  refine IsPullback.of_right (h₁₂ := (snd S A).left) (v₁₃ := A.hom) (h₂₂ := S.hom) ?_ ?_
    (IsPullback.of_hasPullback S.hom A.hom).flip
  · rw [← Over.comp_left, lift_snd, Over.w t]
    exact (IsPullback.of_hasPullback T.hom A.hom).flip
  · rw [← Over.comp_left, lift_fst, Over.comp_left]

/-- The fibre of the first projection of `T ⊗ A` over a rational point of `T` is `A`. -/
theorem _root_.CategoryTheory.Over.isPullback_lift_point
    {k : Type u} [Field k] {T : Over (Spec (.of k))}
    (b : 𝟙_ (Over (Spec (.of k))) ⟶ T) (A : Over (Spec (.of k))) :
    IsPullback (lift (toUnit A ≫ b) (𝟙 A)).left A.hom (fst T A).left b.left := by
  refine IsPullback.of_right (h₁₂ := (snd T A).left) (v₁₃ := A.hom) (h₂₂ := T.hom) ?_ ?_
    (IsPullback.of_hasPullback T.hom A.hom).flip
  · rw [← Over.comp_left, lift_snd, Over.w b]
    change IsPullback (𝟙 A.left) A.hom A.hom (𝟙 (Spec (.of k)))
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · rw [← Over.comp_left, lift_fst, Over.comp_left, Over.toUnit_left]

/-- A sheaf of modules on the spectrum of a field without global sections is zero. -/
theorem isZero_of_isZero_sections_specField {R : CommRingCat.{u}} (hR : IsField R)
    (M : (Spec R).Modules) (h : IsZero (moduleSpecΓFunctor.obj M)) : IsZero M :=
  ((tilde.functor R).map_isZero h).of_iso ((SpecField.modulesEquiv hR).counitIso.app M).symm

section Thickening

/-- In a pushout of rings along a surjection `q`, an element of the base killed by `q` whose
product with the kernel of `q` vanishes annihilates the kernel of the pushed-out map. -/
theorem _root_.CommRingCat.mul_eq_zero_of_isPushout_of_surjective
    {R S R' P : CommRingCat.{u}} {p : R ⟶ S}
    {q : R ⟶ R'} {i : S ⟶ P} {j : R' ⟶ P} (H : IsPushout p q i j) (hq : Function.Surjective q)
    {a : R} (ha : ∀ z : R, q z = 0 → a * z = 0) {s : S} (hs : i s = 0) : p a * s = 0 := by
  let J : Ideal S := Ideal.map p.hom (RingHom.ker q.hom)
  have hker : RingHom.ker q.hom ≤ RingHom.ker ((Ideal.Quotient.mk J).comp p.hom) := fun z hz => by
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ hz
  let d : R' ⟶ CommRingCat.of (S ⧸ J) :=
    CommRingCat.ofHom (RingHom.liftOfSurjective q.hom hq ⟨_, hker⟩)
  have hd : p ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) = q ≫ d :=
    CommRingCat.hom_ext (RingHom.liftOfRightInverse_comp q.hom _
      (Function.rightInverse_surjInv hq) ⟨_, hker⟩).symm
  have hsJ : s ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h : i ≫ H.desc (CommRingCat.ofHom (Ideal.Quotient.mk J)) d hd =
        CommRingCat.ofHom (Ideal.Quotient.mk J) := H.inl_desc _ d hd
    change (CommRingCat.ofHom (Ideal.Quotient.mk J)) s = 0
    rw [← h, CommRingCat.comp_apply, hs, map_zero]
  refine Submodule.span_induction (p := fun y _ => p a * y = 0) ?_ (mul_zero _)
    (fun x y _ _ hx hy => by rw [mul_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [smul_eq_mul, mul_left_comm, hx, mul_zero]) hsJ
  rintro _ ⟨z, hz, rfl⟩
  exact (map_mul p.hom a z).symm.trans ((congrArg p.hom (ha z hz)).trans (map_zero _))

/-- Let `i : X₀ ⟶ X` be surjective with `Γ(X₀, 𝒪)` a field, and `M` a nontrivial invertible
module on `X` whose restriction to `X₀` is trivial. Every global section of `M` restricts to zero
on `X₀`. -/
theorem pullbackGlobalSections_eq_zero_of_not_trivial {X X₀ : Scheme.{u}} (i : X₀ ⟶ X)
    [Surjective i] (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (e : (Scheme.Modules.pullback i).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (hfield : IsField Γ(X₀, ⊤))
    (hM : ¬ DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatSheaf.2 M) (s : Γ(M, ⊤)) :
    pullbackGlobalSections i M s = 0 := by
  by_contra hs
  refine hM (isTrivial_of_nonvanishingLocus_eq_univ M _
    ((nonvanishingLocus_sectionsOfTop_eq M s).trans ?_))
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨y, rfl⟩ := i.surjective x
  have h := DCAG.ProjectiveBundle.mem_nonvanishingLocus_of_iso_unit _ e hfield _ hs y
  rw [← DCAG.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections] at h
  exact h

/-- In the situation of `pullbackGlobalSections_eq_zero_of_not_trivial`, a function `a` killing
on affine opens the functions which vanish on `X₀` annihilates every global section of `M`. -/
theorem smul_eq_zero_of_not_trivial {X X₀ : Scheme.{u}} (i : X₀ ⟶ X)
    [Surjective i] [QuasiCompact i] (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    (e : (Scheme.Modules.pullback i).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (hfield : IsField Γ(X₀, ⊤))
    (hM : ¬ DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatSheaf.2 M) (a : Γ(X, ⊤))
    (ha : ∀ (U : X.affineOpens) (f : Γ(X, U.1)), (i.app U.1) f = 0 →
      X.presheaf.map (homOfLE le_top).op a * f = 0) (s : Γ(M, ⊤)) : a • s = 0 := by
  have : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M :=
    ‹DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M›
  have h0 := pullbackGlobalSections_eq_zero_of_not_trivial i M e hfield hM s
  have hZ : zeroScheme X M s ≤ i.ker :=
    (factorsThrough_ideal_iff_ideal_le_ker _ i).1
      ((pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X M s i).1 h0)
  have : ∀ x : X, ∃ (V : X.affineOpens), x ∈ V.1 ∧
      Nonempty (Γ(M, V.1) ≃ₗ[Γ(X, V.1)] Γ(X, V.1)) := fun x => by
    obtain ⟨U, hU⟩ := DCAG.Divisors.exists_affineOpens_mem x
    obtain ⟨g, hg, -, he⟩ := exists_basicOpen_linearEquiv M U x hU
    exact ⟨X.affineBasicOpen g, hg, he⟩
  choose V hxV eV using this
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, M.isSheaf⟩ (fun x => (V x).1) ⊤
    (fun _ => homOfLE le_top)
    (fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxV x⟩) _ _ fun x => ?_
  obtain ⟨t⟩ := eV x
  have ht : t (M.presheaf.map (homOfLE le_top).op s) ∈ i.ker.ideal (V x) := by
    refine hZ (V x) ?_
    rw [zeroScheme_ideal_of_trivialization X M s (V x) t _ rfl]
    exact Ideal.mem_span_singleton_self _
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at ht
  change M.presheaf.map (homOfLE le_top).op (a • s) = M.presheaf.map (homOfLE le_top).op 0
  rw [Scheme.Modules.map_smul, map_zero]
  apply t.injective
  rw [map_smul, map_zero, smul_eq_mul]
  exact ha (V x) _ ht

end Thickening

section HomologyZero

attribute [local instance] HasDerivedCategory.standard

/-- `H⁰(Rg_*M) = g_*M`, on global sections over an affine base. -/
theorem nonempty_sections_homology_zero_iso {X : Scheme.{u}} {R : CommRingCat.{u}}
    (g : X ⟶ Spec R) (M : X.Modules) :
    Nonempty (moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor (Spec R).Modules 0).obj
        ((derivedPushforward g.toLRSHom.toShHom).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj M))) ≅
      moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward g).obj M)) := by
  obtain ⟨e⟩ :=
    DCAG.AlgebraicGeometry.ProperSupportCoherent.nonempty_homology_derivedPushforward_single_zero
      g M 0
  exact ⟨moduleSpecΓFunctor.mapIso
    (e ≪≫ DCAG.RightDerivedPlus.rightDerivedPlusZeroObjIso (Scheme.Modules.pushforward g) M)⟩

end HomologyZero

/-- The scalars of the global sections of a direct image to an affine scheme. -/
theorem smul_sections_pushforward {X : Scheme.{u}} {R : CommRingCat.{u}} (g : X ⟶ Spec R)
    (M : X.Modules) (r : R) (x : moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward g).obj M)) :
    r • x = (show moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward g).obj M) from
      (g.appTop ((Scheme.ΓSpecIso R).inv r) • (show Γ(M, ⊤) from x) : Γ(M, ⊤))) :=
  rfl

/-- A vector space which is semilinearly a field, along an isomorphism of the scalars, is
simple. -/
theorem _root_.IsSimpleModule.of_addEquiv_of_ringEquiv {R F N : Type*} [CommRing R] [CommRing F]
    [AddCommGroup N] [Module R N] (hF : IsField F) (β : R ≃+* F) (φ : N ≃+ F)
    (h : ∀ (r : R) (x : N), φ (r • x) = β r * φ x) : IsSimpleModule R N := by
  have : Nontrivial F := ⟨hF.exists_pair_ne⟩
  have : Nontrivial N := φ.toEquiv.nontrivial
  refine isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun x hx y => ?_⟩
  obtain ⟨c, hc⟩ := hF.mul_inv_cancel (fun h0 : φ x = 0 => hx (φ.injective (by simp [h0])))
  refine ⟨β.symm (φ y * c), φ.injective ?_⟩
  rw [LinearMap.toSpanSingleton_apply, h, β.apply_symm_apply, mul_assoc, mul_comm c, hc, mul_one]

section DualNumberNeighbourhood

variable {k R : Type*} [Field k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra k R]
  (h : Function.Bijective (fun c : k => IsLocalRing.residue R (algebraMap k R c)))
  {ϖ : R} (hϖ : Irreducible ϖ)

include h in
/-- A constant in the maximal ideal is zero, if the constants map onto the residue field
bijectively. -/
theorem _root_.IsDiscreteValuationRing.eq_zero_of_algebraMap_mem_maximalIdeal (a : k)
    (ha : algebraMap k R a ∈ IsLocalRing.maximalIdeal R) : a = 0 :=
  h.1 (by simpa using (IsLocalRing.residue_eq_zero_iff _).2 ha)

include h hϖ in
/-- The expansion `a + bϖ` of an element of a discrete valuation ring is unique modulo
`ϖ²`. -/
theorem _root_.IsDiscreteValuationRing.eq_zero_of_expansion_mem_span_sq (a b : k)
    (hx : algebraMap k R a + algebraMap k R b * ϖ ∈ Ideal.span {ϖ ^ 2}) : a = 0 ∧ b = 0 := by
  have hm := hϖ.maximalIdeal_eq
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R := hm ▸ Ideal.mem_span_singleton_self ϖ
  have hle : Ideal.span {ϖ ^ 2} ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.pow_mem_of_mem _ hϖm 2 two_pos
  have h0 : a = 0 := IsDiscreteValuationRing.eq_zero_of_algebraMap_mem_maximalIdeal h a
    ((Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ hϖm)).1 (hle hx))
  rw [h0, map_zero, zero_add, Ideal.mem_span_singleton, pow_two,
    mul_comm (algebraMap k R b), mul_dvd_mul_iff_left hϖ.ne_zero,
    ← Ideal.mem_span_singleton, ← hm] at hx
  exact ⟨h0, IsDiscreteValuationRing.eq_zero_of_algebraMap_mem_maximalIdeal h b hx⟩

include h hϖ in
/-- Every element of a discrete valuation ring is `a + bϖ` modulo `ϖ²`. -/
theorem _root_.IsDiscreteValuationRing.exists_expansion_sub_mem_span_sq (r : R) : ∃ a b : k,
    algebraMap k R a + algebraMap k R b * ϖ - r ∈ Ideal.span {ϖ ^ 2} := by
  have hres : ∀ r : R, ∃ a : k, ∃ d : R, r = algebraMap k R a + ϖ * d := fun r => by
    obtain ⟨a, ha⟩ := h.2 (IsLocalRing.residue R r)
    have : r - algebraMap k R a ∈ IsLocalRing.maximalIdeal R := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact ha.symm
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at this
    obtain ⟨d, hd⟩ := this
    exact ⟨a, d, by rw [← hd]; ring⟩
  obtain ⟨a, d, rfl⟩ := hres r
  obtain ⟨b, c, rfl⟩ := hres d
  refine ⟨a, b, Ideal.mem_span_singleton.2 ⟨-c, ?_⟩⟩
  ring

include h in
/-- The dual numbers are the second infinitesimal neighbourhood of the point of a discrete
valuation ring whose residue field is the ground field. -/
theorem _root_.IsDiscreteValuationRing.exists_dualNumber_ringEquiv
    (I : Ideal R) (hI : I = IsLocalRing.maximalIdeal R ^ 2) :
    ∃ α : DualNumber k ≃+* R ⧸ I,
      (∀ c : k, α (algebraMap k (DualNumber k) c) = Ideal.Quotient.mk I (algebraMap k R c)) ∧
      ∀ x : DualNumber k, α x ∈ Ideal.map (Ideal.Quotient.mk I) (IsLocalRing.maximalIdeal R) ↔
        TrivSqZeroExt.fst x = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hI2 : I = Ideal.span {ϖ ^ 2} := by
    rw [hI, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have h2 : Ideal.Quotient.mk I ϖ * Ideal.Quotient.mk I ϖ = 0 := by
    rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem, hI2]
    exact Ideal.mem_span_singleton_self _
  let α : DualNumber k →ₐ[k] R ⧸ I := DualNumber.lift
    ⟨(Algebra.ofId k (R ⧸ I), Ideal.Quotient.mk I ϖ), h2, fun _ => Commute.all _ _⟩
  have hα : ∀ x : DualNumber k, α x = Ideal.Quotient.mk I
      (algebraMap k R x.fst + algebraMap k R x.snd * ϖ) := fun x => by
    rw [map_add, map_mul]
    exact DualNumber.lift_apply_apply _ x
  have hinj : Function.Injective α := by
    refine (injective_iff_map_eq_zero α).2 fun x hx => ?_
    rw [hα, Ideal.Quotient.eq_zero_iff_mem, hI2] at hx
    obtain ⟨h0, h1⟩ := IsDiscreteValuationRing.eq_zero_of_expansion_mem_span_sq h hϖ _ _ hx
    exact TrivSqZeroExt.ext h0 h1
  have hsurj : Function.Surjective α := fun y => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, b, hab⟩ := IsDiscreteValuationRing.exists_expansion_sub_mem_span_sq h hϖ r
    refine ⟨TrivSqZeroExt.inl a + TrivSqZeroExt.inr b, ?_⟩
    rw [hα, Ideal.Quotient.eq, hI2]
    simpa using hab
  have hIm : I ≤ IsLocalRing.maximalIdeal R := hI ▸ Ideal.pow_le_self two_ne_zero
  refine ⟨RingEquiv.ofBijective α ⟨hinj, hsurj⟩, fun c => α.commutes c, fun x => ?_⟩
  change α x ∈ _ ↔ _
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
  rw [hα, Ideal.mem_quotient_iff_mem hIm, Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ hϖm)]
  exact ⟨IsDiscreteValuationRing.eq_zero_of_algebraMap_mem_maximalIdeal h _, fun h0 => by simp [h0]⟩

end DualNumberNeighbourhood

/-- Restriction of a function on the dual numbers to the closed point takes its constant
term. -/
theorem appTop_specMap_fstHom (k : Type u) [Field k] (w : k[ε]) :
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)).appTop
        ((Scheme.ΓSpecIso (.of k[ε])).inv w) =
      (Scheme.ΓSpecIso (.of k)).inv (TrivSqZeroExt.fst w) := by
  have := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
  change _ = (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom ≫
    (Scheme.ΓSpecIso (.of k)).inv) w
  exact congr($(this.symm) w)

/-- Two functions on the spectrum of the dual numbers which vanish at the closed point have product
zero. -/
theorem mul_eq_zero_of_appTop_eq_zero {k : Type u} [Field k] {z : k[ε]}
    (hz : TrivSqZeroExt.fst z = 0) {y : Γ(Spec (.of k[ε]), ⊤)}
    (hy : (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)).appTop y = 0) :
    (Scheme.ΓSpecIso (.of k[ε])).inv z * y = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, (Scheme.ΓSpecIso (.of k[ε])).inv w = y :=
    ⟨(Scheme.ΓSpecIso (.of k[ε])).hom y, Iso.hom_inv_id_apply _ y⟩
  rw [appTop_specMap_fstHom] at hy
  have hw : TrivSqZeroExt.fst w = 0 := by
    have := congrArg (Scheme.ΓSpecIso (.of k)).hom hy
    rwa [Iso.inv_hom_id_apply, map_zero] at this
  have hzw : z * w = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hz]
    · simp [TrivSqZeroExt.snd_mul, hz, hw]
  rw [← map_mul, hzw, map_zero]

/-- Let `X₀ ⊆ X` be the closed fibre of a scheme over the dual numbers. A function on the
dual numbers vanishing at the closed point annihilates the functions on `X` which vanish
on `X₀`. -/
theorem mul_eq_zero_of_isPullback_dualNumber {k : Type u} [Field k] {X X₀ : Scheme.{u}}
    {i : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of k)} {p : X ⟶ Spec (.of k[ε])}
    (H : IsPullback i f₀ p (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)))
    (z : k[ε]) (hz : TrivSqZeroExt.fst z = 0) (U : X.affineOpens) (f : Γ(X, U.1))
    (hf : (i.app U.1) f = 0) :
    X.presheaf.map (homOfLE le_top).op (p.appTop ((Scheme.ΓSpecIso (.of k[ε])).inv z)) * f =
      0 := by
  let q : Spec (.of k) ⟶ Spec (.of k[ε]) :=
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
  have hq : ∀ w : k[ε], q.appTop ((Scheme.ΓSpecIso (.of k[ε])).inv w) =
      (Scheme.ΓSpecIso (.of k)).inv (TrivSqZeroExt.fst w) := appTop_specMap_fstHom k
  have hle : (⊤ : (Spec (.of k)).Opens) ≤ q ⁻¹ᵁ ⊤ := le_top
  have hqtop : q.appLE ⊤ ⊤ hle = q.appTop := Scheme.Hom.appLE_eq_app q
  have hqs : Function.Surjective (q.appLE ⊤ ⊤ hle) := by
    rw [hqtop]
    intro y
    refine ⟨(Scheme.ΓSpecIso (.of k[ε])).inv
      (TrivSqZeroExt.inl ((Scheme.ΓSpecIso (.of k)).hom y)), ?_⟩
    rw [hq, TrivSqZeroExt.fst_inl]
    exact Iso.hom_inv_id_apply _ y
  have hsq := isPushout_appLE_of_isPullback H (isAffineOpen_top _) U.2 (le_top : U.1 ≤ p ⁻¹ᵁ ⊤)
    (isAffineOpen_top _) hle rfl
  have h := CommRingCat.mul_eq_zero_of_isPushout_of_surjective hsq hqs
    (a := (Scheme.ΓSpecIso (.of k[ε])).inv z) (fun y hy => ?_) (s := f) ?_
  · have hp : p.appLE ⊤ U.1 le_top = p.appTop ≫
        X.presheaf.map (homOfLE le_top).op := rfl
    rw [hp] at h
    exact h
  · rw [hqtop] at hy
    exact mul_eq_zero_of_appTop_eq_zero hz hy
  · change (i.app U.1 ≫ _) f = 0
    rw [CommRingCat.comp_apply, hf, map_zero]

/-- The global sections of a trivial module on a scheme with only constant functions, pushed
forward to a point, are one-dimensional. -/
theorem isSimpleModule_of_sections_of_iso_unit (k : Type u) [Field k] {X : Scheme.{u}}
    (h : X ⟶ Spec (.of k)) [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop)]
    {R : CommRingCat.{u}} (u : Spec (.of k) ≅ Spec R) (f : X ⟶ Spec R) (hf : f = h ≫ u.hom)
    (M : X.Modules) (e : M ≅ SheafOfModules.unit X.ringCatSheaf) :
    IsSimpleModule R (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward f).obj M)) := by
  have : IsIso ((Scheme.ΓSpecIso R).inv ≫ f.appTop) := by
    have : IsIso u.hom.appTop := by
      change IsIso (Scheme.Γ.map u.hom.op)
      infer_instance
    have hfac : (Scheme.ΓSpecIso R).inv ≫ f.appTop =
        ((Scheme.ΓSpecIso R).inv ≫ u.hom.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom) ≫
          (Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop := by
      rw [hf, Scheme.Hom.comp_appTop]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hfac]
    infer_instance
  let β := (asIso ((Scheme.ΓSpecIso R).inv ≫ f.appTop)).commRingCatIsoToRingEquiv
  have hF : IsField Γ(X, ⊤) := MulEquiv.isField (Field.toIsField k)
    (asIso ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop)).commRingCatIsoToRingEquiv.symm.toMulEquiv
  let φ : Γ(M, ⊤) ≃+ Γ(X, ⊤) :=
    { toFun := fun s => e.hom.app ⊤ s
      invFun := fun s => e.inv.app ⊤ s
      left_inv := fun s => congrArg (fun α : M ⟶ M => α.app ⊤ s) e.hom_inv_id
      right_inv := fun s => congrArg
        (fun α : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf =>
          α.val.app (Opposite.op ⊤) s) e.inv_hom_id
      map_add' := fun s t => map_add _ s t }
  refine IsSimpleModule.of_addEquiv_of_ringEquiv hF β φ fun r x => ?_
  exact Scheme.Modules.Hom.app_smul e.hom (β r) x

/-- The closed point of the spectrum of the dual numbers is its only point. -/
theorem surjective_specMap_fstHom (k : Type u) [Field k] :
    Surjective (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) := by
  refine ⟨fun y => ?_⟩
  refine ⟨(⊥ : PrimeSpectrum k), PrimeSpectrum.ext ?_⟩
  have hmax : (RingHom.ker (TrivSqZeroExt.fstHom k k k).toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨TrivSqZeroExt.inl c, rfl⟩
  refine hmax.eq_of_le y.isPrime.ne_top fun x hx => ?_
  have hx0 : x.fst = 0 := hx
  have : x * x = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [hx0]
    · simp [TrivSqZeroExt.snd_mul, hx0]
  exact (y.isPrime.mem_or_mem (this ▸ y.asIdeal.zero_mem)).elim id id

/-- The two points of the closed fibre of the tangent vector at `e` agree: the homomorphism
`𝒪_{X,e} → 𝒪_{X,e}/I ≅ k[ε] → k` is the residue map followed by `ψ : κ(e) → k`. -/
theorem mk_comp_symm_comp_fst {k : Type u} [Field k] (X : Scheme.{u}) (e : X)
    (φ : CommRingCat.of k ⟶ X.presheaf.stalk e) (ψ : X.residueField e ⟶ CommRingCat.of k)
    (h1 : φ ≫ X.residue e ≫ ψ = 𝟙 _)
    (hbij : Function.Bijective (fun c : k => IsLocalRing.residue (X.presheaf.stalk e) (φ c)))
    (I : Ideal (X.presheaf.stalk e)) (α : DualNumber k ≃+* X.presheaf.stalk e ⧸ I)
    (hsymm : ∀ c : k, α.symm (Ideal.Quotient.mk I (φ c)) = algebraMap k (DualNumber k) c)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk e),
      TrivSqZeroExt.fst (α.symm (Ideal.Quotient.mk I a)) = 0) :
    (CommRingCat.ofHom (Ideal.Quotient.mk I) : X.presheaf.stalk e ⟶ .of _) ≫
      (CommRingCat.ofHom α.symm.toRingHom : _ ⟶ .of k[ε]) ≫
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom : _ ⟶ .of k) =
      X.residue e ≫ ψ := by
  refine CommRingCat.hom_ext (RingHom.ext fun (r : X.presheaf.stalk e) => ?_)
  obtain ⟨c, hc⟩ := hbij.2 (IsLocalRing.residue _ r)
  let x : X.presheaf.stalk e := φ c
  have hr : r - x ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk e) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm
  have hres : (X.residue e) (r - x) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hr
  have h2 : ψ (X.residue e x) = c :=
    congrArg (fun χ : CommRingCat.of k ⟶ .of k => χ c) h1
  change TrivSqZeroExt.fst (α.symm (Ideal.Quotient.mk I r)) = ψ (X.residue e r)
  have h3 : TrivSqZeroExt.fst (α.symm (Ideal.Quotient.mk I x)) = c :=
    congrArg TrivSqZeroExt.fst (hsymm c)
  conv_lhs => rw [← sub_add_cancel r x, map_add, map_add, TrivSqZeroExt.fst_add, hm _ hr, h3,
    zero_add]
  conv_rhs => rw [← sub_add_cancel r x, map_add, map_add, hres, map_zero, zero_add, h2]

end AlgebraicGeometry
