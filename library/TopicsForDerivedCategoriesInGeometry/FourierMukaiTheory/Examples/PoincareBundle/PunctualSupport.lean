/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.LocalDiscreteValuationRing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpenUniversal
public import Preliminaries.SitesAndSheaves.DerivedTensorModuleSheaf.ChangeOfRings
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Schemes.AffineBaseChange.StructureSheaf
public import SchemeTheory.Schemes.Modules.ResidueFieldChart

/-!
# A perfect object with cohomology supported at a point

A perfect object on a locally noetherian Jacobson scheme whose derived fibres vanish away from a
closed point `e` with discrete valuation ring as local ring is the structure sheaf of the point,
placed in degree one, if its pullback to `Spec κ(e)` has cohomology in the degrees `0` and `1` only,
with one-dimensional `H⁰`, and the maximal ideal at `e` annihilates the `H⁰` of its pullback to the
second infinitesimal neighbourhood of `e` [Mum70, Section 13].

## Main results

* `AlgebraicGeometry.nonempty_iso_singleFunctor_one_pushforward_unit`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry
open scoped TensorProduct MonObj DualNumber
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward)

universe u

namespace AlgebraicGeometry

/-! ### Globalization: a perfect object supported at a closed point -/

section Global

attribute [local instance] HasDerivedCategory.standard

variable (X : Scheme.{u}) (e : X)

/-- If the derived fibres of a perfect object `E` vanish at the closed points other than `e`, then
the cohomology sheaves of `E` have no sections over the opens not containing `e`. -/
theorem subsingleton_sections_homology_of_fibres [JacobsonSpace X] (he : IsClosed ({e} : Set X))
    (E : DerivedCategory X.Modules) (hE : RingedSpace.IsPerfect.{u, u + 1} (X := X.toRingedSpace) E)
    (hfib : ∀ x : X, IsClosed ({x} : Set X) → x ≠ e → ∀ j : ℤ, IsZero
      ((DerivedCategory.homologyFunctor (Spec (X.residueField x)).Modules j).obj
        ((derivedPullback (X.fromSpecResidueField x).toLRSHom.toShHom).obj E)))
    (j : ℤ) (V : X.Opens) (hV : e ∉ V) :
    Subsingleton Γ((DerivedCategory.homologyFunctor X.Modules j).obj E, V) := by
  let W := Scheme.Modules.singleDegreeRankOpen E (j + 1) 0
  have hW : (W : Set X)ᶜ ⊆ {e} := by
    rw [← JacobsonSpace.closure_inter_closedPoints W.isOpen.isClosed_compl]
    refine closure_minimal (fun x hx => ?_) he
    by_contra hxe
    refine hx.1 (Scheme.Modules.mem_singleDegreeRankOpen_of_finrank E (j + 1) 0 hE x fun i => ?_)
    have := ModuleCat.subsingleton_of_isZero
      ((moduleSpecΓFunctor (R := X.residueField x)).map_isZero (hfib x hx.2 hxe i))
    rw [ite_self]
    exact Module.finrank_zero_of_subsingleton
  have hVW : V ≤ W := fun x hx => by
    by_contra h
    exact hV (Set.mem_singleton_iff.1 (hW h) ▸ hx)
  have h := (Scheme.Modules.isSingleDegreeRank_singleDegreeRankOpen E (j + 1) 0).1 j (by lia)
  have hz : IsZero ((Scheme.Modules.toPresheaf _).obj
      ((Scheme.Modules.restrictFunctor W.ι).obj
        ((DerivedCategory.homologyFunctor X.Modules j).obj E))) :=
    Functor.map_isZero _ h
  have h' := AddCommGrpCat.subsingleton_of_isZero (hz.obj (Opposite.op (W.ι ⁻¹ᵁ V)))
  have hle : W.ι ''ᵁ W.ι ⁻¹ᵁ V = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 hVW
  rw [← hle]
  exact h'

/-- A quasi-coherent module on `Spec R` without sections over `D(f)` is `f`-power torsion. -/
theorem exists_pow_smul_eq_zero_of_subsingleton {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] (f : R) (h : Subsingleton Γ(M, PrimeSpectrum.basicOpen f))
    (x : moduleSpecΓFunctor.obj M) : ∃ n : ℕ, f ^ n • x = 0 := by
  let N := moduleSpecΓFunctor.obj M
  have i : tilde N ≅ M := @asIso _ _ _ _ M.fromTildeΓ
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M)
  have : Subsingleton Γ(tilde N, PrimeSpectrum.basicOpen f) := by
    let Z : (Spec R).Opens := PrimeSpectrum.basicOpen f
    change Subsingleton Γ(tilde N, Z)
    change Subsingleton Γ(M, Z) at h
    have hid : i.hom.app Z ≫ i.inv.app Z = 𝟙 _ := by
      rw [← Scheme.Modules.Hom.comp_app, i.hom_inv_id, Scheme.Modules.Hom.id_app]
    refine ⟨fun a b => ?_⟩
    have h₁ := ConcreteCategory.congr_hom hid a
    have h₂ := ConcreteCategory.congr_hom hid b
    rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h₁ h₂
    rw [← h₁, ← h₂]
    exact congrArg _ (h.elim _ _)
  obtain ⟨⟨_, n, rfl⟩, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f)
    (f := (tilde.toOpen N (PrimeSpectrum.basicOpen f)).hom) (x₁ := x) (x₂ := 0)
    (Subsingleton.elim (α := Γ(tilde N, PrimeSpectrum.basicOpen f)) _ _)
  exact ⟨n, hc.trans (smul_zero _)⟩

/-- A module on a scheme all of whose groups of sections are trivial is zero. -/
theorem isZero_of_forall_subsingleton_sections {Y : Scheme.{u}} (M : Y.Modules)
    (h : ∀ V : Y.Opens, Subsingleton Γ(M, V)) : IsZero M := by
  refine (IsZero.iff_id_eq_zero M).2 (Scheme.Modules.hom_ext _ _ fun V => ?_)
  have := h V
  ext x
  exact Subsingleton.elim _ _

/-- A module without sections over the opens not containing `e` pulls back to zero along a
morphism which does not meet `e`. -/
theorem isZero_pullback_of_notMem_range (he : IsClosed ({e} : Set X)) (M : X.Modules)
    (hM : ∀ V : X.Opens, e ∉ V → Subsingleton Γ(M, V)) {Y : Scheme.{u}} (g : Y ⟶ X)
    (hg : ∀ y, g y ≠ e) : IsZero ((Scheme.Modules.pullback g).obj M) := by
  let U : X.Opens := ⟨{e}ᶜ, he.isOpen_compl⟩
  have hU : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj M) :=
    isZero_of_forall_subsingleton_sections _ fun V => hM (U.ι ''ᵁ V) (by
      rintro ⟨y, _, hy⟩
      exact y.2 (Set.mem_singleton_iff.2 hy))
  have hrange : Set.range g ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact hg y
  let l := IsOpenImmersion.lift U.ι g hrange
  have hl : l ≫ U.ι = g := IsOpenImmersion.lift_fac _ _ _
  refine IsZero.of_iso ((Scheme.Modules.pullback l).map_isZero
    (hU.of_iso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app M))) ?_
  exact (Scheme.Modules.pullbackCongr hl.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp l U.ι).app M).symm

/-- If the global sections of a module on the spectrum of a local ring form the residue field,
then the maximal ideal of the local ring at the closed point annihilates its stalk there. -/
theorem smul_stalk_closedPoint_eq_zero {R : CommRingCat.{u}} [IsLocalRing R]
    (M : (Spec R).Modules)
    (h : moduleSpecΓFunctor.obj M ≅ ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R))
    (p : Spec R) (hp : p = IsLocalRing.closedPoint R)
    (b : (Spec R).presheaf.stalk p)
    (hb : b ∈ IsLocalRing.maximalIdeal _)
    (z : TopCat.Presheaf.stalk (C := Ab.{u}) M.val.presheaf p) : b • z = 0 := by
  have htop : ∀ U : (Spec R).Opens, p ∈ U → U = ⊤ := fun U hU => by
    subst hp
    exact (IsLocalRing.closedPoint_mem_iff U).1 hU
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf z
  obtain rfl := htop U hU
  obtain ⟨V, hV, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq (Spec R).presheaf b
  obtain rfl := htop V hV
  have hr : (Scheme.ΓSpecIso R).hom r ∈ IsLocalRing.maximalIdeal R := by
    by_contra hc
    have hu : IsUnit r := by
      have := (IsLocalRing.notMem_maximalIdeal.1 hc).map (Scheme.ΓSpecIso R).inv.hom
      simpa using this
    exact hb (hu.map ((Spec R).presheaf.germ ⊤ _ hV).hom)
  have hann : (Scheme.ΓSpecIso R).hom r ∈ Module.annihilator R (moduleSpecΓFunctor.obj M) := by
    rw [h.toLinearEquiv.annihilator_eq, Ideal.annihilator_quotient]
    exact hr
  have hsm : r • (show Γ(M, ⊤) from s) = 0 := by
    have h₀ := Module.mem_annihilator.1 hann (show moduleSpecΓFunctor.obj M from s)
    change (Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom r) • (show Γ(M, ⊤) from s) = 0 at h₀
    simpa using h₀
  refine ((PresheafOfModules.germ_smul (R := (Spec R).presheaf) M.val _ ⊤ hU r s).symm).trans ?_
  exact (congrArg _ hsm).trans
    (map_zero (TopCat.Presheaf.germ (C := Ab.{u}) M.val.presheaf ⊤ _ hU).hom)

/-- If the pullback of `M` to the local scheme at `e` has the residue field as global sections,
then the maximal ideal at `e` annihilates the stalk `M_e`. -/
theorem maximalIdeal_le_annihilator_stalk_of_pullback (M : X.Modules)
    (h : moduleSpecΓFunctor.obj ((Scheme.Modules.pullback (X.fromSpecStalk e)).obj M) ≅
      ModuleCat.of (X.presheaf.stalk e)
        (X.presheaf.stalk e ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk e)))
    (x : X) (hx : x = e) :
    IsLocalRing.maximalIdeal (X.presheaf.stalk x) ≤
      Module.annihilator (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  let t := X.fromSpecStalk e
  let cp : Spec (X.presheaf.stalk e) := IsLocalRing.closedPoint (X.presheaf.stalk e)
  obtain rfl : x = t cp := hx.trans Scheme.fromSpecStalk_closedPoint.symm
  intro a ha
  refine Module.mem_annihilator.2 fun m => ?_
  let : Algebra (X.presheaf.stalk (t cp)) ((Spec (X.presheaf.stalk e)).presheaf.stalk cp) :=
    (t.stalkMap cp).hom.toAlgebra
  have := flat_fromSpecStalk X e
  have : Flat t := this
  have : Module.Flat (X.presheaf.stalk (t cp)) ((Spec (X.presheaf.stalk e)).presheaf.stalk cp) :=
    Flat.stalkMap t cp
  have : IsLocalHom (algebraMap (X.presheaf.stalk (t cp))
      ((Spec (X.presheaf.stalk e)).presheaf.stalk cp)) :=
    inferInstanceAs (IsLocalHom (t.stalkMap cp).hom)
  have : Module.FaithfullyFlat (X.presheaf.stalk (t cp))
      ((Spec (X.presheaf.stalk e)).presheaf.stalk cp) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let pe := Scheme.Modules.pullbackStalkEquiv t M cp
  have hb : algebraMap _ ((Spec (X.presheaf.stalk e)).presheaf.stalk cp) a ∈
      IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal] at ha ⊢
    exact fun hu => ha (isUnit_of_map_unit (algebraMap _ _) a hu)
  refine (Module.FaithfullyFlat.one_tmul_eq_zero_iff (X.presheaf.stalk (t cp))
    (M.presheaf.stalk (t cp)) (A := (Spec (X.presheaf.stalk e)).presheaf.stalk cp) (a • m)).1 ?_
  have h0 := smul_stalk_closedPoint_eq_zero _ h cp rfl _ hb (pe.symm (1 ⊗ₜ m))
  have h1 := congrArg pe h0
  rw [map_smul, map_zero, pe.apply_symm_apply] at h1
  refine Eq.trans ?_ h1
  rw [TensorProduct.tmul_smul, algebra_compatible_smul
    ((Spec (X.presheaf.stalk e)).presheaf.stalk cp) a]
  rfl

/-- The stalks of a zero module vanish. -/
theorem subsingleton_stalk_of_isZero {Y : Scheme.{u}} {N : Y.Modules} (h : IsZero N) (y : Y) :
    Subsingleton (TopCat.Presheaf.stalk (C := Ab.{u}) N.val.presheaf y) := by
  refine ⟨fun a b => ?_⟩
  suffices ∀ c : TopCat.Presheaf.stalk (C := Ab.{u}) N.val.presheaf y, c = 0 from
    (this a).trans (this b).symm
  intro c
  obtain ⟨V, hV, v, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf c
  have hv : v = 0 := by
    have h0 : (𝟙 N : N ⟶ N) = 0 := h.eq_of_src _ _
    exact ConcreteCategory.congr_hom (congrArg (fun φ : N ⟶ N => φ.app V) h0) v
  rw [hv]
  exact map_zero _

/-- A module of finite type with no sections away from the closed point `e`, whose pullback to
the local scheme at `e` vanishes, is zero. -/
theorem isZero_of_isZero_pullback_fromSpecStalk (M : X.Modules) [M.IsFiniteType]
    (h₀ : ∀ V : X.Opens, e ∉ V → Subsingleton Γ(M, V)) (he : IsClosed ({e} : Set X))
    (h : IsZero ((Scheme.Modules.pullback (X.fromSpecStalk e)).obj M)) : IsZero M := by
  refine DCAG.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty M ?_
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hnt := (SheafOfModules.mem_supp_iff_nontrivial_stalk M x).1 hx
  have hxe : x = e := by
    by_contra hne
    refine not_subsingleton_iff_nontrivial.2 hnt ⟨fun a b => ?_⟩
    suffices ∀ c : TopCat.Presheaf.stalk (C := Ab.{u}) M.val.presheaf x, c = 0 from
      (this a).trans (this b).symm
    intro c
    obtain ⟨V, hV, v, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf c
    let W : X.Opens := V ⊓ ⟨{e}ᶜ, he.isOpen_compl⟩
    have hW : x ∈ W := ⟨hV, hne⟩
    have : Subsingleton Γ(M, W) := h₀ W (fun hc => hc.2 rfl)
    rw [← TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE inf_le_left : W ⟶ V) x hW v]
    exact (congrArg _ (Subsingleton.elim (α := Γ(M, W)) _ 0)).trans (map_zero _)
  let cp : Spec (X.presheaf.stalk e) := IsLocalRing.closedPoint (X.presheaf.stalk e)
  have hcp : cp ∈ SheafOfModules.supp ((Scheme.Modules.pullback (X.fromSpecStalk e)).obj M) := by
    rw [DCAG.Modules.supp_pullback, Set.mem_preimage]
    change X.fromSpecStalk e (IsLocalRing.closedPoint (X.presheaf.stalk e)) ∈ _
    rw [Scheme.fromSpecStalk_closedPoint]
    exact hxe ▸ hx
  exact not_subsingleton_iff_nontrivial.2
    ((SheafOfModules.mem_supp_iff_nontrivial_stalk _ _).1 hcp) (subsingleton_stalk_of_isZero h _)

/-- If the pullback of `M` to the local scheme at `e` is the residue field, then its pullback to
`Spec κ(e)` is the structure sheaf. -/
def pullbackResidueFieldIsoUnit (M : X.Modules)
    (ht : (Scheme.Modules.pullback (X.fromSpecStalk e)).obj M ≅
      tilde (ModuleCat.of (X.presheaf.stalk e)
        (X.presheaf.stalk e ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk e)))) :
    (Scheme.Modules.pullback (X.fromSpecResidueField e)).obj M ≅
      SheafOfModules.unit (Spec (X.residueField e)).ringCatSheaf :=
  have := ModuleCat.full_restrictScalars_of_surjective.{u}
    (f := (X.residue e).hom) (X.residue_surjective e)
  ((Scheme.Modules.pullbackComp (Spec.map (X.residue e)) (X.fromSpecStalk e)).app M).symm ≪≫
    (Scheme.Modules.pullback (Spec.map (X.residue e))).mapIso ht ≪≫
    (pullbackTildeIso _ _ (X.residue e)).app _ ≪≫
    (tilde.functor (X.residueField e)).mapIso
      ((asIso (ModuleCat.extendRestrictScalarsAdj (X.residue e).hom).counit).app
        (ModuleCat.of (X.residueField e) (X.residueField e))) ≪≫ tildeSelf

/-- A module with no sections away from the closed point `e`, whose pullback to the
local scheme at `e` is the residue field, is the direct image of the structure sheaf under any
closed immersion `g ≫ Spec κ(e) ⟶ X` with `g` an isomorphism. -/
theorem nonempty_iso_pushforward_unit (M : X.Modules)
    (h₀ : ∀ V : X.Opens, e ∉ V → Subsingleton Γ(M, V)) (he : IsClosed ({e} : Set X))
    (ht : (Scheme.Modules.pullback (X.fromSpecStalk e)).obj M ≅
      tilde (ModuleCat.of (X.presheaf.stalk e)
        (X.presheaf.stalk e ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk e))))
    {Z : Scheme.{u}} (s : Z ⟶ X) (g : Z ⟶ Spec (X.residueField e)) [IsIso g]
    (hs : g ≫ X.fromSpecResidueField e = s) :
    Nonempty (M ≅ (Scheme.Modules.pushforward s).obj (SheafOfModules.unit Z.ringCatSheaf)) := by
  have hΓ := moduleSpecΓFunctor.mapIso ht ≪≫ (tilde.toTildeΓNatIso.app (ModuleCat.of
    (X.presheaf.stalk e)
    (X.presheaf.stalk e ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk e)))).symm
  have ann := DCAG.ClosedImmersion.annihilatedByKer_fromSpecResidueField e he M h₀
    (maximalIdeal_le_annihilator_stalk_of_pullback X e M hΓ e rfl)
  have : IsClosedImmersion (X.fromSpecResidueField e) :=
    isClosed_singleton_iff_isClosedImmersion.1 he
  have : IsClosedImmersion s := by
    rw [← hs]
    infer_instance
  have hunit : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M) := by
    refine DCAG.ClosedImmersion.isIso_unit_app_of_smul_eq_zero s M fun U a ha m => ann U a ?_ m
    subst hs
    rw [Scheme.Hom.comp_app] at ha
    refine (ConcreteCategory.bijective_of_isIso
      (g.app (X.fromSpecResidueField e ⁻¹ᵁ U))).1 ?_
    exact ha.trans (map_zero _).symm
  refine ⟨asIso ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M) ≪≫
    (Scheme.Modules.pushforward s).mapIso ?_⟩
  exact (Scheme.Modules.pullbackCongr hs.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp g _).app M).symm ≪≫
    (Scheme.Modules.pullback g).mapIso (pullbackResidueFieldIsoUnit X e M ht) ≪≫
    DCAG.AlgebraicGeometry.AffineBaseChange.pullbackUnitIso g

/-! ### The object placed in degree one -/

variable [IsDomain (X.presheaf.stalk e)] [IsDiscreteValuationRing (X.presheaf.stalk e)]

/-- Annihilation by a scalar is invariant under isomorphisms of modules. -/
theorem _root_.ModuleCat.smul_eq_zero_of_iso
    {R : Type u} [Ring R] {M N : ModuleCat.{u} R} (c : M ≅ N) (r : R)
    (h : ∀ y : N, r • y = 0) (x : M) : r • x = 0 := by
  apply c.toLinearEquiv.injective
  rw [map_smul, map_zero]
  exact h _

/-- The morphism $\operatorname{Spec}(\mathcal{O}_{X,e}/I) \to X$. -/
abbrev thickening (I : Ideal (X.presheaf.stalk e)) :
    Spec (CommRingCat.of (X.presheaf.stalk e ⧸ I)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ X.fromSpecStalk e

omit [IsDomain (X.presheaf.stalk e)] [IsDiscreteValuationRing (X.presheaf.stalk e)] in
/-- The pullback to `Spec 𝒪_{X,e}/I` through the local scheme at `e` is the pullback along the
composite. -/
theorem nonempty_homology_quotientPullback_iso (E : DerivedCategory X.Modules)
    (F : DerivedCategory (Spec (X.presheaf.stalk e)).Modules)
    (hF : F = (derivedPullback (X.fromSpecStalk e).toLRSHom.toShHom).obj E)
    (I : Ideal (X.presheaf.stalk e)) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor
        (Spec (CommRingCat.of (X.presheaf.stalk e ⧸ I))).Modules i).obj (quotientPullback I F) ≅
      (DerivedCategory.homologyFunctor
        (Spec (CommRingCat.of (X.presheaf.stalk e ⧸ I))).Modules i).obj
        ((derivedPullback (thickening X e I).toLRSHom.toShHom).obj E)) := by
  subst hF
  exact ⟨(DerivedCategory.homologyFunctor
    (Spec (CommRingCat.of (X.presheaf.stalk e ⧸ I))).Modules i).mapIso
    ((DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom
      (X.fromSpecStalk e).toLRSHom.toShHom).app E)⟩

/-- The pullback of a perfect object to the local scheme at `e` has cohomology only in degree
one, given by the residue field, if the following holds: its cohomology is torsion; its pullback to
`Spec κ(e)` has cohomology in the degrees `0` and `1` only, with simple `H⁰`; and the maximal ideal
annihilates the `H⁰` of its pullback to the second infinitesimal neighbourhood of `e`. -/
theorem isZero_homology_and_iso_residueField_of_thickenings (E : DerivedCategory X.Modules)
    (F : DerivedCategory (Spec (X.presheaf.stalk e)).Modules)
    (hF : F = (derivedPullback (X.fromSpecStalk e).toLRSHom.toShHom).obj E)
    (hperf : DCAG.Cohomology.PerfectComplexes.IsPerfect
      (X := (Spec (X.presheaf.stalk e)).toRingedSpace) F)
    (htor : ∀ (ϖ : X.presheaf.stalk e), Irreducible ϖ →
      ∀ (i : ℤ) (x : moduleSpecΓFunctor.obj
        ((DerivedCategory.homologyFunctor (Spec (X.presheaf.stalk e)).Modules i).obj F)),
      ∃ n : ℕ, ϖ ^ n • x = 0)
    (h₁ : ∀ I : Ideal (X.presheaf.stalk e),
      I = IsLocalRing.maximalIdeal (X.presheaf.stalk e) ^ 1 →
      (∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero ((DerivedCategory.homologyFunctor
        (Spec (CommRingCat.of (X.presheaf.stalk e ⧸ I))).Modules i).obj
        ((derivedPullback (thickening X e I).toLRSHom.toShHom).obj E))) ∧
      IsSimpleModule (X.presheaf.stalk e ⧸ I) (moduleSpecΓFunctor.obj
        ((DerivedCategory.homologyFunctor
          (Spec (CommRingCat.of (X.presheaf.stalk e ⧸ I))).Modules 0).obj
          ((derivedPullback (thickening X e I).toLRSHom.toShHom).obj E))))
    (h₂ : ∀ I : Ideal (X.presheaf.stalk e),
      I = IsLocalRing.maximalIdeal (X.presheaf.stalk e) ^ 2 →
      ∀ x : moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor
          (Spec (CommRingCat.of (X.presheaf.stalk e ⧸ I))).Modules 0).obj
          ((derivedPullback (thickening X e I).toLRSHom.toShHom).obj E)),
      ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk e), Ideal.Quotient.mk I a • x = 0) :
    (∀ i : ℤ, i ≠ 1 → IsZero
      ((DerivedCategory.homologyFunctor (Spec (X.presheaf.stalk e)).Modules i).obj F)) ∧
      Nonempty (moduleSpecΓFunctor.obj
          ((DerivedCategory.homologyFunctor (Spec (X.presheaf.stalk e)).Modules 1).obj F) ≅
        ModuleCat.of (X.presheaf.stalk e)
          (X.presheaf.stalk e ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk e))) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk e)
  have hm : IsLocalRing.maximalIdeal (X.presheaf.stalk e) = Ideal.span {ϖ} :=
    hϖ.maximalIdeal_eq
  have hpow : ∀ n : ℕ, Ideal.span {ϖ ^ n} =
      IsLocalRing.maximalIdeal (X.presheaf.stalk e) ^ n := fun n => by
    rw [hm, Ideal.span_singleton_pow]
  have comp := fun I i => (nonempty_homology_quotientPullback_iso X e E F hF I i).some
  refine isZero_homology_and_nonempty_iso_residueField (X.presheaf.stalk e) ϖ hm hϖ.ne_zero F
    hperf (htor ϖ hϖ) (fun i h0 h1 => ?_) ?_ (fun x => ?_)
  · exact ((h₁ _ (hpow 1)).1 i h0 h1).of_iso (comp _ i)
  · have := (h₁ _ (hpow 1)).2
    exact IsSimpleModule.congr (moduleSpecΓFunctor.mapIso (comp _ 0)).toLinearEquiv
  · exact ModuleCat.smul_eq_zero_of_iso (moduleSpecΓFunctor.mapIso (comp (Ideal.span {ϖ ^ 2}) 0)) _
      (fun y => h₂ _ (hpow 2) y ϖ (hm ▸ Ideal.mem_span_singleton_self ϖ)) x

omit [IsDomain (X.presheaf.stalk e)] [IsDiscreteValuationRing (X.presheaf.stalk e)] in
/-- The cohomology sheaves of the pullback of `E` to the local scheme at `e` are torsion if the
cohomology sheaves of `E` have no sections away from `e`. -/
theorem exists_pow_smul_eq_zero_of_homology_stalk (he : IsClosed ({e} : Set X))
    (E : DerivedCategory X.Modules)
    (h₀ : ∀ (j : ℤ) (V : X.Opens), e ∉ V →
      Subsingleton Γ((DerivedCategory.homologyFunctor X.Modules j).obj E, V))
    (ϖ : X.presheaf.stalk e) (hϖ : ϖ ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk e)) (i : ℤ)
    [((DerivedCategory.homologyFunctor (Spec (X.presheaf.stalk e)).Modules i).obj
      ((derivedPullback (X.fromSpecStalk e).toLRSHom.toShHom).obj E)).IsQuasicoherent]
    (x : moduleSpecΓFunctor.obj
      ((DerivedCategory.homologyFunctor (Spec (X.presheaf.stalk e)).Modules i).obj
        ((derivedPullback (X.fromSpecStalk e).toLRSHom.toShHom).obj E))) :
    ∃ n : ℕ, ϖ ^ n • x = 0 := by
  have := flat_fromSpecStalk X e
  refine exists_pow_smul_eq_zero_of_subsingleton _ ϖ ?_ x
  let D : (Spec (X.presheaf.stalk e)).Opens := PrimeSpectrum.basicOpen ϖ
  have hD : ∀ y : D, (D.ι ≫ X.fromSpecStalk e) y ≠ e := by
    intro y hy
    have hcp : (y : Spec (X.presheaf.stalk e)) =
        IsLocalRing.closedPoint (X.presheaf.stalk e) :=
      (X.fromSpecStalk e).isEmbedding.injective
        (hy.trans Scheme.fromSpecStalk_closedPoint.symm)
    exact (hcp ▸ y.2 : IsLocalRing.closedPoint (X.presheaf.stalk e) ∈
      PrimeSpectrum.basicOpen ϖ) hϖ
  have hz := isZero_pullback_of_notMem_range X e he _ (h₀ i) (D.ι ≫ X.fromSpecStalk e) hD
  have hz' : IsZero ((Scheme.Modules.restrictFunctor D.ι).obj
      ((DerivedCategory.homologyFunctor (Spec (X.presheaf.stalk e)).Modules i).obj
        ((derivedPullback (X.fromSpecStalk e).toLRSHom.toShHom).obj E))) :=
    hz.of_iso ((Scheme.Modules.restrictFunctorIsoPullback D.ι).app _ ≪≫
      (Scheme.Modules.pullback D.ι).mapIso
        ((AlgebraicGeometry.Scheme.Modules.homologyDerivedPullbackIso
          (X.fromSpecStalk e) i).app E) ≪≫
      (Scheme.Modules.pullbackComp D.ι (X.fromSpecStalk e)).app _)
  have h : Subsingleton Γ((Scheme.Modules.restrictFunctor D.ι).obj
      ((DerivedCategory.homologyFunctor (Spec (X.presheaf.stalk e)).Modules i).obj
        ((derivedPullback (X.fromSpecStalk e).toLRSHom.toShHom).obj E)), ⊤) :=
    AddCommGrpCat.subsingleton_of_isZero
      ((Functor.map_isZero (Scheme.Modules.toPresheaf _) hz').obj (Opposite.op ⊤))
  have hDD : D.ι ''ᵁ ⊤ = PrimeSpectrum.basicOpen ϖ := Scheme.Opens.ι_image_top D
  rw [← hDD]
  exact h

/-- A quasi-coherent module on `Spec R` is given by its global sections. -/
def isoTildeOfIsQuasicoherent {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent] :
    N ≅ (tilde.functor R).obj (moduleSpecΓFunctor.obj N) :=
  (asIso N.fromTildeΓ).symm

/-- **[Mum70, Section 13]**, for a perfect object supported at a point: a
perfect object `E` whose derived fibres vanish at the closed points other than `e`, whose fibre at
`e` has cohomology in the degrees `0` and `1` only, with simple `H⁰`, and for which the maximal
ideal annihilates the `H⁰` of the pullback to the second infinitesimal neighbourhood of `e`, is the
direct image of the structure sheaf under `s`, placed in degree one. -/
theorem nonempty_iso_singleFunctor_one_pushforward_unit [IsLocallyNoetherian X]
    [JacobsonSpace X] (he : IsClosed ({e} : Set X)) (E : DerivedCategory X.Modules)
    (hE : RingedSpace.IsPerfect.{u, u + 1} (X := X.toRingedSpace) E)
    (hfib : ∀ x : X, IsClosed ({x} : Set X) → x ≠ e → ∀ j : ℤ, IsZero
      ((DerivedCategory.homologyFunctor (Spec (X.residueField x)).Modules j).obj
        ((derivedPullback (X.fromSpecResidueField x).toLRSHom.toShHom).obj E)))
    (h₁ : ∀ I : Ideal (X.presheaf.stalk e),
      I = IsLocalRing.maximalIdeal (X.presheaf.stalk e) ^ 1 →
      (∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero ((DerivedCategory.homologyFunctor
        (Spec (CommRingCat.of (X.presheaf.stalk e ⧸ I))).Modules i).obj
        ((derivedPullback (thickening X e I).toLRSHom.toShHom).obj E))) ∧
      IsSimpleModule (X.presheaf.stalk e ⧸ I) (moduleSpecΓFunctor.obj
        ((DerivedCategory.homologyFunctor
          (Spec (CommRingCat.of (X.presheaf.stalk e ⧸ I))).Modules 0).obj
          ((derivedPullback (thickening X e I).toLRSHom.toShHom).obj E))))
    (h₂ : ∀ I : Ideal (X.presheaf.stalk e),
      I = IsLocalRing.maximalIdeal (X.presheaf.stalk e) ^ 2 →
      ∀ x : moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor
          (Spec (CommRingCat.of (X.presheaf.stalk e ⧸ I))).Modules 0).obj
          ((derivedPullback (thickening X e I).toLRSHom.toShHom).obj E)),
      ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk e), Ideal.Quotient.mk I a • x = 0)
    {Z : Scheme.{u}} (s : Z ⟶ X) (g : Z ⟶ Spec (X.residueField e)) [IsIso g]
    (hs : g ≫ X.fromSpecResidueField e = s) :
    Nonempty (E ≅ (DerivedCategory.singleFunctor X.Modules 1).obj
      ((Scheme.Modules.pushforward s).obj (SheafOfModules.unit Z.ringCatSheaf))) := by
  have := flat_fromSpecStalk X e
  have h₀ := subsingleton_sections_homology_of_fibres X e he E hE hfib
  have hperf := RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback.{u}
    (X.fromSpecStalk e).toLRSHom.toShHom E hE
  have hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (Spec (X.presheaf.stalk e)).Modules i).obj
      ((derivedPullback (X.fromSpecStalk e).toLRSHom.toShHom).obj E)).IsQuasicoherent := fun i =>
    @SheafOfModules.isQuasicoherent_of_isCoherent _ _ _ _
      (isCoherent_homology_of_isPerfect' (Spec (X.presheaf.stalk e)) _ hperf i)
  obtain ⟨hF, ⟨hF1⟩⟩ := isZero_homology_and_iso_residueField_of_thickenings X e E _ rfl hperf
    (fun ϖ hϖ i x =>
      have := hqc i
      exists_pow_smul_eq_zero_of_homology_stalk X e he E h₀ ϖ hϖ.not_isUnit i x) h₁ h₂
  have hcoh := isCoherent_homology_of_isPerfect X E hE
  have pb := fun i : ℤ =>
    (AlgebraicGeometry.Scheme.Modules.homologyDerivedPullbackIso (X.fromSpecStalk e) i).app E
  have hE0 : ∀ i : ℤ, i ≠ 1 → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj E) := by
    intro i hi
    have := @_root_.SheafOfModules.IsCoherent.isFiniteType _ _ _ _ (hcoh i)
    exact isZero_of_isZero_pullback_fromSpecStalk X e _ (h₀ i) he ((hF i hi).of_iso (pb i).symm)
  have := hqc 1
  obtain ⟨φ⟩ := nonempty_iso_pushforward_unit X e
    ((DerivedCategory.homologyFunctor X.Modules 1).obj E) (h₀ 1) he
    ((pb 1).symm ≪≫ isoTildeOfIsQuasicoherent
        ((DerivedCategory.homologyFunctor (Spec (X.presheaf.stalk e)).Modules 1).obj
          ((derivedPullback (X.fromSpecStalk e).toLRSHom.toShHom).obj E)) ≪≫
      (tilde.functor (X.presheaf.stalk e)).mapIso hF1) s g hs
  obtain ⟨ψ⟩ := E.nonempty_iso_singleFunctor_homologyFunctor_of_isZero 1 hE0
  exact ⟨ψ ≪≫ (DerivedCategory.singleFunctor X.Modules 1).mapIso φ⟩

end Global

end AlgebraicGeometry
