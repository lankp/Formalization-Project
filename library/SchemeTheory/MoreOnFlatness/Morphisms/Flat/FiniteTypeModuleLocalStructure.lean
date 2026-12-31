/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/FiniteTypeModuleLocalStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Preliminaries.SheavesOfModules.FiniteType
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Modules of finite type on closed subschemes of finite presentation

Let $f : X → S$ be a morphism of finite type of affine schemes, let $F$ be a quasi-coherent module
of finite type on $X$ and let $s$ be a point of $S$. Then $F$ is the direct image of a module on a
closed subscheme $Z$ of finite presentation, whose fibre over $s$ is the support of $F$ on the fibre
$X_s$.

## Main results

* `AlgebraicGeometry.exists_finitePresentation_closedSubscheme_fiber_eq_supp`

## References

* [Stacks Project, Tag 057Q](https://stacks.math.columbia.edu/tag/057Q)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace AlgebraicGeometry

/-- Every ideal of `R` has a finitely generated subideal with the same extension to a Noetherian
ring `S`. -/
private theorem exists_span_le_map_eq {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing S] (φ : R →+* S) (I : Ideal R) :
    ∃ t : Finset R, Ideal.span (t : Set R) ≤ I ∧
      Ideal.map φ (Ideal.span (t : Set R)) = Ideal.map φ I := by
  classical
  obtain ⟨t', ht', h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (Ideal.fg_of_isNoetherianRing (Ideal.span (φ '' I)))
  obtain ⟨t, htI, rfl⟩ := Finset.subset_set_image_iff.mp ht'
  exact ⟨t, Ideal.span_le.mpr htI, by rw [Ideal.map_span, ← Finset.coe_image]; exact h.symm⟩

/-- Two ideals of `B` with the same extension to `κ(p) ⊗[A] B` lie in the same primes of `B` over
`p`. -/
private theorem le_iff_of_map_includeRight_eq {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (p : PrimeSpectrum A) (I J : Ideal B)
    (h : I.map (Algebra.TensorProduct.includeRight
          (R := A) (A := p.asIdeal.ResidueField) (B := B)).toRingHom =
        J.map (Algebra.TensorProduct.includeRight
          (R := A) (A := p.asIdeal.ResidueField) (B := B)).toRingHom)
    (q : PrimeSpectrum B) (hq : PrimeSpectrum.comap (algebraMap A B) q = p) :
    I ≤ q.asIdeal ↔ J ≤ q.asIdeal := by
  have hQ : ((PrimeSpectrum.preimageEquivFiber A B p ⟨q, hq⟩).asIdeal).comap
      (Algebra.TensorProduct.includeRight
        (R := A) (A := p.asIdeal.ResidueField) (B := B)).toRingHom = q.asIdeal :=
    congrArg (fun r : (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p}) => r.1.asIdeal)
      ((PrimeSpectrum.preimageEquivFiber A B p).left_inv ⟨q, hq⟩)
  rw [← hQ, ← Ideal.map_le_iff_le_comap, ← Ideal.map_le_iff_le_comap, h]

variable {X : Scheme.{u}}

/-- A point of an affine scheme lies in the vanishing locus of an ideal if and only if the ideal
lies in its prime. -/
private theorem mem_zeroLocus_top_iff [IsAffine X] (I : Ideal Γ(X, ⊤)) (x : X) :
    x ∈ X.zeroLocus (U := ⊤) (I : Set Γ(X, ⊤)) ↔
      I ≤ ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal := by
  have h := (isAffineOpen_top X).fromSpec_primeIdealOf ⟨x, trivial⟩
  have h' := (isAffineOpen_top X).fromSpec_preimage_zeroLocus (I : Set Γ(X, ⊤))
  exact (Iff.of_eq (congrArg (· ∈ X.zeroLocus (U := ⊤) (I : Set Γ(X, ⊤))) h.symm)).trans
    ((Set.ext_iff.mp h' _).trans (PrimeSpectrum.mem_zeroLocus _ _))

/-- The points of the closed subscheme of an ideal are the primes containing the ideal. -/
private theorem mem_range_subschemeι_ofIdealTop_iff [IsAffine X] (J : Ideal Γ(X, ⊤)) (x : X) :
    x ∈ Set.range (Scheme.IdealSheafData.ofIdealTop J).subschemeι ↔
      J ≤ ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal := by
  rw [Scheme.IdealSheafData.range_subschemeι,
    Scheme.IdealSheafData.coe_support_ofIdealTop]
  exact mem_zeroLocus_top_iff J x

/-- The support of a quasi-coherent module of finite type on an affine scheme is the vanishing locus
of the annihilator of the global sections. -/
private theorem mem_supp_iff_annihilator_le [IsAffine X] (F : X.Modules) [F.IsQuasicoherent]
    [F.IsFiniteType] (x : X) :
    x ∈ SheafOfModules.supp F ↔
      Module.annihilator Γ(X, ⊤) Γ(F, ⊤) ≤
        ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal := by
  have : Module.Finite Γ(X, ⊤) Γ(F, ⊤) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
  rw [← Scheme.Modules.mem_support_sections_iff_mem_supp F ⟨⊤, isAffineOpen_top X⟩ x trivial]
  exact Module.mem_support_iff_of_finite

/-- The prime of a point lies over the prime of its image. -/
private theorem comap_primeIdealOf_appTop {S : Scheme.{u}} (f : X ⟶ S) [IsAffine X] [IsAffine S]
    (x : X) :
    PrimeSpectrum.comap (f.appTop).hom ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩) =
      (isAffineOpen_top S).primeIdealOf ⟨f x, trivial⟩ := by
  have hle : (⊤ : X.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens) := le_rfl
  have h := IsAffineOpen.comap_primeIdealOf_appLE (f := f) (x := x) (⊤ : S.Opens)
    (isAffineOpen_top S) (⊤ : X.Opens) (isAffineOpen_top X) hle trivial
  rwa [show f.appLE (⊤ : S.Opens) (⊤ : X.Opens) hle = f.appTop from
    Scheme.Hom.appLE_eq_app (f := f) (U := (⊤ : S.Opens))] at h

/-- An ideal that annihilates the global sections of a quasi-coherent module annihilates its
sections over a basic open. -/
private theorem smul_eq_zero_of_mem_map_basicOpen [IsAffine X] (F : X.Modules)
    [F.IsQuasicoherent] (J : Ideal Γ(X, ⊤))
    (hJ : J ≤ Module.annihilator Γ(X, ⊤) Γ(F, ⊤)) (g : Γ(X, ⊤))
    (b : Γ(X, X.basicOpen g))
    (hb : b ∈ J.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom)
    (y : Γ(F, X.basicOpen g)) : b • y = 0 := by
  classical
  have hVU : X.basicOpen g ≤ (⊤ : X.Opens) := le_top
  let _ := algebraOfLE X hVU
  let _ := moduleOfLE F hVU
  let _ := isScalarTowerOfLE F hVU
  have hloc : IsLocalizedModule.Away g (restrictₗ F hVU) :=
    isLocalizedModule_restrictₗ F (isAffineOpen_top X) g rfl hVU
  have hlocr : IsLocalization.Away g Γ(X, X.basicOpen g) :=
    (isAffineOpen_top X).isLocalization_basicOpen g
  refine Module.mem_annihilator.mp (Ideal.map_le_iff_le_comap.mpr ?_ hb) y
  intro j hj
  rw [Ideal.mem_comap, Module.mem_annihilator]
  intro z
  obtain ⟨⟨m, u⟩, hu⟩ := IsLocalizedModule.surj (Submonoid.powers g) (restrictₗ F hVU) z
  have hw : (u : Γ(X, ⊤)) • (j • z) = 0 := by
    rw [smul_comm, show (u : Γ(X, ⊤)) • z = restrictₗ F hVU m from hu,
      ← map_smul, Module.mem_annihilator.mp (hJ hj) m, map_zero]
  have hjz : j • z = (0 : Γ(F, X.basicOpen g)) :=
    (IsUnit.smul_eq_zero (IsLocalization.map_units Γ(X, X.basicOpen g) u)).mp
      (by rwa [IsScalarTower.algebraMap_smul])
  change (algebraMap Γ(X, ⊤) Γ(X, X.basicOpen g)) j • z = 0
  rwa [IsScalarTower.algebraMap_smul]

/-- Let `J` annihilate the global sections of a quasi-coherent module. Then the functions that
vanish on the closed subscheme of `J` annihilate the sections of the module. -/
private theorem smul_eq_zero_of_app_eq_zero [IsAffine X] (F : X.Modules) [F.IsQuasicoherent]
    (J : Ideal Γ(X, ⊤)) (hJ : J ≤ Module.annihilator Γ(X, ⊤) Γ(F, ⊤)) (U : X.Opens)
    (a : Γ(X, U))
    (ha : ((Scheme.IdealSheafData.ofIdealTop J).subschemeι.app U).hom a = 0)
    (m : Γ(F, U)) : a • m = 0 := by
  classical
  set K : X.IdealSheafData := Scheme.IdealSheafData.ofIdealTop J with hK
  refine TopCat.Presheaf.section_ext
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) U (a • m) 0 ?_
  intro x hx
  obtain ⟨g, hgU, hxg⟩ := (isAffineOpen_top X).exists_basicOpen_le (⟨x, hx⟩ : U) trivial
  have hres : F.presheaf.map (homOfLE hgU).op (a • m) = 0 := by
    have hVaff : IsAffineOpen (X.basicOpen g) := (isAffineOpen_top X).basicOpen g
    have hnat : (K.subschemeι.app (X.basicOpen g)).hom
        (X.presheaf.map (homOfLE hgU).op a) = 0 := by
      have hsq := congrArg (fun φ : Γ(X, U) ⟶ _ => φ.hom a)
        (K.subschemeι.naturality (U' := U) (U := X.basicOpen g) (homOfLE hgU).op)
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hsq
      rwa [show (K.subschemeι.app U).hom a = 0 from ha, map_zero] at hsq
    have hmem : X.presheaf.map (homOfLE hgU).op a ∈
        J.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom := by
      have hker := K.ker_subschemeι_app ⟨X.basicOpen g, hVaff⟩
      rw [hK, Scheme.IdealSheafData.ofIdealTop_ideal] at hker
      exact hker ▸ hnat
    rw [F.map_smul (homOfLE hgU)]
    exact smul_eq_zero_of_mem_map_basicOpen F J hJ g _ hmem _
  rw [map_zero]
  change (TopCat.Presheaf.germ F.presheaf U x hx).hom (a • m) = 0
  rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hgU) x hxg (a • m), hres, map_zero]

/-- The image in `X` of the fibre of `Z` over `s` is the part of the image of `Z` over `s`. -/
private theorem range_comp_fiberι {Z S : Scheme.{u}} (i : Z ⟶ X) (f : X ⟶ S) (s : S) :
    Set.range (fun z : (i ≫ f).fiber s => i ((i ≫ f).fiberι s z)) =
      Set.range i ∩ f ⁻¹' {s} := by
  have h : Set.range (fun z : (i ≫ f).fiber s => i ((i ≫ f).fiberι s z)) =
      i '' ((i ≫ f) ⁻¹' {s}) := by
    exact (Set.range_comp i ((i ≫ f).fiberι s)).trans
      (congrArg (i '' ·) (Scheme.Hom.range_fiberι (i ≫ f) s))
  rw [h, Set.inter_comm]
  exact Set.image_preimage_eq_inter_range (f := i) (t := f ⁻¹' {s})

/-- The closed subscheme of a finitely generated ideal of an affine scheme is of finite
presentation. -/
private theorem finitePresentation_subschemeι_ofIdealTop_of_fg [IsAffine X] {J : Ideal Γ(X, ⊤)}
    (hJ : J.FG) : FinitePresentation (Scheme.IdealSheafData.ofIdealTop J).subschemeι := by
  set K : X.IdealSheafData := Scheme.IdealSheafData.ofIdealTop J with hK
  have : IsAffine K.subscheme := isAffine_of_isAffineHom K.subschemeι
  have hKideal : K.ideal ⟨⊤, isAffineOpen_top X⟩ = J := by
    rw [hK, Scheme.IdealSheafData.ofIdealTop_ideal]
    simp
  refine FinitePresentation.mk ?_ inferInstance inferInstance
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
  refine RingHom.FinitePresentation.of_surjective _
    (K.subschemeι_app_surjective ⟨⊤, isAffineOpen_top X⟩) ?_
  rw [show RingHom.ker (K.subschemeι.appTop).hom = J from
    (K.ker_subschemeι_app ⟨⊤, isAffineOpen_top X⟩).trans hKideal]
  exact hJ

/-- A quasi-coherent module of finite type on `X` is annihilated by a finitely generated ideal whose
vanishing locus over `s` is the support of the module over `s`. -/
private theorem exists_fg_le_annihilator_range_inter_eq {S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine X] [IsAffine S] [LocallyOfFiniteType f] (F : X.Modules) [F.IsFiniteType]
    [F.IsQuasicoherent] (s : S) :
    ∃ J : Ideal Γ(X, ⊤), J.FG ∧ J ≤ Module.annihilator Γ(X, ⊤) Γ(F, ⊤) ∧
      Set.range (Scheme.IdealSheafData.ofIdealTop J).subschemeι ∩ f ⁻¹' {s} =
        SheafOfModules.supp F ∩ f ⁻¹' {s} := by
  let _ : Algebra Γ(S, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  have : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) := RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f inferInstance)
  let p : PrimeSpectrum Γ(S, ⊤) := (isAffineOpen_top S).primeIdealOf ⟨s, trivial⟩
  have : Algebra.FiniteType p.asIdeal.ResidueField (p.asIdeal.Fiber Γ(X, ⊤)) :=
    Algebra.FiniteType.baseChange _
  have : IsNoetherianRing (p.asIdeal.Fiber Γ(X, ⊤)) :=
    Algebra.FiniteType.isNoetherianRing p.asIdeal.ResidueField _
  obtain ⟨t, htI, hmap⟩ := exists_span_le_map_eq (Algebra.TensorProduct.includeRight
    (R := Γ(S, ⊤)) (A := p.asIdeal.ResidueField) (B := Γ(X, ⊤))).toRingHom
    (Module.annihilator Γ(X, ⊤) Γ(F, ⊤))
  refine ⟨_, Submodule.fg_span t.finite_toSet, htI, Set.ext fun x ↦ and_congr_left ?_⟩
  rintro rfl
  rw [mem_range_subschemeι_ofIdealTop_iff, mem_supp_iff_annihilator_le]
  exact le_iff_of_map_includeRight_eq p _ _ hmap _ (comap_primeIdealOf_appTop f x)

/-- Let `f : X ⟶ S` be a morphism of finite type of affine schemes and let `F` be a quasi-coherent
module of finite type on `X`. For every point `s` of `S`, there are a closed immersion `i : Z ⟶ X`
of finite presentation and a quasi-coherent module `G` of finite type on `Z` with `i_* G ≅ F` such
that the fibre of `Z` over `s` is the support of `F` on the fibre of `X`. -/
@[stacks 057Q]
theorem exists_finitePresentation_closedSubscheme_fiber_eq_supp {S : Scheme.{u}} (f : X ⟶ S)
    [IsAffine X] [IsAffine S] [LocallyOfFiniteType f] [QuasiCompact f] (F : X.Modules)
    [F.IsFiniteType] [F.IsQuasicoherent] (s : S) :
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (G : Z.Modules)
      (_ : (Scheme.Modules.pushforward i).obj G ≅ F),
      IsClosedImmersion i ∧ FinitePresentation i ∧ G.IsQuasicoherent ∧ G.IsFiniteType ∧
        Set.range (fun z : (i ≫ f).fiber s => i ((i ≫ f).fiberι s z)) =
          f.fiberι s '' SheafOfModules.supp ((Scheme.Modules.pullback (f.fiberι s)).obj F) := by
  obtain ⟨J, hJ, hJF, hJs⟩ := exists_fg_le_annihilator_range_inter_eq f F s
  let K : X.IdealSheafData := .ofIdealTop J
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction K.subschemeι).unit.app F) :=
    DCAG.ClosedImmersion.isIso_unit_app_of_smul_eq_zero K.subschemeι F
      (smul_eq_zero_of_app_eq_zero F J hJF)
  refine ⟨K.subscheme, K.subschemeι, (Scheme.Modules.pullback K.subschemeι).obj F,
    (asIso ((Scheme.Modules.pullbackPushforwardAdjunction K.subschemeι).unit.app F)).symm,
    inferInstance, finitePresentation_subschemeι_ofIdealTop_of_fg hJ, inferInstance,
    SheafOfModules.pullback_isFiniteType K.subschemeι.toLRSHom.toShHom F, ?_⟩
  rw [range_comp_fiberι, DCAG.Modules.supp_pullback (f.fiberι s) F,
    Set.image_preimage_eq_inter_range, Scheme.Hom.range_fiberι, hJs]

end AlgebraicGeometry

end
