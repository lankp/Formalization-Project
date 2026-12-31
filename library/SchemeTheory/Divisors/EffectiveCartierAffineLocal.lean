/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierAffineLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Sheaf
public import SchemeTheory.Divisors.EffectiveCartier

/-!
# Effective Cartier divisors on affine opens

## Main definitions

* `DCAG.Divisors.kernelIdealSheaf`: the ideal sheaf of a closed subscheme as a submodule of the
  structure sheaf.
* `DCAG.Divisors.kernelIdealSheafIso`: it is the kernel `DCAG.ClosedImmersion.idealSheaf`.

## Main results

* `DCAG.Divisors.ker_app_eq_span_res`: a nonzerodivisor that generates the ideal over an affine
  open generates it over each smaller open.
* `DCAG.Divisors.isEffectiveCartierDivisor_iff_affineLocal`: a closed subscheme is an effective
  Cartier divisor if and only if a nonzerodivisor generates its ideal on an affine open around each
  point of its support.

## References

* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk)

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-! ### The ideal sheaf, sectionwise -/

/-- The structure-sheaf map `𝒪_X ⟶ i_* 𝒪_Z` of the closed subscheme cut out by `I`, as a
morphism of sheaves of `𝒪_X`-modules. -/
def structureSheafHomOfIdealSheafData :=
  SheafOfModules.unitToPushforwardObjUnit
    (structureSheafHom I.subschemeι.toLRSHom.toShHom)

/-- Over an open `V` its sections are the kernel of `𝒪_X(V) ⟶ 𝒪_Z(i⁻¹V)`, as a submodule of
`𝒪_X(V)`. -/
def kernelIdealSheaf : SheafOfModules.{u} (structureSheafRing X.toRingedSpace) :=
  SheafOfModules.kerObj (structureSheafHomOfIdealSheafData I)

/-- The sectionwise ideal sheaf is the categorical kernel `DCAG.ClosedImmersion.idealSheaf
I.subschemeι.toLRSHom.toShHom`. -/
def kernelIdealSheafIso :
    DCAG.ClosedImmersion.idealSheaf I.subschemeι.toLRSHom.toShHom ≅ kernelIdealSheaf I :=
  IsLimit.conePointUniqueUpToIso
    (kernelIsKernel (structureSheafHomOfIdealSheafData I))
    (SheafOfModules.kerIsLimit (structureSheafHomOfIdealSheafData I))

/-- The section of the structure sheaf underlying a section of the sectionwise ideal sheaf. -/
def kernelSection {V : X.Opens} (z : (kernelIdealSheaf I).val.obj (op V)) : Γ(X, V) := z.1

/-- The underlying section of a section of the sectionwise ideal sheaf is killed by `i.app`. -/
theorem kernelSection_mem {V : X.Opens} (z : (kernelIdealSheaf I).val.obj (op V)) :
    kernelSection I z ∈ RingHom.ker (I.subschemeι.app V).hom := z.2

/-- A section of the sectionwise ideal sheaf is determined by its underlying section. -/
theorem kernelSection_injective {V : X.Opens} :
    Function.Injective (kernelSection I (V := V)) := fun _ _ h ↦ Subtype.ext h

/-- A section of the structure sheaf killed by `i.app` is a section of the sectionwise ideal
sheaf. -/
def mkKernelSection {V : X.Opens} (s : Γ(X, V))
    (hs : s ∈ RingHom.ker (I.subschemeι.app V).hom) :
    (kernelIdealSheaf I).val.obj (op V) := ⟨s, hs⟩

/-- The underlying section of `mkKernelSection I s hs` is `s`. -/
@[simp]
theorem kernelSection_mkKernelSection {V : X.Opens} (s : Γ(X, V))
    (hs : s ∈ RingHom.ker (I.subschemeι.app V).hom) :
    kernelSection I (mkKernelSection I s hs) = s := rfl

/-! ### The ideal on the rings of sections -/

/-- Restriction carries a section of the ideal sheaf to a section of the ideal sheaf. -/
theorem mem_ker_app_res {V W : X.Opens} (h : W ≤ V) {s : Γ(X, V)}
    (hs : s ∈ RingHom.ker (I.subschemeι.app V).hom) :
    (X.presheaf.map (homOfLE h).op).hom s ∈ RingHom.ker (I.subschemeι.app W).hom := by
  have hnat := I.subschemeι.naturality (U := W) (U' := V) (homOfLE h).op
  have h2 := congrArg (fun φ : Γ(X, V) ⟶ _ ↦ φ.hom s) hnat
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  rw [RingHom.mem_ker] at hs ⊢
  rw [h2, hs, map_zero]

/-- A nonzerodivisor on an affine open has nonzerodivisor germs. -/
theorem germ_mem_nonZeroDivisors {U : X.Opens} (hU : IsAffineOpen U) {f : Γ(X, U)}
    (hf : IsRegular f) (y : X) (hy : y ∈ U) :
    (X.presheaf.germ U y hy).hom f ∈ nonZeroDivisors (X.presheaf.stalk y) := by
  let _ := X.presheaf.algebra_section_stalk (⟨y, hy⟩ : U)
  have _ := hU.isLocalization_stalk (⟨y, hy⟩ : U)
  have hg : (algebraMap Γ(X, U) (X.presheaf.stalk y)) f
      = (X.presheaf.germ U y hy).hom f := rfl
  rw [← hg]
  exact IsLocalization.map_nonZeroDivisors_le
    (hU.primeIdealOf (⟨y, hy⟩ : U)).asIdeal.primeCompl (X.presheaf.stalk y)
    ⟨f, isRegular_iff_mem_nonZeroDivisors.mp hf, rfl⟩

/-- Multiplication by a nonzerodivisor on an affine open is injective on every smaller open. -/
theorem injective_mul_res {U : X.Opens} (hU : IsAffineOpen U) {f : Γ(X, U)}
    (hf : IsRegular f) (V : X.Opens) (hVU : V ≤ U) :
    Function.Injective
      (fun c : Γ(X, V) ↦ c * (X.presheaf.map (homOfLE hVU).op).hom f) := by
  intro c c' hc
  refine TopCat.Presheaf.section_ext X.sheaf V c c' fun y hy ↦ ?_
  have hreg := germ_mem_nonZeroDivisors hU hf y (hVU hy)
  have hgerm : (X.presheaf.germ V y hy).hom ((X.presheaf.map (homOfLE hVU).op).hom f)
      = (X.presheaf.germ U y (hVU hy)).hom f :=
    X.presheaf.germ_res_apply (homOfLE hVU) y hy f
  have h2 := congrArg (fun z ↦ (X.presheaf.germ V y hy).hom z) hc
  simp only [map_mul, hgerm] at h2
  exact (mul_cancel_right_mem_nonZeroDivisors hreg).mp h2

/-- On a basic open of an affine open, a principal ideal sheaf is generated by the restriction
of its generator. -/
theorem ker_app_basicOpen_eq_span {U : X.affineOpens} {f : Γ(X, U.1)}
    (hgen : I.ideal U = Ideal.span {f}) (g : Γ(X, U.1)) :
    RingHom.ker (I.subschemeι.app (X.basicOpen g)).hom
      = Ideal.span {(X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom f} := by
  have h1 := I.ker_subschemeι_app (X.affineBasicOpen g)
  have h2 := I.map_ideal (X.affineBasicOpen_le g)
  rw [hgen, Ideal.map_span, Set.image_singleton] at h2
  exact h1.trans h2.symm

/-- Restricting a section to `V` and then to `W ≤ V` restricts it to `W`. -/
private theorem map_res_res {U V W : X.Opens} (hVU : V ≤ U) (hWV : W ≤ V) (s : Γ(X, U)) :
    (X.presheaf.map (homOfLE hWV).op).hom ((X.presheaf.map (homOfLE hVU).op).hom s) =
      (X.presheaf.map (homOfLE (hWV.trans hVU)).op).hom s :=
  (ConcreteCategory.congr_hom
    (X.presheaf.map_comp (homOfLE hVU).op (homOfLE hWV).op) s).symm

/-- A section that is locally a multiple of a nonzerodivisor `f` on an affine open is a multiple of
`f`. -/
private theorem exists_eq_res_mul_of_forall_exists {U : X.Opens} (hU : IsAffineOpen U)
    {f : Γ(X, U)} (hf : IsRegular f) {V : X.Opens} (hVU : V ≤ U) (s : Γ(X, V)) {ι : Type u}
    (W : ι → X.Opens) (hW : ∀ i, W i ≤ V) (hcover : V ≤ iSup W)
    (h : ∀ i, ∃ c : Γ(X, W i), (X.presheaf.map (homOfLE (hW i)).op).hom s =
      (X.presheaf.map (homOfLE ((hW i).trans hVU)).op).hom f * c) :
    ∃ c, s = (X.presheaf.map (homOfLE hVU).op).hom f * c := by
  choose c hc using h
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W c := fun i j ↦ by
    have hr (k) (hk : W i ⊓ W j ≤ W k) :
        (X.presheaf.map (homOfLE hk).op).hom (c k) *
          (X.presheaf.map (homOfLE (hk.trans ((hW k).trans hVU))).op).hom f =
        (X.presheaf.map (homOfLE (hk.trans (hW k))).op).hom s := by
      rw [← map_res_res (hW k) hk, hc k, map_mul, map_res_res, mul_comm]
    exact injective_mul_res hU hf _ (inf_le_left.trans ((hW i).trans hVU))
      ((hr i inf_le_left).trans (hr j inf_le_right).symm)
  obtain ⟨d, hd, -⟩ :=
    X.sheaf.existsUnique_gluing' W V (fun i ↦ homOfLE (hW i)) hcover c hcompat
  refine ⟨d, X.sheaf.eq_of_locally_eq' W V (fun i ↦ homOfLE (hW i)) hcover _ _ fun i ↦
    (hc i).trans ?_⟩
  refine .trans ?_ (map_mul (X.presheaf.map (homOfLE (hW i)).op).hom _ _).symm
  exact congrArg₂ (· * ·) (map_res_res hVU (hW i) f).symm (hd i).symm

/-- If `I(U) = (f)` with `f` a nonzerodivisor then `I(V) = (f|_V)` for every open `V ≤ U`, affine or
not. -/
theorem ker_app_eq_span_res {U : X.Opens} (hU : IsAffineOpen U) {f : Γ(X, U)}
    (hf : IsRegular f) (hgen : I.ideal ⟨U, hU⟩ = Ideal.span {f})
    (V : X.Opens) (hVU : V ≤ U) :
    RingHom.ker (I.subschemeι.app V).hom
      = Ideal.span {(X.presheaf.map (homOfLE hVU).op).hom f} := by
  refine le_antisymm (fun s hs ↦ Ideal.mem_span_singleton.mpr ?_) ?_
  · choose g hgle hgmem using fun y : V ↦ hU.exists_basicOpen_le y (hVU y.2)
    refine exists_eq_res_mul_of_forall_exists hU hf hVU s (fun y ↦ X.basicOpen (g y)) hgle
      (fun y hy ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hgmem ⟨y, hy⟩⟩) fun y ↦ ?_
    have hmem := mem_ker_app_res I (hgle y) hs
    rw [ker_app_basicOpen_eq_span I hgen (g y)] at hmem
    exact Ideal.mem_span_singleton.mp hmem
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine mem_ker_app_res I hVU ?_
    rw [I.ker_subschemeι_app ⟨U, hU⟩, hgen]
    exact Ideal.mem_span_singleton_self f

/-! ### Trivializing the ideal sheaf over an affine open -/

/-- A nonzerodivisor generating the ideal trivializes the ideal sheaf: multiplication by the
restriction of `f` is a bijection from `𝒪_X(V)` to the sections of the sectionwise ideal sheaf over
every open `V ≤ U`. -/
theorem bijective_smul_mkKernelSection {U : X.Opens} (hU : IsAffineOpen U) {f : Γ(X, U)}
    (hf : IsRegular f) (hgen : I.ideal ⟨U, hU⟩ = Ideal.span {f})
    (hfU : f ∈ RingHom.ker (I.subschemeι.app U).hom)
    (V : X.Opens) (hVU : V ≤ U) :
    Function.Bijective (fun c : Γ(X, V) ↦
      c • ((kernelIdealSheaf I).val.map (homOfLE hVU).op).hom (mkKernelSection I f hfU)) := by
  refine ⟨fun c c' hcc ↦ ?_, fun z ↦ ?_⟩
  · exact injective_mul_res hU hf V hVU (congrArg (kernelSection I) hcc)
  · have hz := kernelSection_mem I z
    rw [ker_app_eq_span_res I hU hf hgen V hVU] at hz
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨c, kernelSection_injective I ((mul_comm _ _).trans hc.symm)⟩

/-- The sectionwise ideal sheaf is trivial over an affine open on which the ideal is generated
by a nonzerodivisor. -/
def kernelIdealSheafOverIsoUnit {U : X.Opens} (hU : IsAffineOpen U) {f : Γ(X, U)}
    (hf : IsRegular f) (hgen : I.ideal ⟨U, hU⟩ = Ideal.span {f})
    (hfU : f ∈ RingHom.ker (I.subschemeι.app U).hom) :
    (kernelIdealSheaf I).over U
      ≅ SheafOfModules.unit ((structureSheafRing X.toRingedSpace).over U) :=
  DCAG.SheafOfModules.isoUnitOver (kernelIdealSheaf I) U (mkKernelSection I f hfU)
    (bijective_smul_mkKernelSection I hU hf hgen hfU)

/-- The ideal sheaf itself — the categorical kernel — is trivial over such an affine open. -/
def idealSheafOverIsoUnit {U : X.Opens} (hU : IsAffineOpen U) {f : Γ(X, U)}
    (hf : IsRegular f) (hgen : I.ideal ⟨U, hU⟩ = Ideal.span {f})
    (hfU : f ∈ RingHom.ker (I.subschemeι.app U).hom) :
    (DCAG.ClosedImmersion.idealSheaf I.subschemeι.toLRSHom.toShHom).over U
      ≅ SheafOfModules.unit ((structureSheafRing X.toRingedSpace).over U) :=
  (SheafOfModules.overFunctor (structureSheafRing X.toRingedSpace) U).mapIso
      (kernelIdealSheafIso I) ≪≫
    kernelIdealSheafOverIsoUnit I hU hf hgen hfU

/-- A generator of the ideal on an affine open is killed by `i.app`. -/
theorem mem_ker_app_of_ideal_eq_span {U : X.Opens} (hU : IsAffineOpen U) {f : Γ(X, U)}
    (hgen : I.ideal ⟨U, hU⟩ = Ideal.span {f}) :
    f ∈ RingHom.ker (I.subschemeι.app U).hom := by
  rw [I.ker_subschemeι_app ⟨U, hU⟩, hgen]
  exact Ideal.mem_span_singleton_self f

/-- Around a point off the support, the ideal is the unit ideal on a basic open. -/
theorem exists_basicOpen_ideal_eq_top (U : X.affineOpens) (x : X) (hxU : x ∈ U.1)
    (hxI : x ∉ I.supportSet) :
    ∃ g : Γ(X, U.1), x ∈ X.basicOpen g ∧ I.ideal (X.affineBasicOpen g) = ⊤ := by
  have hz : x ∉ X.zeroLocus (U := U.1) (I.ideal U) := fun hzero ↦
    hxI ((I.mem_supportSet_iff_of_mem hxU).2 hzero)
  simp only [Scheme.mem_zeroLocus_iff, SetLike.mem_coe] at hz
  obtain ⟨g, hg⟩ := not_forall.mp hz
  obtain ⟨hgj, hgb⟩ := not_imp.mp hg
  have hxg : x ∈ X.basicOpen g := by simpa using hgb
  have hWU : X.affineBasicOpen g ≤ U := X.affineBasicOpen_le g
  let rho : Γ(X, U.1) →+* Γ(X, (X.affineBasicOpen g).1) :=
    (X.presheaf.map (homOfLE hWU).op).hom
  let _ : Algebra Γ(X, U.1) Γ(X, (X.affineBasicOpen g).1) := rho.toAlgebra
  have _ : IsLocalization.Away g Γ(X, (X.affineBasicOpen g).1) :=
    U.2.isLocalization_of_eq_basicOpen g (homOfLE hWU) rfl
  have hunit : IsUnit (rho g) := IsLocalization.Away.algebraMap_isUnit g
  refine ⟨g, hxg, ?_⟩
  calc I.ideal (X.affineBasicOpen g) = Ideal.map rho (I.ideal U) := (I.map_ideal hWU).symm
    _ = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem rho hgj) hunit

/-- Around a point off the support, the ideal is generated on an affine open by `1`. -/
theorem exists_affineOpen_ideal_eq_span_of_notMem_support (x : X) (hx : x ∉ I.supportSet) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
      ∃ f : Γ(X, U), IsRegular f ∧ I.ideal ⟨U, hU⟩ = Ideal.span {f} := by
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨g, hxg, htop⟩ := exists_basicOpen_ideal_eq_top I ⟨V, hV⟩ x hxV hx
  refine ⟨(X.affineBasicOpen (U := ⟨V, hV⟩) g).1, (X.affineBasicOpen (U := ⟨V, hV⟩) g).2,
    hxg, 1, isRegular_one, ?_⟩
  exact htop.trans Ideal.span_singleton_one.symm

/-- The ideal of an effective Cartier divisor is, around every point, generated on an affine
open by a nonzerodivisor. -/
theorem exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor
    (h : IsEffectiveCartierDivisor I) (x : X) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
      ∃ f : Γ(X, U), IsRegular f ∧ I.ideal ⟨U, hU⟩ = Ideal.span {f} := by
  have hlocal : ∀ z : X.toRingedSpace.carrier,
      IsLocalRing (ringStalk X.toRingedSpace z) := fun z ↦ X.isLocalRing z
  have hinv : DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property
      (DCAG.ClosedImmersion.idealSheaf I.subschemeι.toLRSHom.toShHom) := h
  have hinv' : DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property (kernelIdealSheaf I) :=
    DCAG.SheafOfModules.isInvertible_of_iso _ _ (kernelIdealSheafIso I)
  obtain ⟨W, hxW, a, ha⟩ :=
    DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible
      (X := X.toRingedSpace) (kernelIdealSheaf I) x
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
  have hbij := ha U hUW
  set aU := ((kernelIdealSheaf I).val.map (homOfLE hUW).op).hom a with haU
  refine ⟨U, hU, hxU, kernelSection I aU, ?_, ?_⟩
  · have hinj : ∀ y : Γ(X, U), y * kernelSection I aU = 0 → y = 0 :=
      fun y hy ↦ hbij.1 (kernelSection_injective I
        (hy.trans (zero_mul _).symm))
    exact isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff.mpr
      ⟨fun y hy ↦ hinj y ((mul_comm _ _).trans hy), hinj⟩)
  · rw [← I.ker_subschemeι_app ⟨U, hU⟩]
    refine le_antisymm (fun t ht ↦ ?_) ?_
    · obtain ⟨c, hcs⟩ := hbij.2 (mkKernelSection I t ht)
      exact Ideal.mem_span_singleton'.mpr ⟨c, congrArg (kernelSection I) hcs⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact kernelSection_mem I aU

/-! ### The chart -/

/-- The ideal of the pullback of `I` to an affine open `U`, on the whole of `U`, is the ideal of
`I` on `U`. -/
theorem ideal_comap_top_heq (U : X.affineOpens) :
    HEq ((I.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top U.1⟩) (I.ideal U) := by
  have hU : (⟨(Scheme.Hom.opensFunctor U.1.ι).obj ⊤,
      (isAffineOpen_top U.1).image_of_isOpenImmersion U.1.ι⟩ : X.affineOpens) = U :=
    Subtype.ext (Scheme.Opens.ι_image_top U.1)
  have h1 : HEq ((I.comap U.1.ι).ideal ⟨⊤, isAffineOpen_top U.1⟩)
      (I.ideal ⟨(Scheme.Hom.opensFunctor U.1.ι).obj ⊤,
        (isAffineOpen_top U.1).image_of_isOpenImmersion U.1.ι⟩) := by
    have h := I.ideal_comap_of_isOpenImmersion U.1.ι ⟨⊤, isAffineOpen_top U.1⟩
    rw [Scheme.Opens.ι_appIso] at h
    exact heq_of_eq h
  exact h1.trans (congr_arg_heq I.ideal hU)

/-- Let `U` be an affine open and `K` an ideal of `Γ(X, U)`. The functions on `U` that vanish on
`Spec (Γ(X, U) / K)` are the members of `K`. -/
private theorem ker_app_Spec_map_mk_comp_fromSpec {U : X.Opens} (hU : IsAffineOpen U)
    (K : Ideal Γ(X, U)) :
    RingHom.ker ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ hU.fromSpec).app U).hom =
      K := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk K)
  have h : ∃ i : CommRingCat.of (Γ(X, U) ⧸ K) ⟶ Γ(Spec (.of (Γ(X, U) ⧸ K)),
      (Spec.map q ≫ hU.fromSpec) ⁻¹ᵁ U), IsIso i ∧ (Spec.map q ≫ hU.fromSpec).app U = q ≫ i := by
    let j : op (⊤ : (Spec (.of (Γ(X, U) ⧸ K))).Opens) ⟶
        op ((Spec.map q ≫ hU.fromSpec) ⁻¹ᵁ U) :=
      ((TopologicalSpace.Opens.map (Spec.map q).base).map (eqToHom hU.fromSpec_preimage_self)).op
    have : IsIso j := inferInstanceAs (IsIso (((TopologicalSpace.Opens.map (Spec.map q).base).map
      (eqToHom hU.fromSpec_preimage_self)).op))
    refine ⟨(Scheme.ΓSpecIso _).inv ≫ (Spec _).presheaf.map j, inferInstance, ?_⟩
    rw [Scheme.Hom.comp_app, hU.fromSpec_app_self, Category.assoc, Scheme.Hom.naturality]
    exact (Scheme.ΓSpecIso_inv_naturality_assoc q _).symm
  obtain ⟨i, hi, h⟩ := h
  rw [h, CommRingCat.hom_comp,
    RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso i).injective,
    CommRingCat.hom_ofHom, Ideal.mk_ker]

/-- If the intersection of the closed subscheme with an affine open `U` is, compatibly with the
closed immersion, `Spec (Γ(X, U) / K)`, then `I(U) = K`. -/
theorem ideal_eq_quotient_of_chart (U : X.Opens) (hU : IsAffineOpen U) (K : Ideal Γ(X, U))
    (e : pullback I.subschemeι U.ι ≅ Spec (.of (Γ(X, U) ⧸ K)))
    (he : pullback.snd I.subschemeι U.ι ≫ hU.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K))) :
    I.ideal ⟨U, hU⟩ = K := by
  have h : (e.inv ≫ pullback.fst I.subschemeι U.ι) ≫ I.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ hU.fromSpec := by
    rw [Category.assoc, pullback.condition, Iso.inv_comp_eq, ← Category.assoc e.hom, ← he,
      Category.assoc, ← hU.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
  have hiso : IsIso ((e.inv ≫ pullback.fst I.subschemeι U.ι).app (I.subschemeι ⁻¹ᵁ U)) := by
    refine Scheme.Hom.isIso_app _ _ ?_
    rw [Scheme.Hom.opensRange_comp_of_isIso]
    exact (congrArg (I.subschemeι ⁻¹ᵁ ·) U.opensRange_ι).symm.le.trans
      (Scheme.Hom.opensRange_pullbackFst U.ι I.subschemeι).symm.le
  rw [← I.ker_subschemeι_app ⟨U, hU⟩,
    ← RingHom.ker_comp_of_injective (I.subschemeι.app U).hom (ConcreteCategory.bijective_of_isIso
      ((e.inv ≫ pullback.fst I.subschemeι U.ι).app (I.subschemeι ⁻¹ᵁ U))).injective]
  exact (congrArg (fun g : Spec (.of (Γ(X, U) ⧸ K)) ⟶ X ↦ RingHom.ker (g.app U).hom) h).trans
    (ker_app_Spec_map_mk_comp_fromSpec hU K)

/-- If `I(U) = (f)` on an affine open `U`, then the intersection of the closed subscheme with `U`
is, compatibly with the closed immersion, `Spec (Γ(X, U) / (f))`. -/
theorem exists_quotient_chart_of_ideal_span (U : X.Opens) (hU : IsAffineOpen U) (f : Γ(X, U))
    (hgen : I.ideal ⟨U, hU⟩ = Ideal.span {f}) :
    ∃ e : pullback I.subschemeι U.ι ≅ Spec (.of (Γ(X, U) ⧸ Ideal.span {f})),
      pullback.snd I.subschemeι U.ι ≫ hU.isoSpec.hom =
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) := by
  let g := pullback.snd I.subschemeι U.ι ≫ hU.isoSpec.hom
  have hg : IsClosedImmersion g := by dsimp [g]; infer_instance
  obtain ⟨K, e0, he0⟩ := (IsClosedImmersion.Spec_iff (f := g)).mp hg
  have hKS : K = Ideal.span {f} :=
    (ideal_eq_quotient_of_chart I U hU K e0 he0).symm.trans hgen
  let qEquiv : (Γ(X, U) ⧸ K) ≃+* (Γ(X, U) ⧸ Ideal.span {f}) :=
    (Ideal.quotientEquivAlgOfEq ℤ hKS).toRingEquiv
  let qIso : CommRingCat.of (Γ(X, U) ⧸ K) ≅ CommRingCat.of (Γ(X, U) ⧸ Ideal.span {f}) :=
    qEquiv.toCommRingCatIso
  have hquot : CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})) ≫ qIso.inv =
      CommRingCat.ofHom (Ideal.Quotient.mk K) := by
    apply CommRingCat.hom_ext
    ext a
    apply qEquiv.injective
    simp [qEquiv, qIso, Ideal.quotientEquivAlgOfEq_mk]
  refine ⟨e0 ≪≫ asIso (Spec.map qIso.inv), ?_⟩
  change g = (e0.hom ≫ Spec.map qIso.inv) ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))
  rw [Category.assoc, ← Spec.map_comp, hquot]
  exact he0

/-! ### The characterization -/

/-- A sheaf of ideals that is generated by a nonzerodivisor on an affine open around every
point of the scheme cuts out an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_of_forall_exists_affineOpen
    (h : ∀ x : X, ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
      ∃ f : Γ(X, U), IsRegular f ∧ I.ideal ⟨U, hU⟩ = Ideal.span {f}) :
    IsEffectiveCartierDivisor I := by
  classical
  choose U hU hxU f hf hgen using h
  refine DCAG.SheafOfModules.isInvertible_of_coversTop_nonempty_iso_unit
    X.presheaf (structureSheafRing X.toRingedSpace).property _ (X := U) ?_ ?_
  · refine (Opens.coversTop_iff (X : Type u) U).2 (TopologicalSpace.IsOpenCover.mk ?_)
    exact eq_top_iff.2 fun z _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨z, hxU z⟩
  · exact fun x ↦ ⟨idealSheafOverIsoUnit I (hU x) (hf x) (hgen x)
      (mem_ker_app_of_ideal_eq_span I (hU x) (hgen x))⟩

/-- A closed subscheme is an effective Cartier divisor if and only if it is locally, on affine
neighbourhoods of its support, the zero scheme of a nonzerodivisor. -/
@[stacks 01WS]
theorem isEffectiveCartierDivisor_iff_affineLocal :
    IsEffectiveCartierDivisor I ↔
      ∀ x ∈ I.supportSet,
        ∃ (U : X.Opens) (hU : IsAffineOpen U),
          x ∈ (U : Set X) ∧
            ∃ f : Γ(X, U), IsRegular f ∧
              ∃ e : pullback I.subschemeι U.ι ≅
                  Spec (.of (Γ(X, U) ⧸ Ideal.span {f})),
                pullback.snd I.subschemeι U.ι ≫ hU.isoSpec.hom =
                  e.hom ≫ Spec.map
                    (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f}))) := by
  classical
  refine ⟨fun hC x _ ↦ ?_, fun hlocal ↦ ?_⟩
  · obtain ⟨U, hU, hxU, f, hf, hgen⟩ :=
      exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor I hC x
    obtain ⟨e, he⟩ := exists_quotient_chart_of_ideal_span I U hU f hgen
    exact ⟨U, hU, hxU, f, hf, e, he⟩
  · refine isEffectiveCartierDivisor_of_forall_exists_affineOpen I fun x ↦ ?_
    by_cases hx : x ∈ I.supportSet
    · obtain ⟨U, hU, hxU, f, hf, e, he⟩ := hlocal x hx
      exact ⟨U, hU, hxU, f, hf, ideal_eq_quotient_of_chart I U hU _ e he⟩
    · exact exists_affineOpen_ideal_eq_span_of_notMem_support I x hx

end DCAG.Divisors

end
