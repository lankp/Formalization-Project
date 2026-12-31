/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/FibreCriterion/FibreCohomologyVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.MoreOnAlgebra.Homology.ProjectiveDimension.Criteria
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# Splitting where a cohomology module of the derived fibre vanishes

Let `K` be a pseudo-coherent object of `D(R)` and `p` a prime such that the derived fibre of `K` at
`p` has no cohomology in degree `i`. Then there is `f ∉ p` such that the localization of `K` at `f`
is the direct sum of its truncations `τ_{≥ i+1}` and `τ_{≤ i-1}`, and the first one is perfect.

## Main definitions

* `DCAG.Perfect.FibreCohomologyVanishes`: the derived fibre has no cohomology in degree `i`.

## Main results

* `DCAG.Perfect.hom_eq_zero_and_existsUnique_iso_biprod`: splitting of a distinguished triangle
  whose third object has bounded projective amplitude.
* `DCAG.Perfect.exists_localization_iso_biprod_truncGE_truncLE`: the splitting near `p`.

## References

* [Stacks Project, Tag 068U](https://stacks.math.columbia.edu/tag/068U)
* [Stacks Project, Tag 0BCG](https://stacks.math.columbia.edu/tag/0BCG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

universe u v

/-! ### The derived fibre -/

/-- The base change of a complex of `R`-modules to the residue field at `p`, term by term. For a
bounded above complex of finite free modules this computes the derived fibre at `p`. -/
noncomputable def residueFieldComplex {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    CochainComplex (ModuleCat.{max u v} p.ResidueField) ℤ :=
  ((ModuleCat.extendScalars (algebraMap R p.ResidueField)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P

/-- The derived fibre of `K` at `p` has no cohomology in degree `i`. The derived fibre is computed
by a bounded above complex of finite free modules that represents `K`. -/
def FibreCohomologyVanishes {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (K : DerivedCategory (ModuleCat.{max u v} R)) (i : ℤ) : Prop :=
  ∃ P : CochainComplex (ModuleCat.{max u v} R) ℤ,
    DCAG.PseudoCoherence.IsBoundedAboveFiniteFree P ∧
      Nonempty (DerivedCategory.Q.obj P ≅ K) ∧
      IsZero ((residueFieldComplex.{u, v} p P).homology i)

/-! ### Splitting of distinguished triangles -/

/-- An isomorphism `M ≅ K ⊞ L` compatible with the maps of a distinguished triangle
`K ⟶ M ⟶ L ⟶ K⟦1⟧` is unique if every morphism `L ⟶ K` is zero. -/
private lemma compatible_iso_unique
    {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (K M L : C) (f : K ⟶ M) (g : M ⟶ L) (h : L ⟶ K⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang C) (hzero : ∀ q : L ⟶ K, q = 0)
    (e₁ e₂ : M ≅ K ⊞ L)
    (he₁ : f ≫ e₁.hom = biprod.inl ∧ g = e₁.hom ≫ biprod.snd)
    (he₂ : f ≫ e₂.hom = biprod.inl ∧ g = e₂.hom ≫ biprod.snd) : e₁ = e₂ := by
  ext1
  refine biprod.hom_ext _ _ (sub_eq_zero.1 ?_) (he₁.2.symm.trans he₂.2)
  obtain ⟨q, hq⟩ := (Triangle.mk f g h).yoneda_exact₂ hT
    (e₁.hom ≫ biprod.fst - e₂.hom ≫ biprod.fst)
    (by simp [← Category.assoc, he₁.1, he₂.1])
  rw [hq, hzero q, comp_zero]

/-- Let `L` have projective amplitude in `[a, b]`. Every morphism from `L` to an object `K` without
cohomology in degrees `≥ a` is zero. A distinguished triangle `K ⟶ M ⟶ L ⟶ K⟦1⟧` splits if `K` has
no cohomology in degrees `≥ a + 1`, and the splitting is unique if `K` has none in degrees `≥ a`
([stacks 0BCG]). -/
theorem hom_eq_zero_and_existsUnique_iso_biprod
    {R : Type u} [Ring R] (K L : DerivedCategory (ModuleCat.{max u v} R)) (a b : ℤ)
    (hL : ProjectiveDimension.HasProjectiveAmplitude L a b) :
    ((∀ i : ℤ, a ≤ i →
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj K)) →
        ∀ f : L ⟶ K, f = 0) ∧
      ((∀ i : ℤ, a + 1 ≤ i →
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj K)) →
        ∀ (M : DerivedCategory (ModuleCat.{max u v} R)) (f : K ⟶ M) (g : M ⟶ L)
          (h : L ⟶ K⟦(1 : ℤ)⟧),
          Triangle.mk f g h ∈ distTriang _ →
            ∃ e : M ≅ K ⊞ L, f ≫ e.hom = biprod.inl ∧ g = e.hom ≫ biprod.snd) ∧
      ((∀ i : ℤ, a ≤ i →
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj K)) →
        ∀ (M : DerivedCategory (ModuleCat.{max u v} R)) (f : K ⟶ M) (g : M ⟶ L)
          (h : L ⟶ K⟦(1 : ℤ)⟧),
          Triangle.mk f g h ∈ distTriang _ →
            ∃! e : M ≅ K ⊞ L, f ≫ e.hom = biprod.inl ∧ g = e.hom ≫ biprod.snd) := by
  have hh (h : L ⟶ K⟦(1 : ℤ)⟧) (hK : K.IsLE a) : h = 0 :=
    have : (K⟦(1 : ℤ)⟧).IsLE (a - 1) := DerivedCategory.TStructure.t.isLE_shift K a 1 _ (by lia)
    hL.hom_eq_zero h
  have hle (hK : ∀ i : ℤ, a ≤ i →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj K)) :
      K.IsLE (a - 1) := (K.isLE_iff _).2 fun i hi ↦ hK i (by lia)
  refine ⟨fun hK ↦ have := hle hK; hL.hom_eq_zero, fun hK M f g h hT ↦
    exists_iso_binaryBiproduct_of_distTriang _ hT (hh h ((K.isLE_iff _).2 fun i hi ↦ hK i hi)),
    fun hK M f g h hT ↦ ?_⟩
  have := hle hK
  obtain ⟨e, he⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT
    (hh h (DerivedCategory.TStructure.t.isLE_of_le K (a - 1) a (by lia)))
  exact ⟨e, he, fun e' he' ↦ compatible_iso_unique K M L f g h hT hL.hom_eq_zero e' e he' he⟩

/-! ### Localization and cohomology -/

/-- Extension of scalars to `R_f` is additive and preserves finite limits and colimits. -/
lemma extendScalars_away_exact {R : Type u} [CommRing R] (f : R) :
    (ModuleCat.extendScalars.{u, u, max v u} (algebraMap R (Localization.Away f))).Additive ∧
      PreservesFiniteLimits
        (ModuleCat.extendScalars.{u, u, max v u} (algebraMap R (Localization.Away f))) ∧
      PreservesFiniteColimits
        (ModuleCat.extendScalars.{u, u, max v u} (algebraMap R (Localization.Away f))) :=
  have : PreservesColimitsOfSize.{0, 0} (ModuleCat.extendScalars.{u, u, max v u}
      (algebraMap R (Localization.Away f))) := (ModuleCat.extendRestrictScalarsAdj.{v, u, u}
    (algebraMap R (Localization.Away f))).leftAdjoint_preservesColimits
  ⟨ModuleCat.additive_extendScalars _, ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, v}
    _ (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ (Submonoid.powers f))),
    PreservesColimitsOfSize.preservesFiniteColimits _⟩

/-- Localization is exact, so `Hⁱ(K ⊗ R_f) ≅ Hⁱ(K) ⊗ R_f`, naturally in `K`. -/
noncomputable def localizationAwayHomologyFunctorIso {R : Type u} [CommRing R] (f : R) (i : ℤ) :
    PseudoCoherence.localizationAwayFunctorAux.{u, v} f ⋙
        DerivedCategory.homologyFunctor
          (ModuleCat.{max u v} (Localization.Away f)) i ≅
      DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i ⋙
        ModuleCat.extendScalars (algebraMap R (Localization.Away f)) :=
  haveI := (extendScalars_away_exact.{u, v} f).1
  haveI := (extendScalars_away_exact.{u, v} f).2.1
  haveI := (extendScalars_away_exact.{u, v} f).2.2
  PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
    (ModuleCat.extendScalars.{u, u, max v u} (algebraMap R (Localization.Away f))) i

/-! ### From the fibre to a neighbourhood -/

/-- Injectivity after base change of a map induced on a quotient, from exactness of the tensored
two-step complex it comes from. -/
private lemma lTensor_injective_of_exact_lTensor
    {R : Type u} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
    {X₀ X₁ X₂ Z : Type*} [AddCommGroup X₀] [Module R X₀] [AddCommGroup X₁] [Module R X₁]
    [AddCommGroup X₂] [Module R X₂] [AddCommGroup Z] [Module R Z]
    (d₀ : X₀ →ₗ[R] X₁) (d₁ : X₁ →ₗ[R] X₂) (π : X₁ →ₗ[R] Z) (d : Z →ₗ[R] X₂)
    (hπ : Function.Surjective π) (hex : Function.Exact d₀ π) (hd : d ∘ₗ π = d₁)
    (hS : ∀ x, d₁.lTensor S x = 0 → ∃ y, d₀.lTensor S y = x) :
    Function.Injective (d.lTensor S) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective S hπ y
  have hx : d₁.lTensor S x = 0 := by
    rwa [← hd, LinearMap.lTensor_comp, LinearMap.comp_apply]
  obtain ⟨y, rfl⟩ := hS x hx
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hex.linearMap_comp_eq_zero,
    LinearMap.lTensor_zero, LinearMap.zero_apply]

/-- Injectivity after base change to `κ(p)` is inherited by the localization at `p`. -/
private lemma lTensor_residueField_localization_injective
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (d : M →ₗ[R] N) (hinj : Function.Injective (d.lTensor p.ResidueField)) :
    Function.Injective ((LinearMap.baseChange (Localization.AtPrime p) d).lTensor
      (IsLocalRing.ResidueField (Localization.AtPrime p))) := by
  let A := Localization.AtPrime p
  rw [← LinearMap.baseChange_eq_lTensor]
  have hfib : Function.Injective (LinearMap.baseChange p.ResidueField d) := by
    rwa [LinearMap.baseChange_eq_lTensor]
  change Function.Injective
    (LinearMap.baseChange p.ResidueField (LinearMap.baseChange A d))
  rw [LinearMap.baseChange_baseChange]
  exact ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A p.ResidueField
    p.ResidueField N).symm.injective.comp hfib).comp
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A p.ResidueField
      p.ResidueField M).injective

/-- If `d` stays injective after base change to `κ(p)`, some element outside `p` annihilates the
kernel of `d`. -/
private lemma exists_smul_eq_zero_of_lTensor_residueField_injective
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    {Z X : Type*} [AddCommGroup Z] [Module R Z] [AddCommGroup X] [Module R X]
    [Module.Finite R Z] [Module.Finite R X] [Module.Free R X]
    (d : Z →ₗ[R] X) (hinj : Function.Injective (d.lTensor p.ResidueField)) :
    ∃ r ∉ p, ∀ z, d z = 0 → r • z = 0 := by
  let A := Localization.AtPrime p
  obtain ⟨l', hl'⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective
    (LinearMap.baseChange A d)).mpr (lTensor_residueField_localization_injective p d hinj)
  let fZ := TensorProduct.mk R A Z 1
  let fX := TensorProduct.mk R A X 1
  have : Module.FinitePresentation R X := Module.finitePresentation_of_projective R X
  obtain ⟨h, s, hh⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    p.primeCompl fZ ((l'.restrictScalars R) ∘ₗ fX)
  have hcomp : fZ ∘ₗ (h ∘ₗ d) = fZ ∘ₗ ((s : R) • LinearMap.id) := by
    ext z
    have h1 := congrArg (fun φ : X →ₗ[R] A ⊗[R] Z ↦ φ (d z)) hh
    simp only [LinearMap.comp_apply] at h1 ⊢
    rw [h1]
    have h2 := congrArg (fun φ : A ⊗[R] Z →ₗ[A] A ⊗[R] Z ↦ φ (1 ⊗ₜ z)) hl'
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.id_apply] at h2
    simp [fX, fZ, h2, Submonoid.smul_def, TensorProduct.smul_tmul']
  obtain ⟨t, ht⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule
    p.primeCompl fZ _ _ hcomp
  refine ⟨(t : R) * s, fun hmem ↦ ((inferInstance : p.IsPrime).mem_or_mem hmem).elim t.2 s.2,
    fun z hz ↦ ?_⟩
  have := congrArg (fun φ : Z →ₗ[R] Z ↦ φ z) ht
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, hz, map_zero, smul_zero,
    LinearMap.id_apply] at this
  rw [mul_smul]
  exact this.symm

/-- If `δ` stays injective after base change to `κ(p)`, then its cokernel is free in a
neighbourhood of `p`. -/
private lemma mem_freeLocus_of_lTensor_residueField_injective
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    {Z X W : Type*} [AddCommGroup Z] [Module R Z] [AddCommGroup X] [Module R X]
    [AddCommGroup W] [Module R W]
    [Module.Finite R Z] [Module.Finite R X] [Module.Free R X]
    (δ : Z →ₗ[R] X) (q : X →ₗ[R] W) (hq : Function.Surjective q)
    (hex : ∀ x, q x = 0 ↔ x ∈ LinearMap.range δ)
    (hinj : Function.Injective (δ.lTensor p.ResidueField)) :
    (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.freeLocus R W := by
  let A := Localization.AtPrime p
  let ι := (LinearMap.range δ).subtype
  have hιinj : Function.Injective (ι.lTensor p.ResidueField) := by
    have hρ := LinearMap.lTensor_surjective p.ResidueField δ.surjective_rangeRestrict
    have hcomp : ι ∘ₗ δ.rangeRestrict = δ := LinearMap.subtype_comp_codRestrict _ _ _
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨z, rfl⟩ := hρ w
    have : δ.lTensor p.ResidueField z = 0 := by
      rwa [← hcomp, LinearMap.lTensor_comp, LinearMap.comp_apply]
    rw [hinj (this.trans (map_zero _).symm), map_zero]
  have hexι : Function.Exact ι q := fun x ↦
    (hex x).trans ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
  have hqA : Function.Surjective (LinearMap.baseChange A q) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact LinearMap.lTensor_surjective A hq
  have hexA : Function.Exact (LinearMap.baseChange A ι) (LinearMap.baseChange A q) := by
    simpa only [LinearMap.baseChange_eq_lTensor] using lTensor_exact A hexι hq
  have : Module.Free A (A ⊗[R] W) :=
    Module.free_of_lTensor_residueField_injective
      (LinearMap.baseChange A ι) (LinearMap.baseChange A q) hqA hexA
      (lTensor_residueField_localization_injective p ι hιinj)
  exact (Module.mem_freeLocus_iff_tensor _ A).mpr this

/-- A module annihilated by an element that becomes a unit after base change dies after that
base change. -/
private lemma subsingleton_tensor_of_smul_eq_zero
    {R : Type u} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    {H : Type*} [AddCommGroup H] [Module R H] (r : R) (hr : IsUnit (algebraMap R A r))
    (hH : ∀ h : H, r • h = 0) : Subsingleton (A ⊗[R] H) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a h =>
    obtain ⟨w, hw⟩ := hr
    have ha : a = r • ((↑w⁻¹ : A) * a) := by
      rw [Algebra.smul_def, ← hw, ← mul_assoc, Units.mul_inv, one_mul]
    rw [ha, TensorProduct.smul_tmul, hH, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Vanishing of the degree-`i` cohomology of `residueFieldComplex p P` says that the tensored
differentials of `P` are exact at degree `i`. -/
private lemma exists_lTensor_residueField_eq_of_isZero_homology
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (i : ℤ)
    (hz : IsZero ((residueFieldComplex.{u, v} p P).homology i)) :
    ∀ x : p.ResidueField ⊗[R] P.X i, (P.d i (i + 1)).hom.lTensor p.ResidueField x = 0 →
      ∃ y, (P.d (i - 1) i).hom.lTensor p.ResidueField y = x := by
  let κ := p.ResidueField
  let Pκ := residueFieldComplex.{u, v} p P
  have hex := (Pκ.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp)).mp
    ((Pκ.exactAt_iff_isZero_homology i).mpr hz)
  have hexf : Function.Exact (Pκ.d (i - 1) i).hom (Pκ.d i (i + 1)).hom := by
    intro x
    constructor
    · intro hx
      exact (ShortComplex.moduleCat_exact_iff _).mp hex x hx
    · rintro ⟨y, rfl⟩
      change (Pκ.d (i - 1) i ≫ Pκ.d i (i + 1)).hom y = 0
      simp [Pκ.d_comp_d]
  change (let := (algebraMap R κ).toAlgebra;
    Function.Exact (LinearMap.baseChange κ (P.d (i - 1) i).hom)
      (LinearMap.baseChange κ (P.d i (i + 1)).hom)) at hexf
  rw [toAlgebra_algebraMap] at hexf
  simp only [LinearMap.baseChange_eq_lTensor] at hexf
  exact fun x hx ↦ (hexf x).mp hx

/-- An element `r` with `D(f) ⊆ D(r)` becomes a unit in `R_f`. -/
private lemma isUnit_algebraMap_away_of_basicOpen_le {R : Type u} [CommRing R] {f r : R}
    (h : PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen r) :
    IsUnit (algebraMap R (Localization.Away f) r) := by
  obtain ⟨n, hn⟩ := (PrimeSpectrum.basicOpen_le_basicOpen_iff f r).mp h
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hn
  have hfn : IsUnit (algebraMap R (Localization.Away f) (f ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).pow n
  rw [← hs, map_mul] at hfn
  exact isUnit_of_mul_isUnit_right hfn

/-- If `P` is a complex of finite free modules and `residueFieldComplex p P` has no cohomology in
degree `i`, then the map from the degree-`i` opcycles to `P.X (i + 1)` is injective over `κ(p)`. -/
private lemma lTensor_fromOpcycles_injective
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (i : ℤ)
    (hz : IsZero ((residueFieldComplex.{u, v} p P).homology i)) :
    Function.Injective ((P.fromOpcycles i (i + 1)).hom.lTensor p.ResidueField) := by
  refine lTensor_injective_of_exact_lTensor p.ResidueField _ _ (P.pOpcycles i).hom _
    ((ModuleCat.epi_iff_surjective _).1 inferInstance) (exact_d_pOpcycles P (i - 1) i (by simp)) ?_
    (exists_lTensor_residueField_eq_of_isZero_homology p P i hz)
  change (P.pOpcycles i ≫ P.fromOpcycles i (i + 1)).hom = _
  rw [P.p_fromOpcycles]

/-- If `P` is a complex of finite free modules and `residueFieldComplex p P` has no cohomology in
degree `i`, then the degree-`i + 1` opcycles of `P` are finitely presented and free near `p`. -/
lemma mem_freeLocus_opcycles
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (i : ℤ)
    (hP : ∀ j : ℤ, Module.Finite R (P.X j) ∧ Module.Free R (P.X j))
    (hz : IsZero ((residueFieldComplex.{u, v} p P).homology i)) :
    Module.FinitePresentation R (P.opcycles (i + 1)) ∧
      (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.freeLocus R (P.opcycles (i + 1)) := by
  have hFin (j : ℤ) : Module.Finite R (P.X j) := (hP j).1
  have hFree (j : ℤ) : Module.Free R (P.X j) := (hP j).2
  have hπ := (ModuleCat.epi_iff_surjective (P.pOpcycles i)).1 inferInstance
  have hq := (ModuleCat.epi_iff_surjective (P.pOpcycles (i + 1))).1 inferInstance
  have hdq : Function.Exact (P.d i (i + 1)).hom (P.pOpcycles (i + 1)).hom :=
    exact_d_pOpcycles P i (i + 1) rfl
  have hrange : LinearMap.range (P.fromOpcycles i (i + 1)).hom =
      LinearMap.range (P.d i (i + 1)).hom := by
    rw [← P.p_fromOpcycles, ModuleCat.hom_comp, LinearMap.range_comp,
      LinearMap.range_eq_top.2 hπ, Submodule.map_top]
  have : Module.Finite R (P.opcycles i) := .of_surjective (P.pOpcycles i).hom hπ
  refine ⟨Module.finitePresentation_of_free_of_surjective (P.pOpcycles (i + 1)).hom hq ?_,
    mem_freeLocus_of_lTensor_residueField_injective p (P.fromOpcycles i (i + 1)).hom _ hq
      (fun x ↦ by rw [hrange]; exact hdq x) (lTensor_fromOpcycles_injective p P i hz)⟩
  rw [hdq.linearMap_ker_eq, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

/-- If `P` is a complex of finite free modules and `residueFieldComplex p P` has vanishing
degree-`i` cohomology, then there is `f ∉ p` such that the degree-`i + 1` opcycles of `P` become
projective over `R_f` and the degree-`i` cohomology of `P` vanishes after base change to `R_f`. -/
private lemma exists_away_projective_opcycles_and_subsingleton_homology
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (i : ℤ)
    (hP : ∀ j : ℤ, Module.Finite R (P.X j) ∧ Module.Free R (P.X j))
    (hz : IsZero ((residueFieldComplex.{u, v} p P).homology i)) :
    ∃ f : R, f ∉ p ∧
      Module.Projective (Localization.Away f) (Localization.Away f ⊗[R] P.opcycles (i + 1)) ∧
      Subsingleton (Localization.Away f ⊗[R] P.homology i) := by
  have hFin (j : ℤ) : Module.Finite R (P.X j) := (hP j).1
  have hFree (j : ℤ) : Module.Free R (P.X j) := (hP j).2
  have : Module.Finite R (P.opcycles i) :=
    .of_surjective (P.pOpcycles i).hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  obtain ⟨r, hr, hker⟩ := exists_smul_eq_zero_of_lTensor_residueField_injective p _
    (lTensor_fromOpcycles_injective p P i hz)
  obtain ⟨_, hfree⟩ := mem_freeLocus_opcycles p P i hP hz
  let x : PrimeSpectrum R := ⟨p, inferInstance⟩
  obtain ⟨_, ⟨f, rfl⟩, hxf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (a := x) (u := Module.freeLocus R (P.opcycles (i + 1)) ∩ PrimeSpectrum.basicOpen r)
      ⟨hfree, hr⟩ ((Module.isOpen_freeLocus).inter (PrimeSpectrum.basicOpen r).isOpen)
  refine ⟨f, hxf, ?_, ?_⟩
  · have hproj := (Module.basicOpen_subset_freeLocus_iff (M := P.opcycles (i + 1))).mp
      (hfU.trans Set.inter_subset_left)
    exact Module.Projective.of_equiv
      (LinearEquiv.extendScalarsOfIsLocalization (Submonoid.powers f) (Localization.Away f)
        (IsLocalizedModule.iso (Submonoid.powers f)
          ((TensorProduct.mk R (Localization.Away f) (P.opcycles (i + 1))) 1)))
  · have hle : PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen r :=
      fun y hy ↦ (hfU hy).2
    refine subsingleton_tensor_of_smul_eq_zero _ r
      (isUnit_algebraMap_away_of_basicOpen_le hle) fun h ↦ ?_
    apply (ModuleCat.mono_iff_injective (P.homologyι i)).mp inferInstance
    rw [map_smul, map_zero]
    apply hker
    change (P.homologyι i ≫ P.fromOpcycles i (i + 1)).hom h = 0
    simp [P.homologyι_comp_fromOpcycles]

/-! ### Bounded finite projective representatives of the upper truncation -/

/-- If `P` is zero below `a`, then `P ⊗ M` has no cohomology below `a`. -/
private lemma isZero_tensorComplex_homology_of_isStrictlyGE
    {A : Type u} [CommRing A] (P : CochainComplex (ModuleCat.{max u v} A) ℤ) (a : ℤ)
    (hP : P.IsStrictlyGE a) (M : ModuleCat.{max u v} A) (j : ℤ) (hj : j < a) :
    IsZero ((TorAmplitude.tensorComplex P M).homology j) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    ((TorAmplitude.tensorRightMixed (R := A) M).map_isZero (P.isZero_of_isStrictlyGE a j hj))

/-- The truncation `τ_{≥ n} P` of complexes represents the truncation in the derived category. -/
private lemma nonempty_truncGE_Q_obj_iso {C : Type u} [Category.{v} C] [Abelian C]
    (P : CochainComplex C ℤ) (n : ℤ) :
    Nonempty ((DerivedCategory.TStructure.t.truncGE n).obj (DerivedCategory.Q.obj P) ≅
      DerivedCategory.Q.obj (P.truncGE n)) := by
  let h := P.shortComplexTruncLE_shortExact (n - 1)
  have : IsIso (DerivedCategory.Q.map (P.shortComplexTruncLEX₃ToTruncGE (n - 1) n (by lia))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  let e₃ : (DerivedCategory.triangleOfSES h).obj₃ ≅ DerivedCategory.Q.obj (P.truncGE n) :=
    (asIso (DerivedCategory.Q.map (P.shortComplexTruncLEX₃ToTruncGE (n - 1) n _)) :)
  obtain ⟨e, -⟩ := DerivedCategory.TStructure.t.triangle_iso_exists
    (DerivedCategory.TStructure.t.triangleLTGE_distinguished n (DerivedCategory.Q.obj P))
    (DerivedCategory.triangleOfSES_distinguished h) (Iso.refl _) (n - 1) n
    inferInstance inferInstance
    (inferInstanceAs ((DerivedCategory.Q.obj (P.truncLE (n - 1))).IsLE (n - 1)))
    (DerivedCategory.TStructure.t.isGE_of_iso e₃.symm n)
  exact ⟨Triangle.π₃.mapIso e ≪≫ e₃⟩

/-- Let `P` be a complex of finite free `R`-modules in degrees `≤ b`. If its opcycles in degree `n`
become projective over `R_f`, then `τ_{≥ n}` of the localization of `P` is represented by a complex
of finite projective `R_f`-modules in the degrees `[n, max n b]`. -/
lemma localized_upper_representative
    {R : Type u} [CommRing R] (f : R)
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (n b : ℤ)
    (hLE : P.IsStrictlyLE b)
    (hFinite : ∀ j : ℤ, Module.Finite R (P.X j))
    (hFree : ∀ j : ℤ, Module.Free R (P.X j))
    (hOpProjective : Module.Projective (Localization.Away f)
      (Localization.Away f ⊗[R] (P.opcycles n))) :
    ∃ Q : CochainComplex (ModuleCat.{max u v} (Localization.Away f)) ℤ,
      Q.IsStrictlyGE n ∧ Q.IsStrictlyLE (max n b) ∧
      (∀ j : ℤ, Module.Finite (Localization.Away f) (Q.X j)) ∧
      (∀ j : ℤ, Module.Projective (Localization.Away f) (Q.X j)) ∧
      Nonempty ((DerivedCategory.TStructure.t.truncGE n).obj
        ((PseudoCoherence.localizationAwayFunctorAux.{u, v} f).obj (DerivedCategory.Q.obj P)) ≅
        DerivedCategory.Q.obj Q) := by
  let F := ModuleCat.extendScalars.{u, u, max v u} (algebraMap R (Localization.Away f))
  have := (extendScalars_away_exact.{u, v} f).1
  have := (extendScalars_away_exact.{u, v} f).2.1
  have := (extendScalars_away_exact.{u, v} f).2.2
  let Pf : CochainComplex _ ℤ := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  have hPf (j : ℤ) : finiteProjective (Localization.Away f) (Pf.X j) :=
    (finiteProjective _).prop_of_iso
      (PseudoCoherence.extendScalarsTensorIso (S := Localization.Away f) (P.X j)).symm
      ⟨inferInstanceAs (Module.Finite _ (Localization.Away f ⊗[R] P.X j)),
        inferInstanceAs (Module.Projective _ (Localization.Away f ⊗[R] P.X j))⟩
  have := (hPf n).1
  let eOp := (P.sc n).mapOpcyclesIso F ≪≫
    PseudoCoherence.extendScalarsTensorIso (S := Localization.Away f) (P.opcycles n)
  have hOp : finiteProjective (Localization.Away f) (Pf.opcycles n) :=
    ⟨.of_surjective _ ((ModuleCat.epi_iff_surjective (Pf.pOpcycles n)).1 inferInstance),
      .of_equiv eOp.toLinearEquiv.symm⟩
  have h := finiteProjective_truncGE_X Pf n hPf hOp
  obtain ⟨e⟩ := nonempty_truncGE_Q_obj_iso Pf n
  exact ⟨Pf.truncGE n, inferInstance, (Pf.truncGE n).isStrictlyLE_of_le b _ (le_max_right _ _),
    fun j ↦ (h j).1, fun j ↦ (h j).2, ⟨(DerivedCategory.TStructure.t.truncGE n).mapIso
      (F.mapDerivedCategoryFactors.app P) ≪≫ e⟩⟩

/-- Derived localization kills a cohomology module whose base change to `R_f` is trivial. -/
private lemma isZero_homology_localizationAway_of_subsingleton
    {R : Type u} [CommRing R] (f : R)
    (K : DerivedCategory (ModuleCat.{max u v} R)) (i : ℤ)
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (eP : DerivedCategory.Q.obj P ≅ K)
    (hH : Subsingleton (Localization.Away f ⊗[R] P.homology i)) :
    IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{max u v} (Localization.Away f)) i).obj
        ((PseudoCoherence.localizationAwayFunctorAux.{u, v} f).obj K)) := by
  let F := ModuleCat.extendScalars (algebraMap R (Localization.Away f))
  have h0 : IsZero (F.obj (P.homology i)) :=
    (ModuleCat.isZero_of_subsingleton _).of_iso
      (PseudoCoherence.extendScalarsTensorIso (S := Localization.Away f) (P.homology i))
  have h1 : IsZero (F.obj ((DerivedCategory.homologyFunctor
      (ModuleCat.{max u v} R) i).obj K)) :=
    h0.of_iso (F.mapIso ((DerivedCategory.homologyFunctor _ i).mapIso eP.symm ≪≫
      (DerivedCategory.homologyFunctorFactors _ i).app P))
  exact h1.of_iso ((localizationAwayHomologyFunctorIso.{u, v} f i).app K)

/-- If `Hⁱ(X) = 0`, then `τ_{≤ i-1} X ⟶ X ⟶ τ_{≥ i+1} X` extends to a distinguished triangle. -/
private lemma exists_distinguished_triangle_truncLE_truncGE
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (X : DerivedCategory C) (a i : ℤ) (hi : a + 1 = i)
    (hX : IsZero ((DerivedCategory.homologyFunctor C i).obj X)) :
    ∃ δ, Triangle.mk ((DerivedCategory.TStructure.t.truncLEι a).app X)
      ((DerivedCategory.TStructure.t.truncGEπ (i + 1)).app X) δ ∈ distTriang _ := by
  subst hi
  obtain ⟨g, δ, hT⟩ := DerivedCategory.exists_truncLESucc_triangle X a
  have ha : a ≤ a + 1 := by lia
  have : IsIso ((DerivedCategory.TStructure.t.natTransTruncLEOfLE a (a + 1) ha).app X) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT).1 ((DerivedCategory.singleFunctor C _).map_isZero hX)
  let φ := asIso ((DerivedCategory.TStructure.t.natTransTruncLEOfLE a (a + 1) ha).app X)
  refine ⟨(DerivedCategory.TStructure.t.truncGEδLE (a + 1) (a + 1 + 1) rfl).app X ≫
    (shiftFunctor _ (1 : ℤ)).map φ.inv, isomorphic_distinguished _
      (DerivedCategory.TStructure.t.triangleLEGE_distinguished (a + 1) (a + 1 + 1) rfl X) _
      (Triangle.isoMk _ _ φ (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans
      (DerivedCategory.TStructure.t.natTransTruncLEOfLE_ι_app _ _ _ _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : (shiftFunctor _ (1 : ℤ)).map φ.inv ≫ (shiftFunctor _ (1 : ℤ)).map φ.hom = 𝟙 _ :=
      ((shiftFunctor _ (1 : ℤ)).mapIso φ).inv_hom_id
    exact ((Category.assoc _ _ _).trans (_ ≫= h)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A splitting `X ≅ B ⊞ A` adapted to `ι : B ⟶ X` and `π : X ⟶ A` gives, through the braiding,
a splitting `X ≅ A ⊞ B` adapted to the same maps, unique if the first one is. -/
private lemma existsUnique_iso_biprod_swap
    {C : Type*} [Category C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {X A B : C} {ι : B ⟶ X} {π : X ⟶ A}
    (h : ∃! e : X ≅ B ⊞ A, ι ≫ e.hom = biprod.inl ∧ π = e.hom ≫ biprod.snd) :
    ∃! e : X ≅ A ⊞ B, π = e.hom ≫ biprod.fst ∧ ι ≫ e.hom = biprod.inr := by
  have h₁ {A B : C} : biprod.inl ≫ (biprod.braiding A B).hom = biprod.inr := by ext <;> simp
  have h₂ {A B : C} : biprod.inr ≫ (biprod.braiding A B).hom = biprod.inl := by ext <;> simp
  obtain ⟨e, he, huniq⟩ := h
  refine ⟨e ≪≫ biprod.braiding B A, ⟨by simp [he.2], ?_⟩, fun e' he' ↦ ?_⟩
  · rw [Iso.trans_hom, reassoc_of% he.1, h₁]
  · rw [← huniq (e' ≪≫ biprod.braiding A B)
      ⟨by rw [Iso.trans_hom, reassoc_of% he'.2, h₂], by simp [he'.1]⟩]
    ext <;> simp

/-! ### Splitting from vanishing of fibre cohomology -/

/-- Let `R` be a ring, `p ⊂ R` a prime, `i ∈ ℤ` and let `K` be a pseudo-coherent
object of `D(R)` with `H^i(K ⊗_R^L κ(p)) = 0`. Then there is `f ∈ R`, `f ∉ p`, and a canonical
direct sum decomposition
`K ⊗_R R_f = τ_{≥ i+1}(K ⊗_R R_f) ⊕ τ_{≤ i-1}(K ⊗_R R_f)` in `D(R_f)`, in which
`τ_{≥ i+1}(K ⊗_R R_f)` is a perfect complex with Tor amplitude in `[i + 1, ∞]`. -/
@[stacks 068U]
theorem exists_localization_iso_biprod_truncGE_truncLE
    {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime]
    (K : DerivedCategory (ModuleCat.{max u v} R))
    (_hK : DCAG.PseudoCoherence.IsPseudoCoherent K) (i : ℤ)
    (hfibre : FibreCohomologyVanishes.{u, v} p K i) :
    ∃ f : R, f ∉ p ∧
      let Kf := (PseudoCoherence.localizationAwayFunctorAux.{u, v} f).obj K
      let upper := (DerivedCategory.TStructure.t.truncGE (i + 1)).obj Kf
      let lower := (DerivedCategory.TStructure.t.truncLE (i - 1)).obj Kf
      IsPerfect upper ∧
        (∃ (P : CochainComplex (ModuleCat.{max u v} (Localization.Away f)) ℤ) (b : ℤ),
          P.IsStrictlyGE (i + 1) ∧ P.IsStrictlyLE b ∧
            (∀ j : ℤ, Module.Finite (Localization.Away f) (P.X j)) ∧
            (∀ j : ℤ, Module.Projective (Localization.Away f) (P.X j)) ∧
            Nonempty (upper ≅ DerivedCategory.Q.obj P) ∧
            ∀ (M : ModuleCat.{max u v} (Localization.Away f)) (j : ℤ), j < i + 1 →
              IsZero ((TorAmplitude.tensorComplex P M).homology j)) ∧
        ∃! e : Kf ≅ upper ⊞ lower,
          (DerivedCategory.TStructure.t.truncGEπ (i + 1)).app Kf = e.hom ≫ biprod.fst ∧
            (DerivedCategory.TStructure.t.truncLEι (i - 1)).app Kf ≫ e.hom = biprod.inr := by
  obtain ⟨P, hP, ⟨eP⟩, hz⟩ := hfibre
  obtain ⟨b, hb⟩ := hP.upperBound
  have hFinite (j : ℤ) : Module.Finite R (P.X j) := (hP.finiteFree j).1
  have hFree (j : ℤ) : Module.Free R (P.X j) := (hP.finiteFree j).2
  obtain ⟨f, hf, hOp, hH⟩ :=
    exists_away_projective_opcycles_and_subsingleton_homology p P i hP.finiteFree hz
  obtain ⟨Q, hGE, hLE, hFin, hProj, ⟨eQ⟩⟩ :=
    localized_upper_representative f P (i + 1) b hb hFinite hFree hOp
  have hHi := isZero_homology_localizationAway_of_subsingleton f K i P eP hH
  refine ⟨f, hf, ?_⟩
  intro Kf upper lower
  have eU : upper ≅ DerivedCategory.Q.obj Q :=
    (DerivedCategory.TStructure.t.truncGE (i + 1)).mapIso
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} f).mapIso eP.symm) ≪≫ eQ
  refine ⟨⟨Q, i + 1, max (i + 1) b, hGE, hLE, hFin, hProj, ⟨eU⟩⟩,
    ⟨Q, max (i + 1) b, hGE, hLE, hFin, hProj, ⟨eU⟩,
      isZero_tensorComplex_homology_of_isStrictlyGE Q (i + 1) hGE⟩, ?_⟩
  have hAmp : ProjectiveDimension.HasProjectiveAmplitude upper (i + 1) (max (i + 1) b) :=
    ⟨Q, ⟨eU.symm⟩, hProj, hGE, hLE⟩
  have hLower : ∀ j : ℤ, i + 1 ≤ j →
      IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{max u v} (Localization.Away f)) j).obj lower) := fun j hj ↦
    DerivedCategory.isZero_of_isLE lower (i - 1) j (by lia)
  obtain ⟨δ, hT⟩ := exists_distinguished_triangle_truncLE_truncGE Kf (i - 1) i
    (by lia) hHi
  exact existsUnique_iso_biprod_swap ((hom_eq_zero_and_existsUnique_iso_biprod
    lower upper (i + 1) (max (i + 1) b) hAmp).2.2 hLower Kf _ _ δ hT)

end DCAG.Perfect
