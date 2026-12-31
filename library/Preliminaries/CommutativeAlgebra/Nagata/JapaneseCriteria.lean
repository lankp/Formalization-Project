/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/JapaneseCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Permanence of N-1 and N-2

## Main results

* `isN1_and_isJapaneseRing_of_isLocalization`: N-1 and N-2 pass to localizations.
* `isN1_and_isJapaneseRing_of_localizationSpan`: a domain is N-1, or N-2, if its localizations at
  elements that generate the unit ideal are.
* `isJapaneseRing_of_quasiFinite`: a domain that is quasi-finite over a Noetherian N-2 domain that
  it contains is N-2.
* `isJapaneseRing_iff_finite_integralClosure_isPurelyInseparable`: a Noetherian domain is N-2 if its
  integral closures in finite purely inseparable extensions of its field of fractions are finite.

## References

* [Grothendieck and Dieudonné, *Éléments de géométrie algébrique*][EGA], Chapter 0, Definition
  23.1.1
* [Stacks Project, Tag 032F](https://stacks.math.columbia.edu/tag/032F)
* [Stacks Project, Tag 032G](https://stacks.math.columbia.edu/tag/032G)
* [Stacks Project, Tag 032H](https://stacks.math.columbia.edu/tag/032H)
* [Stacks Project, Tag 032I](https://stacks.math.columbia.edu/tag/032I)
* [Stacks Project, Tag 032N](https://stacks.math.columbia.edu/tag/032N)
-/

@[expose] public section

open scoped nonZeroDivisors

universe u

/-! ### Reformulations over an arbitrary field of fractions -/

/-- If a localization of a domain is nontrivial, then the elements that are inverted are
nonzerodivisors. -/
private theorem le_nonZeroDivisors_of_isLocalization {R : Type*} [CommRing R] [IsDomain R]
    (M : Submonoid R) (Rₛ : Type*) [CommRing Rₛ] [Nontrivial Rₛ] [Algebra R Rₛ]
    [IsLocalization M Rₛ] : M ≤ R⁰ := fun _ hm ↦
  mem_nonZeroDivisors_of_ne_zero fun h ↦
    have : Subsingleton Rₛ := IsLocalization.subsingleton (h ▸ hm)
    false_of_nontrivial_of_subsingleton Rₛ

/-- A field of fractions of a localization of a domain is a field of fractions of the domain. -/
private theorem isFractionRing_of_isLocalization_of_isFractionRing {R : Type*} [CommRing R]
    [IsDomain R] (M : Submonoid R) (Rₛ : Type*) [CommRing Rₛ] [IsDomain Rₛ] [Algebra R Rₛ]
    [IsLocalization M Rₛ] (T : Type*) [Field T] [Algebra Rₛ T] [Algebra R T]
    [IsScalarTower R Rₛ T] [IsFractionRing Rₛ T] : IsFractionRing R T := by
  have hM : M ≤ R⁰ := le_nonZeroDivisors_of_isLocalization M Rₛ
  have hu : ∀ y : M, IsUnit (algebraMap R (FractionRing R) (y : R)) := fun y ↦
    isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hM y.2))
  let _ : Algebra Rₛ (FractionRing R) := (IsLocalization.lift (M := M) hu).toAlgebra
  have : IsScalarTower R Rₛ (FractionRing R) :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq hu x).symm
  have : IsFractionRing Rₛ (FractionRing R) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M Rₛ (FractionRing R)
  exact IsFractionRing.of_algHom
    (((FractionRing.algEquiv Rₛ T).symm.trans
      (FractionRing.algEquiv Rₛ (FractionRing R))).toAlgHom.restrictScalars R)

/-! ### Localization -/

/-- If the integral closure of `R` in `L` is finite, then so is that of a localization of `R`. -/
private theorem module_finite_integralClosure_of_isLocalization {R : Type*} [CommRing R]
    (M : Submonoid R) (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization M Rₛ]
    {L : Type*} [CommRing L] [Algebra R L] [Algebra Rₛ L] [IsScalarTower R Rₛ L]
    (h : Module.Finite R (integralClosure R L)) :
    Module.Finite Rₛ (integralClosure Rₛ L) := by
  have hsub : integralClosure R L ≤ Subalgebra.restrictScalars R (integralClosure Rₛ L) :=
    fun _ hx ↦ hx.tower_top
  let _ : Algebra (integralClosure R L) (integralClosure Rₛ L) :=
    (Subalgebra.inclusion hsub).toAlgebra
  have : IsScalarTower (integralClosure R L) (integralClosure Rₛ L) L :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R (integralClosure R L) (integralClosure Rₛ L) :=
    .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have : IsLocalization (Algebra.algebraMapSubmonoid L M) L :=
    IsLocalization.of_le_isUnit fun _ ⟨m, hm, hx⟩ ↦ by
      rw [← hx, IsScalarTower.algebraMap_apply R Rₛ L]
      exact (IsLocalization.map_units Rₛ ⟨m, hm⟩).map _
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R L) M)
      (integralClosure Rₛ L) := IsLocalization.integralClosure M
  exact Module.Finite.of_isLocalization R (integralClosure R L) M

/-- If a domain `R` is N-1, then so is every localization that is a domain; the same holds for
N-2. -/
@[stacks 032G]
theorem isN1_and_isJapaneseRing_of_isLocalization {R : Type u} [CommRing R] [IsDomain R]
    (M : Submonoid R) (Rₛ : Type u) [CommRing Rₛ] [IsDomain Rₛ] [Algebra R Rₛ]
    [IsLocalization M Rₛ] :
    (IsN1 R → IsN1 Rₛ) ∧ (IsJapaneseRing R → IsJapaneseRing Rₛ) := by
  -- The composite `R → Rₛ → Frac(Rₛ)` exhibits `Frac(Rₛ)` as a field of fractions of `R`.
  have hfracR : IsFractionRing R (FractionRing Rₛ) :=
    isFractionRing_of_isLocalization_of_isFractionRing M Rₛ (FractionRing Rₛ)
  refine ⟨fun h ↦ ?_, fun h ↦ { finite := fun L _ _ _ _ hfin ↦ ?_ }⟩
  · exact module_finite_integralClosure_of_isLocalization M Rₛ
      ((isN1_iff_module_finite_integralClosure (FractionRing Rₛ)).mp h)
  · -- `L` is a finite extension of `Frac(Rₛ)`, hence of the field of fractions of `R`.
    let _ : Algebra R L := ((algebraMap Rₛ L).comp (algebraMap R Rₛ)).toAlgebra
    have : IsScalarTower R Rₛ L := .of_algebraMap_eq' (RingHom.algebraMap_toAlgebra _)
    have : IsScalarTower R (FractionRing Rₛ) L := IsScalarTower.to₁₃₄ R Rₛ (FractionRing Rₛ) L
    have : FiniteDimensional (FractionRing Rₛ) L := hfin
    exact module_finite_integralClosure_of_isLocalization M Rₛ
      (module_finite_integralClosure_of_isJapaneseRing h (FractionRing Rₛ) L)

/-! ### Descent along a principal open cover -/

/-- A nonzero element of a domain `R` is invertible in every algebra over a field of fractions
of `R`. -/
private theorem isUnit_algebraMap_of_ne_zero {R : Type*} [CommRing R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] {L : Type*} [Semiring L] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] {x : R} (hx : x ≠ 0) : IsUnit (algebraMap R L x) := by
  rw [IsScalarTower.algebraMap_apply R K L]
  refine IsUnit.map _ (isUnit_iff_ne_zero.mpr ?_)
  rwa [Ne, IsFractionRing.to_map_eq_zero_iff]

/-- Let `t` generate the unit ideal of `R`, and let `L` be an `R`-algebra in which the elements of
`t` are invertible. If the integral closure of `R_g` in `L` is finite over `R_g` for each `g ∈ t`,
then that of `R` is finite over `R`. -/
private theorem module_finite_integralClosure_of_localizationSpan {R : Type*} [CommRing R]
    (t : Set R) (ht : Ideal.span t = ⊤)
    {Rₚ : ∀ _ : t, Type*} [∀ g, CommRing (Rₚ g)] [∀ g, Algebra R (Rₚ g)]
    [∀ g, IsLocalization.Away g.val (Rₚ g)]
    {L : Type*} [CommRing L] [Algebra R L] [∀ g, Algebra (Rₚ g) L]
    [∀ g, IsScalarTower R (Rₚ g) L] (hu : ∀ g : t, IsUnit (algebraMap R L g.val))
    (H : ∀ g, Module.Finite (Rₚ g) (integralClosure (Rₚ g) L)) :
    Module.Finite R (integralClosure R L) := by
  have hsub : ∀ g : t, integralClosure R L ≤
      Subalgebra.restrictScalars R (integralClosure (Rₚ g) L) := fun _ _ hx ↦ hx.tower_top
  let _ : ∀ g : t, Algebra (integralClosure R L) (integralClosure (Rₚ g) L) := fun g ↦
    (Subalgebra.inclusion (hsub g)).toAlgebra
  have : ∀ g : t, IsScalarTower (integralClosure R L) (integralClosure (Rₚ g) L) L := fun _ ↦
    .of_algebraMap_eq fun _ ↦ rfl
  have : ∀ g : t, IsScalarTower R (integralClosure R L) (integralClosure (Rₚ g) L) := fun _ ↦
    .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have : ∀ g : t, IsLocalization.Away (algebraMap R L g.val) L := fun g ↦
    IsLocalization.of_le_isUnit (Submonoid.powers_le.mpr (hu g))
  have : ∀ g : t, IsLocalizedModule.Away g.val
      (IsScalarTower.toAlgHom R (integralClosure R L) (integralClosure (Rₚ g) L)).toLinearMap :=
    fun g ↦ isLocalizedModule_iff_isLocalization.mpr (by
      rw [Algebra.algebraMapSubmonoid_powers]
      exact IsLocalization.Away.integralClosure (S := L) g.val)
  exact Module.Finite.of_localizationSpan' t ht
    (fun g ↦ (IsScalarTower.toAlgHom R (integralClosure R L)
      (integralClosure (Rₚ g) L)).toLinearMap) H

/-- Let `t` generate the unit ideal of a domain `R`, and let `L` be a finite extension of its field
of fractions. If the integral closure of `R_g` in `L` is finite over `R_g` for each `g ∈ t`, then
that of `R` is finite over `R`. -/
private theorem module_finite_integralClosure_of_localizationSpan_frac {R : Type u} [CommRing R]
    [IsDomain R] (t : Set R) (ht : Ideal.span t = ⊤)
    {Rₚ : ∀ _ : t, Type u} [∀ g, CommRing (Rₚ g)] [∀ g, IsDomain (Rₚ g)]
    [∀ g, Algebra R (Rₚ g)] [∀ g, IsLocalization.Away g.val (Rₚ g)]
    {L : Type u} [Field L] [Algebra R L] [Algebra (FractionRing R) L]
    [IsScalarTower R (FractionRing R) L] [FiniteDimensional (FractionRing R) L]
    (H : ∀ (g : t) (F : Type u) [Field F] [Algebra (Rₚ g) F] [IsFractionRing (Rₚ g) F]
      [Algebra (Rₚ g) L] [IsScalarTower R (Rₚ g) L] [Algebra F L] [IsScalarTower (Rₚ g) F L]
      [FiniteDimensional F L], Module.Finite (Rₚ g) (integralClosure (Rₚ g) L)) :
    Module.Finite R (integralClosure R L) := by
  have hne : ∀ g : t, (g : R) ≠ 0 := fun g ↦
    nonZeroDivisors.coe_ne_zero
      ⟨_, le_nonZeroDivisors_of_isLocalization (Submonoid.powers (g : R)) (Rₚ g)
        (Submonoid.mem_powers _)⟩
  have huK : ∀ g : t, IsUnit (algebraMap R (FractionRing R) (g : R)) := fun g ↦
    isUnit_algebraMap_of_ne_zero (FractionRing R) (hne g)
  have huL : ∀ g : t, IsUnit (algebraMap R L (g : R)) := fun g ↦
    isUnit_algebraMap_of_ne_zero (FractionRing R) (hne g)
  -- `K = Frac(R)` is a field of fractions of `Rₚ g`, and `L` is an algebra over it.
  let _ : ∀ g : t, Algebra (Rₚ g) (FractionRing R) := fun g ↦
    (IsLocalization.Away.lift (S := Rₚ g) (g : R) (huK g)).toAlgebra
  have : ∀ g : t, IsScalarTower R (Rₚ g) (FractionRing R) := fun g ↦
    .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq _ x).symm
  have : ∀ g : t, IsFractionRing (Rₚ g) (FractionRing R) := fun g ↦
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (g : R))
      (Rₚ g) (FractionRing R)
  let _ : ∀ g : t, Algebra (Rₚ g) L := fun g ↦
    ((algebraMap (FractionRing R) L).comp (algebraMap (Rₚ g) (FractionRing R))).toAlgebra
  have : ∀ g : t, IsScalarTower (Rₚ g) (FractionRing R) L := fun _ ↦
    .of_algebraMap_eq' (RingHom.algebraMap_toAlgebra _)
  have : ∀ g : t, IsScalarTower R (Rₚ g) L := fun g ↦
    .of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply (Rₚ g) (FractionRing R) L,
        ← IsScalarTower.algebraMap_apply R (Rₚ g) (FractionRing R),
        ← IsScalarTower.algebraMap_apply R (FractionRing R) L]
  exact module_finite_integralClosure_of_localizationSpan t ht huL fun g ↦ H g (FractionRing R)

/-- Let `t` generate the unit ideal of a domain `R`. If `R_g` is N-1 for each `g ∈ t`, then so is
`R`; the same holds for N-2. -/
@[stacks 032H]
theorem isN1_and_isJapaneseRing_of_localizationSpan {R : Type u} [CommRing R] [IsDomain R]
    (t : Set R) (ht : Ideal.span t = ⊤)
    {Rₚ : ∀ _ : t, Type u} [∀ g, CommRing (Rₚ g)] [∀ g, IsDomain (Rₚ g)]
    [∀ g, Algebra R (Rₚ g)] [∀ g, IsLocalization.Away g.val (Rₚ g)] :
    ((∀ g, IsN1 (Rₚ g)) → IsN1 R) ∧
      ((∀ g, IsJapaneseRing (Rₚ g)) → IsJapaneseRing R) := by
  refine ⟨fun H ↦ ?_, fun H ↦ { finite := fun L _ _ _ _ hfin ↦ ?_ }⟩
  · -- `L = K` is a field of fractions of `Rₚ g`, so N-1 for `Rₚ g` is finiteness in `L`.
    refine module_finite_integralClosure_of_localizationSpan_frac (Rₚ := Rₚ)
      (L := FractionRing R) t ht fun g _ _ _ _ _ _ _ _ _ ↦ ?_
    have : IsFractionRing (Rₚ g) (FractionRing R) :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (g : R))
        (Rₚ g) (FractionRing R)
    exact (isN1_iff_module_finite_integralClosure (FractionRing R)).mp (H g)
  · have : FiniteDimensional (FractionRing R) L := hfin
    exact module_finite_integralClosure_of_localizationSpan_frac (Rₚ := Rₚ) (L := L) t ht
      fun g F _ _ _ _ _ _ _ _ ↦ module_finite_integralClosure_of_isJapaneseRing (H g) F L

/-! ### Purely inseparable extensions -/

/-- Let `M/K` be a normal extension. A separable element of `M` that is fixed by all automorphisms
over `K` lies in `K`. -/
private theorem mem_bot_of_isSeparable_of_forall_algEquiv_eq {K M : Type*} [Field K] [Field M]
    [Algebra K M] [Normal K M] {x : M} (hx : IsSeparable K x)
    (hfix : ∀ σ : M ≃ₐ[K] M, σ x = x) : x ∈ (⊥ : IntermediateField K M) := by
  have hxs : x ∈ separableClosure K M := mem_separableClosure_iff.mpr hx
  have key : (⟨x, hxs⟩ : separableClosure K M) ∈
      (⊥ : IntermediateField K (separableClosure K M)) :=
    (InfiniteGalois.mem_bot_iff_fixed _).mpr fun τ ↦ by
      obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (E := M) τ
      exact Subtype.ext ((AlgEquiv.restrictNormal_commutes σ (separableClosure K M)
        ⟨x, hxs⟩).trans (hfix σ))
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp key
  exact IntermediateField.mem_bot.mpr ⟨y, congrArg Subtype.val hy⟩

/-- The subfield of a normal extension `M/K` that is fixed by `Aut(M/K)` is purely inseparable over
`K`. -/
private theorem isPurelyInseparable_fixedField_top (K M : Type*) [Field K] [Field M] [Algebra K M]
    [Normal K M] :
    IsPurelyInseparable K (IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[K] M))) := by
  rw [isPurelyInseparable_iff]
  intro x
  refine ⟨Algebra.IsIntegral.isIntegral x, fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp (mem_bot_of_isSeparable_of_forall_algEquiv_eq
    (show IsSeparable K (x : M) by rwa [IsSeparable, ← IntermediateField.minpoly_eq])
    fun σ ↦ (IntermediateField.mem_fixedField_iff _ _).mp x.2 σ (Subgroup.mem_top σ))
  exact ⟨y, Subtype.ext (by simpa using hy)⟩

/-- Over a Noetherian ring, an `R`-subalgebra of a module-finite `R`-subalgebra is
module-finite. -/
private theorem module_finite_of_le_subalgebra {R A : Type*} [CommRing R] [IsNoetherianRing R]
    [CommRing A] [Algebra R A] {S T : Subalgebra R A} (hST : S ≤ T) (hT : Module.Finite R T) :
    Module.Finite R S :=
  have := hT
  .of_injective (Subalgebra.inclusion hST).toLinearMap (Subalgebra.inclusion_injective hST)

/-- Let `R` be a Noetherian domain with field of fractions `K`, let `F/K` be finite and `M/F` finite
and separable. If the integral closure of `R` in `F` is finite, then so is that in `M`. -/
private theorem module_finite_integralClosure_of_isSeparable (R K F M : Type*) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field F]
    [Algebra K F] [Algebra R F] [IsScalarTower R K F] [FiniteDimensional K F] [Field M]
    [Algebra F M] [Algebra R M] [IsScalarTower R F M] [FiniteDimensional F M]
    [Algebra.IsSeparable F M] (h : Module.Finite R (integralClosure R F)) :
    Module.Finite R (integralClosure R M) := by
  have : IsNoetherianRing (integralClosure R F) :=
    isNoetherianRing_iff.mpr (isNoetherian_of_tower R
      (inferInstance : IsNoetherian R (integralClosure R F)))
  have : IsFractionRing (integralClosure R F) F :=
    integralClosure.isFractionRing_of_finite_extension K F
  have : IsIntegrallyClosed (integralClosure R F) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : Module.Finite (integralClosure R F) (integralClosure (integralClosure R F) M) :=
    IsIntegralClosure.finite (integralClosure R F) F M _
  have hfin : Module.Finite R (integralClosure (integralClosure R F) M) :=
    Module.Finite.trans (integralClosure R F) _
  exact module_finite_of_le_subalgebra
    (T := (integralClosure (integralClosure R F) M).restrictScalars R)
    (fun _ hx ↦ IsIntegral.tower_top (A := integralClosure R F) hx) hfin

/-- A Noetherian domain `R` is N-2 if and only if its integral closure in every finite purely
inseparable extension of its field of fractions is a finite `R`-module. -/
@[stacks 032N, ega "0 23.1.2"]
theorem isJapaneseRing_iff_finite_integralClosure_isPurelyInseparable (R : Type u) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] :
    IsJapaneseRing R ↔
      ∀ (L : Type u) [Field L] [Algebra R L] [Algebra (FractionRing R) L]
        [IsScalarTower R (FractionRing R) L] [FiniteDimensional (FractionRing R) L]
        [IsPurelyInseparable (FractionRing R) L],
        Module.Finite R (integralClosure R L) := by
  refine ⟨fun hR L _ _ _ _ _ _ ↦ hR.finite L,
    fun h ↦ { finite := fun L _ _ _ _ hfin ↦ ?_ }⟩
  have : FiniteDimensional (FractionRing R) L := hfin
  have : IsScalarTower R (FractionRing R) (AlgebraicClosure L) :=
    IsScalarTower.to₁₂₄ R (FractionRing R) L (AlgebraicClosure L)
  set M := IntermediateField.normalClosure (FractionRing R) L (AlgebraicClosure L)
  set F := IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[FractionRing R] M))
  have : IsScalarTower R L M := IsScalarTower.to₁₃₄ R (FractionRing R) L M
  have : IsScalarTower R F M := IsScalarTower.to₁₃₄ R (FractionRing R) F M
  have : IsPurelyInseparable (FractionRing R) F := isPurelyInseparable_fixedField_top _ M
  have : Algebra.IsSeparable F M := FixedPoints.isSeparable _ M
  exact module_finite_integralClosure_of_injective (IsScalarTower.toAlgHom R L M)
    (algebraMap L M).injective
    (module_finite_integralClosure_of_isSeparable R (FractionRing R) F M (h F))

/-! ### Quasi-finite extensions -/

section QuasiFinite

attribute [local instance] FractionRing.liftAlgebra

/-- A domain that is finite over an N-2 domain that it contains is N-2. -/
private theorem isJapaneseRing_of_module_finite {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] [Module.Finite R S]
    (hR : IsJapaneseRing R) : IsJapaneseRing S := by
  refine { finite := fun L _ _ _ _ hfin ↦ ?_ }
  have : Module.Finite (FractionRing S) L := hfin
  -- `L` is an extension of `R` through `S`, and a finite extension of `Frac(R)`.
  let _ : Algebra R L := RingHom.toAlgebra ((algebraMap S L).comp (algebraMap R S))
  have : IsScalarTower R S L := .of_algebraMap_eq fun _ ↦ rfl
  have : FaithfulSMul S L := FaithfulSMul.trans S (FractionRing S) L
  have : FaithfulSMul R L := FaithfulSMul.trans R S L
  have : IsScalarTower R (FractionRing S) L := IsScalarTower.to₁₃₄ R S (FractionRing S) L
  have : Module.IsTorsionFree R S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (FaithfulSMul.algebraMap_injective R S)
  have : Module.Finite (FractionRing R) L := Module.Finite.trans (FractionRing S) L
  -- The integral closures of `R` and of `S` in `L` have the same elements.
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hset : ∀ x : L, x ∈ integralClosure S L ↔ x ∈ integralClosure R L := fun x ↦
    ⟨fun hx ↦ isIntegral_trans x hx, fun hx ↦ hx.tower_top⟩
  obtain ⟨t, ht⟩ : (Subalgebra.toSubmodule (integralClosure R L)).FG :=
    Module.Finite.iff_fg.mp (hR.finite L)
  have hB : (Subalgebra.toSubmodule (integralClosure S L)).FG := by
    refine ⟨t, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      exact (hset x).mpr (ht ▸ Submodule.subset_span hx :
        x ∈ Subalgebra.toSubmodule (integralClosure R L))
    · intro x hx
      have hx' : x ∈ Submodule.span R (t : Set L) := ht ▸ (hset x).mp hx
      exact Submodule.span_le_restrictScalars R S (t : Set L) hx'
  exact Module.Finite.iff_fg.mpr hB

/-- The map `S'_r → S_r` is compatible with the maps from `S'`. -/
private theorem awayMap_algebraMap {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (S' : Subalgebra R S) (r : S') (x : S') :
    Localization.awayMap S'.val.toRingHom r (algebraMap S' (Localization.Away r) x) =
      algebraMap S (Localization.Away ((r : S))) (S'.val x) :=
  IsLocalization.map_eq _ x

/-- Let `S' ⊆ S` be finite over an N-2 domain `R`, and `r ∈ S'` with `S'_r → S_r` bijective. Then
`S_r` is N-2. -/
private theorem isJapaneseRing_localizationAway_of_module_finite {R S : Type u} [CommRing R]
    [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] (S' : Subalgebra R S)
    [Module.Finite R S'] (r : S')
    (hr : Function.Bijective (Localization.awayMap S'.val.toRingHom r))
    [IsDomain (Localization.Away (r : S))] (hR : IsJapaneseRing R) :
    IsJapaneseRing (Localization.Away (r : S)) := by
  have hS' : IsJapaneseRing (S' : Type u) := isJapaneseRing_of_module_finite hR
  let _ : Algebra S' (Localization.Away (r : S)) :=
    RingHom.toAlgebra ((algebraMap S (Localization.Away (r : S))).comp S'.val.toRingHom)
  have : IsLocalization (Submonoid.powers r) (Localization.Away (r : S)) :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers r)
      { RingEquiv.ofBijective _ hr with commutes' := fun x ↦ awayMap_algebraMap S' r x }
  exact (isN1_and_isJapaneseRing_of_isLocalization (Submonoid.powers r)
    (Localization.Away (r : S))).2 hS'

/-- A domain `S` that is quasi-finite over a Noetherian N-2 domain `R ⊆ S` is N-2. -/
@[stacks 032I]
theorem isJapaneseRing_of_quasiFinite {R S : Type u} [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] [Algebra R S] [FaithfulSMul R S] [IsNoetherianRing R] [Algebra.FiniteType R S]
    [Algebra.QuasiFinite R S] (hR : IsJapaneseRing R) : IsJapaneseRing S := by
  -- The nonzero elements of `S` at which Zariski's main theorem holds with a module-finite
  -- subalgebra of `S`.
  set T : Set S := {g : S | g ≠ 0 ∧ ∃ S' : Subalgebra R S, ∃ _ : Module.Finite R S',
      ∃ hg : g ∈ S', Function.Bijective
        (Localization.awayMap S'.val.toRingHom (⟨g, hg⟩ : S'))}
  -- `T` generates the unit ideal: it meets the complement of every maximal ideal.
  have hspan : Ideal.span T = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have : m.IsPrime := hm.isPrime
    have : Algebra.QuasiFiniteAt R m := Algebra.QuasiFinite.instLocalization (R := R) m.primeCompl
    obtain ⟨S', hfg, r, hrm, hbij⟩ :=
      Algebra.ZariskisMainProperty.exists_fg_and_exists_notMem_and_awayMap_bijective
        (R := R) m (Algebra.ZariskisMainProperty.of_finiteType (R := R) m)
    have : Module.Finite R S' := ⟨(Submodule.fg_top _).mpr hfg⟩
    exact hrm (hle (Ideal.subset_span
      (⟨fun h ↦ hrm (h ▸ m.zero_mem), S', ‹Module.Finite R S'›, r.2, hbij⟩ : (r : S) ∈ T)))
  have : ∀ g : T, IsDomain (Localization.Away (g : S)) := fun g ↦
    IsLocalization.Away.isDomain (Localization.Away (g : S)) g.2.1
  refine (isN1_and_isJapaneseRing_of_localizationSpan T hspan
    (Rₚ := fun g : T ↦ Localization.Away (g : S))).2 fun g ↦ ?_
  obtain ⟨-, S', hfin, hg, hbij⟩ := g.2
  exact isJapaneseRing_localizationAway_of_module_finite S' ⟨(g : S), hg⟩ hbij hR

end QuasiFinite
