/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Preliminaries.CommutativeAlgebra.Kaehler.IntegralForms
public import Preliminaries.SheavesOnSpaces.DeRham.LogPoles.EquationDescent
public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.TorusForm.Character
public import SchemeTheory.ToricSchemes.TorusForm.Character.Defs
public import SchemeTheory.ToricSchemes.TorusForm.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Preliminaries.CommutativeAlgebra.LinearAlgebra.Determinant
import Preliminaries.CommutativeAlgebra.LinearAlgebra.FreeModule.LinearForm
import Preliminaries.CommutativeAlgebra.Localization.FractionRingOfLocalization
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.MapDomain

/-!
# The logarithmic volume form of a torus

Let `M` be a lattice with basis $u_1, …, u_d$, let `K` be the fraction field of $k[M]$, and
$β = \operatorname{dlog} χ^{u_1} ∧ … ∧ \operatorname{dlog} χ^{u_d}$.

## Main results

* `DCAG.Toric.torusForm_eq_or_eq_neg`: $β$ is independent of the basis up to the sign.
* `DCAG.Toric.torusForm_ne_zero`, `DCAG.Toric.exists_smul_torusForm`: $β$ is a basis
  of $Ω^d_{K/k}$.
* `DCAG.Toric.character_smul_torusForm_mem_integralForms`: $χ^u β$ is a form of a discrete
  valuation ring that contains enough characters.

## Tags

torus, character, logarithmic differential, discrete valuation ring
-/

@[expose] public section

open Module AddMonoidAlgebra IsDedekindDomain
open DCAG.LogPoles

universe u

namespace DCAG.Toric

variable (k K : Type u) [Field k] [Field K] {M : Type u} [AddCommGroup M] [Algebra k[M] K]
variable [Algebra k K]

/-- $\operatorname{dlog} χ^u = χ^{-u} d χ^u$. -/
theorem dlogCharacter_apply (u : M) : dlogCharacter k K u =
    (character k K (-u) : K) • KaehlerDifferential.D k K (character k K u) := by
  rw [character_neg]; rfl

variable {d : ℕ}

/-- $\operatorname{dlog} χ^{v_1} ∧ … ∧ \operatorname{dlog} χ^{v_d} = \det(v) β$. -/
theorem ιMulti_dlogCharacter (b : Basis (Fin d) ℤ M) (v : Fin d → M) :
    exteriorPower.ιMulti K d (fun i ↦ dlogCharacter k K (v i)) = b.det v • torusForm k K b := by
  let g : M [⋀^Fin d]→ₗ[ℤ] ⋀[K]^d Ω[K⁄k] :=
    { toFun v := exteriorPower.ιMulti K d (dlogCharacter k K ∘ v)
      map_update_add' v i x y := by
        simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
      map_update_smul' v i c x := by
        simp only [Function.comp_update, map_zsmul, ← Int.cast_smul_eq_zsmul K c,
          AlternatingMap.map_update_smul]
      map_eq_zero_of_eq' v i j h hij := (exteriorPower.ιMulti K d).map_eq_zero_of_eq _
        (congrArg (dlogCharacter k K) h) hij }
  exact AlternatingMap.apply_eq_det_smul b g v

/-- Another basis of `M` gives the form $β$ or $-β$. -/
theorem torusForm_eq_or_eq_neg (b b' : Basis (Fin d) ℤ M) :
    torusForm k K b' = torusForm k K b ∨ torusForm k K b' = -torusForm k K b := by
  have h : torusForm k K b' = b.det b' • torusForm k K b := ιMulti_dlogCharacter k K b b'
  rcases Int.isUnit_iff.1 (b.isUnit_det b') with h1 | h1 <;> rw [h1] at h <;> simp [h]

/-- The inclusion of the monoid of the exponents of the monomials into the lattice with the basis
`b`. -/
private noncomputable def exponentHom (b : Basis (Fin d) ℤ M) : (Fin d →₀ ℕ) →+ M where
  toFun x := ∑ j, x j • b j
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

private theorem injective_exponentHom (b : Basis (Fin d) ℤ M) :
    Function.Injective (exponentHom b) := fun x y h ↦ by
  ext j
  have h2 := b.ext_elem_iff.1 h
  simpa [exponentHom, ← natCast_zsmul, b.repr_sum_self, Finsupp.single_apply] using h2 j

/-- The ring $k[M]$ is the localization of the polynomial ring at the monomials. -/
private theorem isLocalization_exponentHom (b : Basis (Fin d) ℤ M) :
    letI := (mapDomainRingHom k (exponentHom b)).toAlgebra
    IsLocalization ((AddSubmonoid.toSubmonoid ⊤).map (of k (Fin d →₀ ℕ))) k[M] := by
  refine isLocalization_mapDomain (R := k) (exponentHom b) (injective_exponentHom b) ⊤
    (fun _ _ ↦ AddGroup.isAddUnit _) fun x ↦ ?_
  refine ⟨Finsupp.equivFunOnFinite.symm fun j ↦ (b.repr x j).toNat,
    Finsupp.equivFunOnFinite.symm fun j ↦ (-b.repr x j).toNat, trivial, b.ext_elem fun j ↦ ?_⟩
  simp [exponentHom, ← natCast_zsmul, Finsupp.single_apply]
  lia

variable [IsScalarTower k k[M] K] [IsFractionRing k[M] K]

/-- The logarithmic differentials of the characters of a basis of `M` form a basis of $Ω_{K/k}$, if
`K` is the fraction field of $k[M]$. -/
theorem exists_basis_eq_dlogCharacter (b : Basis (Fin d) ℤ M) :
    ∃ e : Basis (Fin d) K Ω[K⁄k], ∀ i, e i = dlogCharacter k K (b i) := by
  let f := exponentHom b
  let P := k[Fin d →₀ ℕ]
  let : Algebra P k[M] := (mapDomainRingHom k f).toAlgebra
  let T : Submonoid P := (AddSubmonoid.toSubmonoid ⊤).map (of k (Fin d →₀ ℕ))
  have h1 : IsLocalization T k[M] := isLocalization_exponentHom k b
  let : Algebra P K := ((algebraMap k[M] K).comp (algebraMap P k[M])).toAlgebra
  have : IsScalarTower P k[M] K := .of_algebraMap_eq' rfl
  have : IsScalarTower k P k[M] := .of_algebraMap_eq fun c ↦ by
    change _ = mapDomain f (single 0 c)
    simp
  have : IsScalarTower k P K := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k k[M] K, IsScalarTower.algebraMap_apply k P k[M]]
    rfl
  have : FaithfulSMul P K := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).2 ?_
    exact (IsFractionRing.injective k[M] K).comp (mapDomain_injective (injective_exponentHom b))
  have h2 : IsFractionRing P K := .of_isLocalization_of_isFractionRing (B := k[M]) T
  let e := (KaehlerDifferential.mvPolynomialBasis k (Fin d)).ofIsLocalizedModule K
    (nonZeroDivisors P) (KaehlerDifferential.map k k P K)
  refine ⟨e.unitsSMul fun i ↦ (character k K (b i))⁻¹, fun i ↦ ?_⟩
  have h3 : algebraMap P K (MvPolynomial.X i) = character k K (b i) := by
    change algebraMap k[M] K (mapDomain f (single (Finsupp.single i 1) 1)) = _
    simp [f, exponentHom, coe_character, Finsupp.single_apply]
  rw [Basis.unitsSMul_apply, Basis.ofIsLocalizedModule_apply,
    KaehlerDifferential.mvPolynomialBasis_apply]
  rw [KaehlerDifferential.map_D, h3]
  rfl

/-- The form $β$ is not zero. -/
theorem torusForm_ne_zero (b : Basis (Fin d) ℤ M) : torusForm k K b ≠ 0 := by
  obtain ⟨e, he⟩ := exists_basis_eq_dlogCharacter k K b
  intro h
  have h0 : exteriorPower.ιMulti K d = (0 : Ω[K⁄k] [⋀^Fin d]→ₗ[K] _) := by
    ext1 v
    rw [AlternatingMap.apply_eq_det_smul e, funext he]
    exact (congrArg _ h).trans (smul_zero _)
  have h1 : finrank K (⋀[K]^d Ω[K⁄k]) = 1 := by
    have : Module.Finite K Ω[K⁄k] := .of_basis e
    rw [exteriorPower.finrank_eq, finrank_eq_card_basis e, Fintype.card_fin, Nat.choose_self]
  have h2 := exteriorPower.ιMulti_span K d Ω[K⁄k]
  rw [h0] at h2
  have h3 : (⊥ : Submodule K (⋀[K]^d Ω[K⁄k])) = ⊤ := by
    rw [← h2, eq_comm, Submodule.span_eq_bot]
    rintro _ ⟨v, rfl⟩; rfl
  rw [← finrank_top, ← h3, finrank_bot] at h1
  exact zero_ne_one h1

/-- The form $β$ generates the vector space $Ω^d_{K/k}$. -/
theorem exists_smul_torusForm (b : Basis (Fin d) ℤ M) (ω : ⋀[K]^d Ω[K⁄k]) :
    ∃ f : K, f • torusForm k K b = ω := by
  obtain ⟨e, he⟩ := exists_basis_eq_dlogCharacter k K b
  have hω : ω ∈ Submodule.span K _ :=
    (exteriorPower.ιMulti_span K d Ω[K⁄k]).symm ▸ Submodule.mem_top
  rw [← Submodule.mem_span_singleton]
  refine Submodule.span_le.2 ?_ hω
  rintro _ ⟨v, rfl⟩
  rw [AlternatingMap.apply_eq_det_smul e, funext he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- $d χ^{v_1} ∧ … ∧ d χ^{v_d}
= χ^{v_1 + ⋯ + v_d} \operatorname{dlog} χ^{v_1} ∧ … ∧ \operatorname{dlog} χ^{v_d}$. -/
theorem ιMulti_D_character (v : Fin d → M) :
    exteriorPower.ιMulti K d (fun i ↦ KaehlerDifferential.D k K (character k K (v i))) =
      (character k K (∑ i, v i) : K) •
        exteriorPower.ιMulti K d fun i ↦ dlogCharacter k K (v i) := by
  have h (i) : KaehlerDifferential.D k K (character k K (v i)) =
      (character k K (v i) : K) • dlogCharacter k K (v i) := by
    rw [dlogCharacter_apply, smul_smul, ← Units.val_mul, ← character_add, add_neg_cancel,
      character_zero, Units.val_one, one_smul]
  simp_rw [h]
  rw [AlternatingMap.map_smul_univ, character_sum, Units.coe_prod]

section Map

variable {K' : Type u} [Field K'] [Algebra k[M] K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [IsScalarTower k[M] K K']

omit [Algebra k K] [IsScalarTower k k[M] K] [IsFractionRing k[M] K] [Algebra k K']
  [IsScalarTower k K K'] in
/-- The characters are compatible with extensions of the field. -/
theorem algebraMap_character (u : M) :
    algebraMap K K' (character k K u) = character k K' u := by
  rw [coe_character, coe_character, ← IsScalarTower.algebraMap_apply]

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- The form $β$ is compatible with extensions of the field. -/
theorem mapExteriorPower_torusForm (b : Basis (Fin d) ℤ M) :
    KaehlerDifferential.mapExteriorPower k K K' d (torusForm k K b) = torusForm k K' b := by
  rw [torusForm, KaehlerDifferential.mapExteriorPower_ιMulti, torusForm]
  congr 1
  funext i
  change KaehlerDifferential.map k k K K' (dlogCharacter k K (b i)) = dlogCharacter k K' (b i)
  rw [dlogCharacter_apply, dlogCharacter_apply, map_smul, KaehlerDifferential.map_D,
    ← algebraMap_smul K', algebraMap_character, algebraMap_character]

end Map

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- The form $c\, d χ^{v_1} ∧ … ∧ d χ^{v_d}$ is a form of the ring `R` if `c` and the $χ^{v_i}$ lie
in `R`. -/
theorem smul_ιMulti_D_character_mem {R : Type u} [CommRing R] [Algebra k R] [Algebra R K]
    [IsScalarTower k R K] {c : K} (hc : c ∈ Set.range (algebraMap R K)) {v : Fin d → M}
    (hv : ∀ i, (character k K (v i) : K) ∈ Set.range (algebraMap R K)) :
    c • exteriorPower.ιMulti K d (fun i ↦ KaehlerDifferential.D k K (character k K (v i))) ∈
      KaehlerDifferential.integralForms k R K d := by
  obtain ⟨c, rfl⟩ := hc
  choose x hx using hv
  rw [KaehlerDifferential.integralForms_eq_span, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, by simp only [hx]⟩)

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- The form $c\, a_1 d χ^{v_1} ∧ … ∧ a_d d χ^{v_d}$ is a form of the ring `R` if `c`, the `a_i` and
the $χ^{v_i}$ lie in `R`. -/
theorem smul_ιMulti_smul_D_character_mem {R : Type u} [CommRing R] [Algebra k R] [Algebra R K]
    [IsScalarTower k R K] {c : K} (hc : c ∈ Set.range (algebraMap R K)) {a : Fin d → K}
    (ha : ∀ i, a i ∈ Set.range (algebraMap R K)) {v : Fin d → M}
    (hv : ∀ i, (character k K (v i) : K) ∈ Set.range (algebraMap R K)) :
    c • exteriorPower.ιMulti K d
        (fun i ↦ a i • KaehlerDifferential.D k K (character k K (v i))) ∈
      KaehlerDifferential.integralForms k R K d := by
  rw [AlternatingMap.map_smul_univ, smul_smul]
  refine smul_ιMulti_D_character_mem k K ?_ hv
  exact (algebraMap R K).range.mul_mem hc ((algebraMap R K).range.prod_mem fun i _ ↦ ha i)

omit [Algebra k K] in
omit [IsFractionRing k[M] K] in
/-- The normalized valuation of a discrete valuation ring `R` with fraction field `K`, on the
characters: the linear form `u ↦ ord_R(χ^u)` on `M`. -/
theorem exists_linearMap_nonneg_iff (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R K] [IsFractionRing R K] :
    ∃ φ : M →ₗ[ℤ] ℤ, ∀ u, 0 ≤ φ u ↔ (character k K u : K) ∈ Set.range (algebraMap R K) := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hv (u : M) : v (character k K u) ≠ 0 := (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
  refine ⟨(AddMonoidHom.mk' (fun u ↦ -(v (character k K u)).log) fun u w ↦ ?_).toIntLinearMap,
    fun u ↦ ?_⟩
  · rw [character_add, Units.val_mul, map_mul, WithZero.log_mul (hv _) (hv _), neg_add]
  · change 0 ≤ -(v (character k K u)).log ↔ _
    rw [neg_nonneg, ← WithZero.log_one, WithZero.log_le_log (hv u) one_ne_zero]
    exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one, fun ⟨r, hr⟩ ↦
      hr ▸ HeightOneSpectrum.valuation_le_one _ r⟩

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- The logarithmic form of a basis of `M` in terms of the differentials of the characters. -/
private theorem torusForm_eq_ιMulti (b : Basis (Fin d) ℤ M) : torusForm k K b =
    exteriorPower.ιMulti K d fun i ↦
      (character k K (-b i) : K) • KaehlerDifferential.D k K (character k K (b i)) :=
  congrArg (exteriorPower.ιMulti K d) (funext fun i ↦ dlogCharacter_apply k K (b i))

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- If all characters lie in the ring `R`, then the $χ^u β$ are forms of `R`. -/
theorem character_smul_torusForm_mem_integralForms_of_forall_mem (b : Basis (Fin d) ℤ M)
    (R : Type u) [CommRing R] [Algebra k R] [Algebra R K] [IsScalarTower k R K]
    (h : ∀ u : M, (character k K u : K) ∈ Set.range (algebraMap R K)) (u : M) :
    (character k K u : K) • torusForm k K b ∈ KaehlerDifferential.integralForms k R K d := by
  rw [torusForm_eq_ιMulti]
  exact smul_ιMulti_smul_D_character_mem k K (h u) (fun _ ↦ h _) fun _ ↦ h _

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- Let `φ` be a linear form on `M` such that the ring `R` contains the characters $χ^v$ with
$φ(v) ≥ 0$.  Then $χ^u β$ is a form of `R` for every `u` with $φ(u) > 0$.

Let `a > 0` generate the image of `φ`.  For a basis with $φ(u_1) = a$ and $φ(u_i) = 0$ for
$i ≥ 2$, the form is, up to the sign,
$χ^{u - u_1} dχ^{u_1} ∧ \operatorname{dlog} χ^{u_2} ∧ …$, where $φ(u)$ is a positive multiple
of `a`. -/
theorem character_smul_torusForm_mem_integralForms_of_pos [Module.Free ℤ M] [Module.Finite ℤ M]
    (b : Basis (Fin d) ℤ M) (R : Type u) [CommRing R] [Algebra k R] [Algebra R K]
    [IsScalarTower k R K] {φ : M →ₗ[ℤ] ℤ}
    (hφ : ∀ u, 0 ≤ φ u → (character k K u : K) ∈ Set.range (algebraMap R K)) {u : M}
    (hu : 0 < φ u) :
    (character k K u : K) • torusForm k K b ∈ KaehlerDifferential.integralForms k R K d := by
  have h0 : φ ≠ 0 := fun h ↦ hu.ne' (by simp [h])
  obtain ⟨n, b', hpos, hzero⟩ := Module.exists_basis_forall_succ_eq_zero h0
  obtain rfl : d = n + 1 := by
    simpa using (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis b')
  have hle : φ (b' 0) ≤ φ u := by
    refine Int.le_of_dvd hu ?_
    rw [← b'.sum_repr u, map_sum, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, hzero i, smul_zero], add_zero, map_smul]
    exact dvd_mul_left _ _
  have key : (character k K u : K) • torusForm k K b' ∈
      KaehlerDifferential.integralForms k R K (n + 1) := by
    let a : Fin (n + 1) → K := Fin.cons 1 fun i ↦ (character k K (-b' i.succ) : K)
    have h1 : (character k K u : K) • torusForm k K b' = (character k K (u - b' 0) : K) •
        exteriorPower.ιMulti K (n + 1)
          (fun i ↦ a i • KaehlerDifferential.D k K (character k K (b' i))) := by
      rw [torusForm_eq_ιMulti, AlternatingMap.map_smul_univ, AlternatingMap.map_smul_univ,
        smul_smul, smul_smul, Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc,
        ← Units.val_mul, ← character_add, ← sub_eq_add_neg]
      simp [a]
    rw [h1]
    refine smul_ιMulti_smul_D_character_mem k K (hφ _ (by simpa using hle)) (fun i ↦ ?_)
      fun i ↦ hφ _ ?_
    · exact Fin.cases ⟨1, map_one _⟩ (fun i ↦ hφ _ (by rw [map_neg, hzero i, neg_zero])) i
    · exact Fin.cases hpos.le (fun i ↦ (hzero i).ge) i
  rcases torusForm_eq_or_eq_neg k K b b' with h | h
  · rwa [← h]
  · rw [h, smul_neg] at key
    exact (Submodule.neg_mem_iff _).1 key

omit [IsScalarTower k k[M] K] [IsFractionRing k[M] K] in
/-- Let `R` be a discrete valuation ring with fraction field `K` which contains the characters $χ^v$
for `v` in a submonoid `S` of `M`, and let `u` be an element of `M` whose multiples move every
element of `M` into `S`.  Then $χ^u β$ is a form of `R`.

The linear form $φ(u) = \operatorname{ord}(χ^u)$ is zero, and then all characters are units of `R`,
or it is positive at `u`. -/
theorem character_smul_torusForm_mem_integralForms [Module.Free ℤ M] [Module.Finite ℤ M]
    (b : Basis (Fin d) ℤ M) (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra k R] [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K] {S : AddSubmonoid M}
    (hS : ∀ u ∈ S, (character k K u : K) ∈ Set.range (algebraMap R K)) {u : M}
    (hu : ∀ u', ∃ n : ℕ, u' + n • u ∈ S) :
    (character k K u : K) • torusForm k K b ∈ KaehlerDifferential.integralForms k R K d := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_nonneg_iff k K (M := M) R
  rcases eq_or_ne φ 0 with rfl | h0
  · exact character_smul_torusForm_mem_integralForms_of_forall_mem k K b R
      (fun v ↦ (hφ v).1 le_rfl) u
  refine character_smul_torusForm_mem_integralForms_of_pos k K b R (fun v ↦ (hφ v).1) ?_
  obtain ⟨n, b', hpos, -⟩ := Module.exists_basis_forall_succ_eq_zero h0
  obtain ⟨m, hm⟩ := hu (-b' 0)
  have h1 := (hφ _).2 (hS _ hm)
  rw [map_add, map_neg, map_nsmul, nsmul_eq_mul] at h1
  by_contra! h
  nlinarith

end DCAG.Toric
