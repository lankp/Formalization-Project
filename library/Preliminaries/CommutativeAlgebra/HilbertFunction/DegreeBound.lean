/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HilbertFunction/DegreeBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.HilbertFunction.AdmissibleModule
public import Preliminaries.CommutativeAlgebra.HilbertFunction.PolynomialQuotient

/-!
# The Hilbert function of a graded quotient of a polynomial ring: the bound of the degree

## Main results

* `DCAG.HilbertFunction.PolynomialQuotient.isNumericalPolynomial_hilbertFunction`: for a homogeneous
  ideal `I` of `k[X_1, …, X_d]` the Hilbert function of the quotient is a numerical polynomial.
-/

@[expose] public section

universe u

namespace DCAG.HilbertFunction.PolynomialQuotient

variable {k : Type*} [Field k] {d : ℕ}

/-- Rank–nullity for the restriction of a linear map to a finite-dimensional submodule `P`:
`dim π(P) + dim (P ∩ ker π) = dim P`. -/
private theorem finrank_map_add_finrank_comap_ker {M N : Type*} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (π : M →ₗ[k] N) (P : Submodule k M) [Module.Finite k P] :
    Module.finrank k (P.map π) + Module.finrank k ((LinearMap.ker π).comap P.subtype) =
      Module.finrank k P := by
  have := LinearMap.finrank_range_add_finrank_ker (π.submoduleMap P)
  rwa [LinearMap.range_eq_top.mpr (π.submoduleMap_surjective P), finrank_top,
    LinearMap.ker_submoduleMap] at this

/-- For a graded module `A` over `k[X_1, …, X_{d+1}]` the cokernel of multiplication by the last
variable is a finitely generated graded module over `k[X_1, …, X_d]`, and its part of degree `n ≥ 1`
has the dimension of the cokernel of `mulXLastDeg A (n - 1)`. -/
theorem exists_cokernel_admissible {d : ℕ} (A : AdmissibleGradedModule k (d + 1)) :
    ∃ Cmod : AdmissibleGradedModule k d,
      ∀ n : ℕ,
        1 ≤ n →
          Cmod.hilb n =
            (Module.finrank k (A.Mgr n) : ℤ) -
              (Module.finrank k (LinearMap.range (mulXLastDeg A (n - 1))) : ℤ) := by
  let _ := A.decomposition
  let P := LinearMap.range (LinearMap.lsmul (MvPolynomial (Fin (d + 1)) k) A.M
    (MvPolynomial.X (Fin.last d)))
  let φ : A.M →ₗ[k] A.M ⧸ P := P.mkQ.restrictScalars k
  have hker : LinearMap.ker φ = LinearMap.range (mulXLast A) :=
    Submodule.ext fun x ↦ Submodule.Quotient.mk_eq_zero P
  have := A.fg
  have : ∀ n, Module.Finite k (A.Mgr n) := A.finite
  obtain ⟨B, hB⟩ := exists_admissible_of_X_last_smul_eq_zero (N := A.M ⧸ P)
    (fun x ↦ by
      obtain ⟨x, rfl⟩ := P.mkQ_surjective x
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero P).mpr ⟨x, rfl⟩)
    (fun n ↦ (A.Mgr n).map φ)
    (Submodule.iSupIndep_map_of_isHomogeneous_ker φ (hker ▸
      DirectSum.isHomogeneous_range A.Mgr A.Mgr (mulXLast A) (mulXLast_mem A)))
    (by rw [← Submodule.map_iSup, A.iSup_eq, Submodule.map_top]
        exact LinearMap.range_eq_top.mpr P.mkQ_surjective)
    (fun n ↦ inferInstance) (by rintro i n _ ⟨x, hx, rfl⟩; exact ⟨_, A.smul_mem i n x hx, rfl⟩)
  refine ⟨B, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcomap : (LinearMap.ker φ).comap (A.Mgr (m + 1)).subtype =
      LinearMap.range (mulXLastDeg A m) := by
    refine Submodule.map_injective_of_injective (A.Mgr (m + 1)).injective_subtype ?_
    rw [Submodule.map_comap_subtype, hker, inf_comm, DirectSum.range_inf_eq_map A.Mgr A.Mgr
      (mulXLast A) (mulXLast_mem A) (add_left_injective 1), ← LinearMap.range_comp,
      mulXLastDeg, LinearMap.subtype_comp_restrict, LinearMap.range_domRestrict]
  rw [hB, ← finrank_map_add_finrank_comap_ker φ (A.Mgr (m + 1)), hcomap, Nat.add_sub_cancel]
  simp

/-- Rank–nullity for multiplication by the last variable: the kernel and cokernel are
admissible graded modules over `d` variables whose Hilbert functions compute the first
difference of the Hilbert function of `A`. -/
theorem exists_kernel_cokernel_firstDifference {d : ℕ} (A : AdmissibleGradedModule k (d + 1)) :
    ∃ (Kmod Cmod : AdmissibleGradedModule k d),
      ∀ n : ℕ, 1 ≤ n → A.hilb n - A.hilb (n - 1) = Cmod.hilb n - Kmod.hilb (n - 1) := by
  obtain ⟨Kmod, hK⟩ := exists_kernel_admissible A
  obtain ⟨Cmod, hC⟩ := exists_cokernel_admissible A
  refine ⟨Kmod, Cmod, fun n hn ↦ ?_⟩
  have := A.finite (n - 1)
  rw [hK, hC n hn, AdmissibleGradedModule.hilb, AdmissibleGradedModule.hilb,
    ← (mulXLastDeg A (n - 1)).finrank_range_add_finrank_ker]
  push_cast
  ring

/-- The Hilbert function of any admissible graded `S^{(d)}`-module is a `ℕ`-indexed numerical
polynomial. -/
theorem isNumericalPolynomial_hilb :
    ∀ (d : ℕ) (A : AdmissibleGradedModule k d), IsNumericalPolynomial A.hilb := by
  intro d
  induction d with
  | zero =>
    intro A
    exact
      IsNumericalPolynomial.congr (AdmissibleGradedModule.hilb_eventually_eq_zero A)
        (by simpa using (isNumericalPolynomial_binomial_sum 0 (fun _ ↦ 0)))
  | succ d ih =>
    intro A
    obtain ⟨Kmod, Cmod, hid⟩ := exists_kernel_cokernel_firstDifference A
    have hK : IsNumericalPolynomial Kmod.hilb := ih Kmod
    have hC : IsNumericalPolynomial Cmod.hilb := ih Cmod
    have hdiff : IsNumericalPolynomial (fun n ↦ Cmod.hilb n - Kmod.hilb (n - 1)) :=
      IsNumericalPolynomial.sub hC (IsNumericalPolynomial.comp_sub_one hK)
    have hAdiff : IsNumericalPolynomial (fun n ↦ A.hilb n - A.hilb (n - 1)) := by
      refine IsNumericalPolynomial.congr ?_ hdiff
      rw [Filter.eventually_atTop]
      exact ⟨1, fun n hn ↦ hid n hn⟩
    exact isNumericalPolynomial_of_difference A.hilb hAdiff

/-- The homogeneous polynomials of degree `n` form a finite-dimensional space. -/
private instance finite_gradedPieceS (n : ℕ) : Module.Finite k (gradedPieceS k d n) :=
  have h : gradedPieceS k d n ≤ MvPolynomial.restrictTotalDegree (Fin d) k n := fun _ hp ↦
    (MvPolynomial.mem_restrictTotalDegree ..).mpr (MvPolynomial.IsHomogeneous.totalDegree_le hp)
  Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

/-- For a homogeneous ideal `I ⊆ S = k[X_1..X_d]`, the quotient `S/I` with its quotient grading is
an admissible graded `S`-module whose generalized Hilbert function agrees with
`hilbertFunction I`. -/
theorem exists_admissible_of_ideal (I : Ideal (MvPolynomial (Fin d) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I) :
    ∃ A : AdmissibleGradedModule k d, ∀ n : ℕ, A.hilb n = (hilbertFunction I n : ℤ) := by
  let φ : MvPolynomial (Fin d) k →ₗ[k] MvPolynomial (Fin d) k ⧸ I := (Ideal.Quotient.mkₐ k I)
  have hker : LinearMap.ker φ = I.restrictScalars k :=
    Submodule.ext fun x ↦ Ideal.Quotient.eq_zero_iff_mem
  have hS := DirectSum.Decomposition.isInternal (MvPolynomial.homogeneousSubmodule (Fin d) k)
  refine ⟨{
    M := MvPolynomial (Fin d) k ⧸ I
    Mgr n := (gradedPieceS k d n).map φ
    iSupIndep := Submodule.iSupIndep_map_of_isHomogeneous_ker
      (ℳ := MvPolynomial.homogeneousSubmodule (Fin d) k) φ (hker ▸ hI_hom)
    iSup_eq := by
      rw [← Submodule.map_iSup]
      exact (congrArg (Submodule.map φ) hS.submodule_iSup_eq_top).trans
        ((Submodule.map_top φ).trans (LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective))
    finite n := inferInstance
    smul_mem := by
      rintro i n _ ⟨x, hx, rfl⟩
      exact ⟨MvPolynomial.X i * x,
        add_comm 1 n ▸ (MvPolynomial.isHomogeneous_X k i).mul hx, map_mul (Ideal.Quotient.mk I) _ _⟩
    fg := inferInstance }, fun n ↦ ?_⟩
  have hcomap : (LinearMap.ker φ).comap (gradedPieceS k d n).subtype =
      (gradedPieceI I n).comap (gradedPieceS k d n).subtype := by
    rw [hker, gradedPieceI, Submodule.comap_inf, Submodule.comap_subtype_self, inf_top_eq]
  have h := finrank_map_add_finrank_comap_ker φ (gradedPieceS k d n)
  have hI : Module.finrank k ((gradedPieceI I n).comap (gradedPieceS k d n).subtype) =
      Module.finrank k (gradedPieceI I n) :=
    (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq
  rw [hcomap, hI] at h
  rw [AdmissibleGradedModule.hilb, hilbertFunction, ← h, Nat.add_sub_cancel]

/-- The first difference of the Hilbert function of `S/I` is a `ℕ`-indexed numerical polynomial. -/
theorem isNumericalPolynomial_hilbertFunction_sub
    (I : Ideal (MvPolynomial (Fin d) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I) :
    IsNumericalPolynomial
      (fun n : ℕ ↦ (hilbertFunction I n : ℤ) - (hilbertFunction I (n - 1) : ℤ)) := by
  -- Realize `hilbertFunction I` as the Hilbert function of an admissible graded module.
  obtain ⟨A, hA⟩ := exists_admissible_of_ideal I hI_hom
  -- `hilbertFunction I` is a numerical polynomial by the generalized induction.
  have hHil : IsNumericalPolynomial (fun n : ℕ ↦ (hilbertFunction I n : ℤ)) :=
    (isNumericalPolynomial_hilb d A).congr
      (Filter.Eventually.of_forall fun n ↦ (hA n).symm)
  simpa using hHil.sub hHil.comp_sub_one

/-- The Hilbert function of `S ⧸ I` for a homogeneous ideal `I`, as a function of a natural
number argument, is a numerical polynomial. -/
theorem isNumericalPolynomial_hilbertFunction (I : Ideal (MvPolynomial (Fin d) k))
    (hI_hom : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) k) I) :
    IsNumericalPolynomial (fun n : ℕ ↦ (hilbertFunction I n : ℤ)) := by
  exact
    isNumericalPolynomial_of_difference (fun n : ℕ ↦ (hilbertFunction I n : ℤ))
      (isNumericalPolynomial_hilbertFunction_sub I hI_hom)

end DCAG.HilbertFunction.PolynomialQuotient
