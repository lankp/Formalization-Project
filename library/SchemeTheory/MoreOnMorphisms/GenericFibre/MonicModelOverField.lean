/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/MonicModelOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.AbsolutelyIrreducible
public import SchemeTheory.MoreOnMorphisms.GenericFibre.MonicDescent
public import SchemeTheory.MoreOnMorphisms.GenericFibre.SeparatingBasis
import SchemeTheory.MoreOnMorphisms.GenericFibre.IntegralModel

/-!
# A hypersurface model of a geometrically integral function field, monic over a domain

Let `A` be a domain with fraction field `K`, and let `L/K` be a finitely generated, geometrically
reduced field extension such that `L ⊗[K] K̄` is a domain. Then `L` is generated over `K` by
elements `v₀, …, vₙ` such that the kernel of the evaluation `K[x₀, …, xₙ] ⟶ L` at `v` is generated
by a polynomial with coefficients in `A` which is monic in the last variable.

The first `n` generators form a separating transcendence basis. The last one is a multiple of a
primitive element which is integral over `A[x₀, …, xₙ₋₁]`, and the equation is its minimal
polynomial.

## Main results

* `Algebra.exists_monic_mvPolynomial_model_of_isDomain_tensor`

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors

open MvPolynomial

universe u v w

namespace Algebra

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Let `K[x]` be a polynomial ring in finitely many variables over the field of fractions `K` of
`A`, contained in a field `L`. An algebraic element `z` of `L` has a multiple `c z`, with `c ≠ 0` in
`K[x]`, which is a root of a monic polynomial over `A[x]` generating the relations of `c z` over
`K[x]`. -/
private theorem exists_monic_ker_aeval_smul (A : Type u) [CommRing A] [IsDomain A] {K : Type u}
    [Field K] [Algebra A K] [IsFractionRing A K] {L : Type v} [Field L] {r : ℕ}
    [Algebra (MvPolynomial (Fin r) K) L] [FaithfulSMul (MvPolynomial (Fin r) K) L] {z : L}
    (hz : IsAlgebraic (MvPolynomial (Fin r) K) z) :
    ∃ (c : MvPolynomial (Fin r) K) (Q : Polynomial (MvPolynomial (Fin r) A)), c ≠ 0 ∧ Q.Monic ∧
      RingHom.ker (Polynomial.aeval (R := MvPolynomial (Fin r) K) (c • z)).toRingHom =
        Ideal.span {Q.map (MvPolynomial.map (algebraMap A K))} := by
  have : Module.IsTorsionFree (MvPolynomial (Fin r) K) L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  obtain ⟨c, hc0, hc⟩ := hz.exists_integral_multiple
  -- Clear the denominators of the minimal polynomial of `c z` by a second multiple.
  have hlifts := IsLocalization.scaleRoots_commonDenom_mem_lifts (A⁰.map (C (σ := Fin r)))
    (minpoly (MvPolynomial (Fin r) K) (c • z))
    (by rw [(minpoly.monic hc).leadingCoeff]; exact one_mem _)
  obtain ⟨a, ha, haC⟩ := Submonoid.mem_map.1
    (IsLocalization.commonDenom (A⁰.map (C (σ := Fin r)))
      (minpoly (MvPolynomial (Fin r) K) (c • z)).support
      (minpoly (MvPolynomial (Fin r) K) (c • z)).coeff).property
  have ha0 : (C (algebraMap A K a) : MvPolynomial (Fin r) K) ≠ 0 := by
    simpa [IsFractionRing.to_map_eq_zero_iff] using mem_nonZeroDivisors_iff_ne_zero.1 ha
  rw [← haC, MvPolynomial.algebraMap_def, MvPolynomial.map_C,
    ← IsIntegrallyClosed.minpoly_smul ha0 hc, smul_smul] at hlifts
  have hint : IsIntegral (MvPolynomial (Fin r) K) ((C (algebraMap A K a) * c) • z) := by
    rw [← smul_smul]
    exact hc.smul _
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts (minpoly.monic hint)
  exact ⟨_, Q, mul_ne_zero ha0 hc0, hQm, hQ ▸ minpoly.ker_eval hint⟩

/-- If `v₀, …, vᵣ` generate `L` over `K`, so do `v₀, …, vᵣ₋₁` and `c vᵣ`, for a nonzero polynomial
`c` in `v₀, …, vᵣ₋₁`. -/
private theorem adjoin_range_snoc_smul {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {r : ℕ} (v : Fin (r + 1) → L) (hv : IntermediateField.adjoin K (Set.range v) = ⊤)
    {c : MvPolynomial (Fin r) K} (hc : aeval (fun i : Fin r ↦ v i.castSucc) c ≠ 0) :
    IntermediateField.adjoin K (Set.range (Fin.snoc (α := fun _ ↦ L) (fun i : Fin r ↦ v i.castSucc)
      (aeval (fun i : Fin r ↦ v i.castSucc) c * v (Fin.last r)))) = ⊤ := by
  set w : Fin (r + 1) → L := Fin.snoc (fun i : Fin r ↦ v i.castSucc)
    (aeval (fun i : Fin r ↦ v i.castSucc) c * v (Fin.last r)) with hw
  have hmem (i : Fin r) : v i.castSucc ∈ IntermediateField.adjoin K (Set.range w) :=
    IntermediateField.subset_adjoin K _ ⟨i.castSucc, by simp [hw]⟩
  have hcmem : aeval (fun i : Fin r ↦ v i.castSucc) c ∈ IntermediateField.adjoin K (Set.range w) :=
    (Algebra.adjoin_le (S := (IntermediateField.adjoin K (Set.range w)).toSubalgebra)
      (Set.range_subset_iff.2 hmem)) (by
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨c, rfl⟩)
  rw [← top_le_iff, ← hv, IntermediateField.adjoin_le_iff]
  rintro - ⟨i, rfl⟩
  induction i using Fin.lastCases with
  | last =>
    have h : v (Fin.last r) = w (Fin.last r) / aeval (fun i : Fin r ↦ v i.castSucc) c := by
      rw [hw, Fin.snoc_last, mul_div_cancel_left₀ _ hc]
    exact h ▸ div_mem (IntermediateField.subset_adjoin K _ ⟨_, rfl⟩) hcmem
  | cast j => exact hmem j

/-- Let `L` be generated over `K` by a family `v`, and let the ideal `I` be the kernel of evaluation
at `v`. Then `L` is a field of fractions of `K[xᵢ] ⧸ I`, by the map induced by evaluation at `v`. -/
private theorem isFractionRing_of_comp_mkₐ_eq_aeval {K : Type u} [Field K] {L : Type v} [Field L]
    [Algebra K L] {ι : Type*} (v : ι → L) (hv : IntermediateField.adjoin K (Set.range v) = ⊤)
    {I : Ideal (MvPolynomial ι K)} (hker : RingHom.ker (aeval (R := K) v).toRingHom = I)
    (φ : (MvPolynomial ι K ⧸ I) →ₐ[K] L) (hφ : φ.comp (Ideal.Quotient.mkₐ K I) = aeval v) :
    letI := φ.toRingHom.toAlgebra
    IsFractionRing (MvPolynomial ι K ⧸ I) L := by
  let := φ.toRingHom.toAlgebra
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun x hx ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hker.le ((DFunLike.congr_fun hφ p).symm.trans hx))
  have : FaithfulSMul (MvPolynomial ι K ⧸ I) L :=
    (faithfulSMul_iff_algebraMap_injective _ L).2 hinj
  exact .of_adjoin_eq_top_of_isFractionRing (A := K) (K := K) v hv
    (fun a ↦ ⟨_, φ.commutes a⟩) (Set.range_subset_iff.2 fun i ↦
      ⟨Ideal.Quotient.mk _ (X i), (DFunLike.congr_fun hφ (X i)).trans (aeval_X v i)⟩)

/-- The inverse of `finLastEquiv` commutes with a change of the coefficients. -/
private theorem finLastEquiv_symm_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {r : ℕ}
    (Q : Polynomial (MvPolynomial (Fin r) A)) :
    (finLastEquiv B r).symm (Q.map (MvPolynomial.map f)) = ((finLastEquiv A r).symm Q).map f := by
  rw [AlgEquiv.symm_apply_eq, MvPolynomial.map_finLastEquiv, AlgEquiv.apply_symm_apply]

/-- Let `A` be a domain with fraction field `K`, let `L` be a finitely generated field extension of
`K` which is geometrically reduced over `K`, and let `K̄` be a field extension of `K` such that `L
⊗[K] K̄` is a domain. Then there are a natural number `n`, a family `v : Fin (n + 1) → L` generating
`L` over `K`, and a `P : MvPolynomial (Fin (n + 1)) A` which is monic in the last variable and
irreducible over `K̄`, and whose image in `K[xᵢ]` generates the kernel of evaluation at `v`. So `L`
is a field of fractions of `K[xᵢ] ⧸ (P)`. -/
theorem exists_monic_mvPolynomial_model_of_isDomain_tensor (A : Type u) [CommRing A] [IsDomain A]
    (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] (L : Type v) [Field L]
    [Algebra K L] [Algebra.EssFiniteType K L] [Algebra.IsGeometricallyReduced K L]
    (Kbar : Type w) [Field Kbar] [Algebra K Kbar] (hL : IsDomain (L ⊗[K] Kbar)) :
    ∃ (n : ℕ) (v : Fin (n + 1) → L) (P : MvPolynomial (Fin (n + 1)) A),
      IntermediateField.adjoin K (Set.range v) = ⊤ ∧
      (finLastEquiv A n P).Monic ∧
      RingHom.ker (aeval v : MvPolynomial (Fin (n + 1)) K →ₐ[K] L).toRingHom =
          Ideal.span {P.map (algebraMap A K)} ∧
      Irreducible (P.map ((algebraMap K Kbar).comp (algebraMap A K))) ∧
      ∀ φ : (MvPolynomial (Fin (n + 1)) K ⧸ Ideal.span {P.map (algebraMap A K)}) →ₐ[K] L,
        φ.comp (Ideal.Quotient.mkₐ K (Ideal.span {P.map (algebraMap A K)})) =
            (aeval v : MvPolynomial (Fin (n + 1)) K →ₐ[K] L) →
          letI := φ.toRingHom.toAlgebra
          IsFractionRing (MvPolynomial (Fin (n + 1)) K ⧸
            Ideal.span {P.map (algebraMap A K)}) L := by
  obtain ⟨r, v, -, htr, hv, -⟩ := Algebra.exists_trdeg_primitive_separating_transcendence_basis K L
  have hind := htr.1
  let θ : MvPolynomial (Fin r) K →ₐ[K] L := aeval fun i ↦ v i.castSucc
  have hθ : Function.Injective θ := algebraicIndependent_iff_injective_aeval.2 hind
  let := θ.toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin r) K) L := .of_algebraMap_eq fun c ↦ (θ.commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin r) K) L := (faithfulSMul_iff_algebraMap_injective _ _).2 hθ
  have halg : IsAlgebraic (MvPolynomial (Fin r) K) (v (Fin.last r)) :=
    (htr.isAlgebraic.isAlgebraic (v (Fin.last r))).of_ringHom_of_comp_eq hind.aevalEquiv
      (RingHom.id L) hind.aevalEquiv.surjective Function.injective_id
      (RingHom.ext fun p ↦ hind.algebraMap_aevalEquiv p)
  obtain ⟨c, Q, hc, hQ, hker⟩ := exists_monic_ker_aeval_smul A halg
  let w : Fin (r + 1) → L := Fin.snoc (fun i : Fin r ↦ v i.castSucc) (θ c * v (Fin.last r))
  let P := (finLastEquiv A r).symm Q
  have hmap : _ = P.map (algebraMap A K) := finLastEquiv_symm_map (algebraMap A K) Q
  have hw : RingHom.ker (aeval (R := K) w).toRingHom = Ideal.span {P.map (algebraMap A K)} := by
    refine hmap ▸ MvPolynomial.ker_aeval_eq_span_finLastEquiv_symm w (fun i ↦ ?_) ?_
    · exact (aeval_X _ i).trans (Fin.snoc_castSucc (α := fun _ ↦ L) (θ c * v (Fin.last r))
        (fun i : Fin r ↦ v i.castSucc) i).symm
    · rwa [show w (Fin.last r) = c • v (Fin.last r) from
        Fin.snoc_last (α := fun _ ↦ L) (θ c * v (Fin.last r)) (fun i : Fin r ↦ v i.castSucc)]
  have hvw := adjoin_range_snoc_smul v hv ((map_ne_zero_iff θ hθ).2 hc)
  refine ⟨r, w, P, hvw, (AlgEquiv.apply_symm_apply (finLastEquiv A r) Q).symm ▸ hQ, hw, ?_,
    fun φ hφ ↦ isFractionRing_of_comp_mkₐ_eq_aeval w hvw hw φ hφ⟩
  rw [← MvPolynomial.map_map]
  refine MvPolynomial.irreducible_map_of_isDomain_tensor hL ?_
    (Ideal.Quotient.liftₐ _ (aeval w) fun _ h ↦ RingHom.mem_ker.1 (hw.ge h))
    (RingHom.lift_injective_of_ker_le_ideal _ _ hw.le)
  exact hmap ▸ (map_ne_zero_iff _ (finLastEquiv K r).symm.injective).2 (hQ.map _).ne_zero

end Algebra
