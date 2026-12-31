/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/FiniteFreeComplex/TrivialIsoOfExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.BoundedFreeComplex
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Preliminaries.Tags.EgaSgaAttribute
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Exact complexes over a local ring of depth zero

## Main results

* `LinearMap.exists_leftInverse_of_maximalIdeal_mem_associatedPrimes`: over a Noetherian local ring
  of depth zero, an injective map of finite free modules has a retraction.
* `exists_trivial_iso_of_exact`: over such a ring, a bounded complex of finite free modules which is
  exact in positive degrees is a direct sum of trivial complexes.

## References

* [Stacks Project, Tag 00MY](https://stacks.math.columbia.edu/tag/00MY)
-/

@[expose] public section

open IsLocalRing Module

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- Let `R` be a Noetherian local ring whose maximal ideal is an associated prime. An injective map
of finite free `R`-modules has a retraction. -/
theorem LinearMap.exists_leftInverse_of_maximalIdeal_mem_associatedPrimes
    (hdepth : maximalIdeal R ∈ associatedPrimes R R) {M N : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N]
    [Module.Finite R N] (l : M →ₗ[R] N) (hl : Function.Injective l) :
    ∃ l', l' ∘ₗ l = LinearMap.id := by
  obtain ⟨-, x, hx⟩ := isAssociatedPrime_iff.1 hdepth
  have hmul {r : R} : r ∈ maximalIdeal R ↔ x * r = 0 := by
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul, mul_comm]
  have hker (Q : Type _) [AddCommGroup Q] [Module R Q] :
      LinearMap.ker (TensorProduct.mk R (ResidueField R) Q 1) = maximalIdeal R • ⊤ :=
    LinearMap.ker_tensorProductMk Q (I := maximalIdeal R)
  rw [split_injective_iff_lTensor_residueField_injective, injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨v, rfl⟩ := TensorProduct.mk_surjective R M (ResidueField R) residue_surjective z
  have h : l v ∈ maximalIdeal R • (⊤ : Submodule R N) := by
    rw [← LinearMap.ker_tensorProductMk]
    exact hz
  have hxv : x • v = 0 := hl <| by
    rw [map_smul, map_zero]
    refine Submodule.smul_induction_on h (fun r hr n _ ↦ ?_) fun a b ha hb ↦ ?_
    · rw [smul_smul, hmul.1 hr, zero_smul]
    · rw [smul_add, ha, hb, add_zero]
  change v ∈ LinearMap.ker (TensorProduct.mk R (ResidueField R) M 1)
  rw [hker, ← (Free.chooseBasis R M).sum_repr v]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hmul.2 ?_) trivial
  rw [← smul_eq_mul, ← Finsupp.smul_apply, ← map_smul, hxv, map_zero, Finsupp.zero_apply]

/-- A direct summand of a finite free module over a local ring is free. -/
private theorem Submodule.free_of_isCompl {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {p q : Submodule R M} (h : IsCompl p q) :
    Module.Free R p := by
  have := Projective.of_split p.subtype (p.projectionOnto q h)
    (LinearMap.ext fun x ↦ Submodule.projectionOnto_apply_left h x)
  exact free_of_flat_of_isLocalRing

namespace BoundedFreeComplex

/-- Let `R` be a Noetherian local ring whose maximal ideal is an associated prime, and `C` an exact
complex. The image of every differential of `C` is a direct summand. -/
private theorem exists_isCompl_range (hdepth : maximalIdeal R ∈ associatedPrimes R R)
    (C : BoundedFreeComplex R) (hC : C.Exact) (i : ℕ) :
    ∃ W, IsCompl (LinearMap.range (C.φ i).toLin') W := by
  obtain hi | hi := lt_or_ge C.e i
  · rw [range_eq_bot_of_zero_source (C.length _ (by lia))]
    exact ⟨⊤, isCompl_bot_top⟩
  · obtain ⟨W, hc⟩ := exists_isCompl_range hdepth C hC (i + 1)
    rw [← hC i hi] at hc
    let g := (C.φ i).toLin' ∘ₗ W.subtype
    have hg : LinearMap.range g = LinearMap.range (C.φ i).toLin' := by
      rw [LinearMap.range_comp, Submodule.range_subtype, ← Submodule.map_top (C.φ i).toLin',
        ← hc.sup_eq_top, Submodule.map_sup, (LinearMap.le_ker_iff_map ..).1 le_rfl, bot_sup_eq]
    have hinj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ← Submodule.disjoint_iff_comap_eq_bot]
      exact hc.disjoint.symm
    have := Submodule.free_of_isCompl hc.symm
    obtain ⟨l, hl⟩ := g.exists_leftInverse_of_maximalIdeal_mem_associatedPrimes hdepth hinj
    replace hl : ∀ w, l (g w) = w := LinearMap.congr_fun hl
    refine hg ▸ ⟨LinearMap.ker l, Submodule.disjoint_def.2 ?_, codisjoint_iff.2 ?_⟩
    · rintro _ ⟨w, rfl⟩ hw
      rw [← hl w, LinearMap.mem_ker.1 hw, map_zero]
    · refine eq_top_iff.2 fun x _ ↦ Submodule.mem_sup.2 ⟨g (l x), ⟨_, rfl⟩, x - g (l x), ?_, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hl, sub_self]
      · rw [add_sub_cancel]
termination_by C.e + 1 - i

/-- Let `R` be a Noetherian local ring whose maximal ideal is an associated prime, and `C` an exact
complex. There are numbers `r i`, `s i` and bases `b i` of `R^{n_i}` indexed by
`Fin (r i) ⊕ Fin (s i)`, with `s (i + 1) = r i`, such that the differentials kill the first part of
`b (i + 1)` and send its second part to the first part of `b i`. -/
private theorem exists_adapted_basis (hdepth : maximalIdeal R ∈ associatedPrimes R R)
    (C : BoundedFreeComplex R) (hC : C.Exact) :
    ∃ (r s : ℕ → ℕ) (hs : ∀ i, s (i + 1) = r i)
      (b : ∀ i, Basis (Fin (r i) ⊕ Fin (s i)) R (Fin (C.n i) → R)),
      (∀ i j, (C.φ i).toLin' (b (i + 1) (.inl j)) = 0) ∧
        ∀ i j, (C.φ i).toLin' (b (i + 1) (.inr j)) = b i (.inl (j.cast (hs i))) := by
  choose W hW using C.exists_isCompl_range hdepth hC
  have hfr i := Submodule.free_of_isCompl (hW i)
  have hfw i := Submodule.free_of_isCompl (hW i).symm
  let b i := finBasis R (LinearMap.range (C.φ i).toLin')
  have hker i : LinearMap.ker (C.φ i).toLin' = LinearMap.range (C.φ (i + 1)).toLin' := by
    obtain hi | hi := lt_or_ge C.e i
    · have : IsEmpty (Fin (C.n (i + 1))) := by
        rw [C.length _ (by lia)]
        infer_instance
      exact Subsingleton.elim _ _
    · exact hC i hi
  let e i : W (i + 1) ≃ₗ[R] LinearMap.range (C.φ i).toLin' :=
    LinearMap.kerComplementEquivRange _ (hker i ▸ (hW (i + 1)).symm)
  have he i (w : W (i + 1)) : (e i w : Fin (C.n i) → R) = (C.φ i).toLin' w := rfl
  let s : ℕ → ℕ := fun i ↦ i.casesOn (finrank R (W 0)) fun i ↦
    finrank R (LinearMap.range (C.φ i).toLin')
  let w : ∀ i, Basis (Fin (s i)) R (W i) := fun i ↦ i.casesOn (finBasis R (W 0)) fun i ↦
    (b i).map (e i).symm
  refine ⟨_, s, fun _ ↦ rfl,
    fun i ↦ ((b i).prod (w i)).map (Submodule.prodEquivOfIsCompl _ _ (hW i)),
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [Basis.map_apply]
    rw [← LinearMap.mem_ker, hker]
    simp
  · simp [← he, w]

end BoundedFreeComplex

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Let the matrix `ψ` have the entry `1` at the places `(τ j, σ j)`, for two injective maps `τ` and
`σ`, and `0` elsewhere. Then its entries are `0` or `1`, with at most one `1` in each row and in
each column. -/
private theorem isPartialPerm_of_apply_eq [Nontrivial R] {m n : ℕ} {k : Type*}
    {ψ : Matrix (Fin m) (Fin n) R} {τ : k → Fin m} {σ : k → Fin n} (hτ : τ.Injective)
    (hσ : σ.Injective)
    (hψ : ∀ p q, (ψ p q = 0 ∧ ¬∃ j, p = τ j ∧ q = σ j) ∨ (ψ p q = 1 ∧ ∃ j, p = τ j ∧ q = σ j)) :
    IsPartialPerm ψ := by
  have h p q (h : ψ p q = 1) : ∃ j, p = τ j ∧ q = σ j :=
    (hψ p q).elim (fun h' ↦ absurd (h'.1.symm.trans h) zero_ne_one) (·.2)
  refine ⟨fun p q ↦ (hψ p q).imp And.left And.left, fun p q q' h₁ h₂ ↦ ?_, fun p p' q h₁ h₂ ↦ ?_⟩
  · obtain ⟨j, rfl, rfl⟩ := h _ _ h₁
    obtain ⟨j', hj, rfl⟩ := h _ _ h₂
    rw [hτ hj]
  · obtain ⟨j, rfl, rfl⟩ := h _ _ h₁
    obtain ⟨j', rfl, hj⟩ := h _ _ h₂
    rw [hσ hj]

private theorem exists_trivial_iso_of_exact_aux {R : Type*} [CommRing R] [IsLocalRing R]
    {C : BoundedFreeComplex R} {r s : ℕ → ℕ} (hs : ∀ (i : ℕ), s (i + 1) = r i)
    (_b : (i : ℕ) → Basis (Fin (r i) ⊕ Fin (s i)) R (Fin (C.n i) → R))
    {σ : (i : ℕ) → Fin (r i) ⊕ Fin (s i) ≃ Fin (C.n i)}
    (c : (i : ℕ) → Basis (Fin (C.n i)) R (Fin (C.n i) → R)) {i : ℕ} :
    let ψ i := LinearMap.toMatrix (c (i + 1)) (c i) (C.φ i).toLin'
    (∀ i p q, ψ i (σ i p) (σ (i + 1) q) =
      if ∃ j, q = .inr j ∧ p = .inl (j.cast (hs i)) then 1 else 0) →
    let D : BoundedFreeComplex R :=
      { e := C.e
        n := C.n
        φ := ψ
        length := C.length
        isComplex i := by
          rw [← LinearMap.toMatrix_comp, ← Matrix.toLin'_mul, C.isComplex, map_zero, map_zero] }
    IsPartialPerm (D.φ i) := by
  intro ψ hψ D
  refine isPartialPerm_of_apply_eq (τ := fun j ↦ σ i (.inl (Fin.cast (hs i) j)))
    (σ := fun j ↦ σ (i + 1) (.inr j)) (fun _ _ h ↦ by simpa using h)
    (fun _ _ h ↦ by simpa using h) fun p q ↦ ?_
  obtain ⟨p, rfl⟩ := (σ i).surjective p
  obtain ⟨q, rfl⟩ := (σ (i + 1)).surjective q
  change (ψ i _ _ = 0 ∧ _) ∨ (ψ i _ _ = 1 ∧ _)
  rw [hψ]
  split_ifs with h
  · exact .inr ⟨rfl, h.imp fun j hj ↦ ⟨congrArg _ hj.2, congrArg _ hj.1⟩⟩
  · exact .inl ⟨rfl, fun ⟨j, hp, hq⟩ ↦ h ⟨j, (σ _).injective hq, (σ _).injective hp⟩⟩

/-- **Stacks 00MY.** Let `R` be a Noetherian local ring whose maximal ideal is an associated prime,
that is, of depth `0`. Every complex `0 → R^{n_e} → ⋯ → R^{n_0}` which is exact at
`R^{n_e}, …, R^{n_1}` is isomorphic to a complex of the same length and ranks which is a direct sum
of trivial complexes. -/
@[stacks 00MY]
theorem exists_trivial_iso_of_exact (hdepth : maximalIdeal R ∈ associatedPrimes R R)
    (C : BoundedFreeComplex R) (hC : C.Exact) :
    ∃ D : BoundedFreeComplex R, ∃ _ : C.Iso D,
      D.e = C.e ∧ (∀ i, D.n i = C.n i) ∧ D.IsTrivial := by
  obtain ⟨r, s, hs, b, hb₁, hb₂⟩ := C.exists_adapted_basis hdepth hC
  let σ i : Fin (r i) ⊕ Fin (s i) ≃ Fin (C.n i) :=
    Fintype.equivFinOfCardEq <| by simpa using (finrank_eq_card_basis (b i)).symm
  let c i := (b i).reindex (σ i)
  let ψ i := LinearMap.toMatrix (c (i + 1)) (c i) (C.φ i).toLin'
  have hψ i p q : ψ i (σ i p) (σ (i + 1) q) =
      if ∃ j, q = .inr j ∧ p = .inl (j.cast (hs i)) then 1 else 0 := by
    obtain q | q := q <;>
      simp [ψ, c, LinearMap.toMatrix_apply, hb₁, hb₂, Finsupp.single_apply, eq_comm]
  let D : BoundedFreeComplex R :=
    { e := C.e
      n := C.n
      φ := ψ
      length := C.length
      isComplex i := by
        rw [← LinearMap.toMatrix_comp, ← Matrix.toLin'_mul, C.isComplex, map_zero, map_zero] }
  refine ⟨D, ⟨fun _ ↦ rfl, fun i ↦ (Pi.basisFun R _).toMatrix (c i), fun i ↦ ?_, fun i ↦ ?_⟩,
    rfl, fun _ ↦ rfl, fun i ↦ ?_⟩
  · have := (Pi.basisFun R (Fin (C.n i))).invertibleToMatrix (c i)
    exact Matrix.isUnit_det_of_invertible _
  · change _ * ψ i = _
    rw [basis_toMatrix_mul_linearMap_toMatrix, ← linearMap_toMatrix_mul_basis_toMatrix _
      (Pi.basisFun R _) (Pi.basisFun R _)]
    exact congrArg (· * _) (LinearMap.toMatrix'_toLin' _)
  · exact exists_trivial_iso_of_exact_aux hs b c hψ
