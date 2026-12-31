/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIrreducible/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.SeparableClosure.SeparablyClosedBase

/-!
# Geometrically irreducible algebras over a field

Let `k` be a field and `R` a `k`-algebra.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_tfae`: `Spec (R ⊗[k] k')` is irreducible for all field
  extensions `k'/k`, for all finite separable ones, for the separable closure, for the algebraic
  closure: these are equivalent, and equivalent to `Spec R ⟶ Spec k` being geometrically
  irreducible.
* `Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum`: over a separably closed
  field, `R` is geometrically irreducible if and only if `Spec R` is irreducible.

## References

* [Stacks Project, Tag 037K](https://stacks.math.columbia.edu/tag/037K)
* [Stacks Project, Tag 037M](https://stacks.math.columbia.edu/tag/037M)
-/

@[expose] public section

universe u

namespace DCAG.Irreducibility.SeparableCriteria

open AlgebraicGeometry CommRingCat TensorProduct

/-- Let `K/k` be algebraic. If the nilradical of `R ⊗[k] E` is prime for every finite intermediate
field `E`, then that of `R ⊗[k] K` is prime. -/
private theorem isPrime_nilradical_tensorProduct_of_forall_finiteDimensional {k R K : Type*}
    [Field k] [CommRing R] [Algebra k R] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (h : ∀ E : IntermediateField k K, FiniteDimensional k E → (nilradical (R ⊗[k] E)).IsPrime) :
    (nilradical (R ⊗[k] K)).IsPrime := by
  have key (E : IntermediateField k K) : nilradical (R ⊗[k] E) =
      (nilradical (R ⊗[k] K)).comap (Algebra.TensorProduct.map (AlgHom.id k R) E.val) :=
    nilradical_eq_comap_of_injective _
      (injective_tensorProduct_map_id E.val E.val.toRingHom.injective)
  refine Ideal.isPrime_iff.2 ⟨fun htop ↦ (h ⊥ inferInstance).ne_top ?_, fun {x y} hxy ↦ ?_⟩
  · rw [key ⊥, htop, Ideal.comap_top]
  · classical
    obtain ⟨s, hs⟩ := exists_finset_forall_exists_map_eq k R x
    obtain ⟨t, ht⟩ := exists_finset_forall_exists_map_eq k R y
    let E := IntermediateField.adjoin k ((s ∪ t : Finset K) : Set K)
    have hE : ((s ∪ t : Finset K) : Set K) ⊆ E := IntermediateField.subset_adjoin k _
    rw [Finset.coe_union, Set.union_subset_iff] at hE
    obtain ⟨a, rfl⟩ := hs E hE.1
    obtain ⟨b, rfl⟩ := ht E hE.2
    have hprime := h E
      (IntermediateField.finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z)
    rw [key E] at hprime
    exact hprime.mem_or_mem (by rwa [Ideal.mem_comap, map_mul])

/-- Let `ksep/k` be an extension with `ksep` separably closed. If the nilradical of `R ⊗[k] ksep` is
prime, then so is that of `R ⊗[k] k'` for every field extension `k'/k`. -/
private theorem isPrime_nilradical_tensorProduct_of_isSepClosed_extension {k R : Type*} [Field k]
    [CommRing R] [Algebra k R] (ksep : Type*) [Field ksep] [Algebra k ksep] [IsSepClosed ksep]
    (k' : Type*) [Field k'] [Algebra k k'] (h : (nilradical (R ⊗[k] ksep)).IsPrime) :
    (nilradical (R ⊗[k] k')).IsPrime := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (ksep ⊗[k] k')
  have hF : (nilradical ((ksep ⊗[k] k') ⧸ m)).IsPrime := by
    rw [nilradical_eq_bot_iff.2 inferInstance]; exact Ideal.isPrime_bot
  have hR : (nilradical (ksep ⊗[k] R)).IsPrime :=
    isPrime_nilradical_of_injective (Algebra.TensorProduct.comm k ksep R) (AlgEquiv.injective _) h
  have hRF : (nilradical (R ⊗[k] ((ksep ⊗[k] k') ⧸ m))).IsPrime :=
    isPrime_nilradical_of_injective
      (((Algebra.TensorProduct.cancelBaseChange k ksep ksep ((ksep ⊗[k] k') ⧸ m)
            R).toRingEquiv.trans
          (Algebra.TensorProduct.comm k ((ksep ⊗[k] k') ⧸ m) R).toRingEquiv).symm)
      (RingEquiv.injective _)
      (isPrime_nilradical_tensorProduct_of_isSepClosed ksep _ _ hF hR)
  exact isPrime_nilradical_of_injective _
    (injective_tensorProduct_map_id (R := R)
      ((Ideal.Quotient.mkₐ k m).comp Algebra.TensorProduct.includeRight)
      (RingHom.injective _)) hRF

/-- For an algebra `R` over a field `k` the following are equivalent: `Spec (R ⊗[k] k')` is
irreducible for every field extension `k'/k`; for every finite separable one; for a separable
closure; for an algebraic closure; the morphism `Spec R ⟶ Spec k` is geometrically irreducible. -/
@[stacks 037K]
theorem _root_.AlgebraicGeometry.geometricallyIrreducible_tfae (k R : Type u) [Field k]
    [CommRing R] [Algebra k R] (ksep kbar : Type u) [Field ksep] [Algebra k ksep]
    [IsSepClosure k ksep] [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar] :
    List.TFAE
      [∀ (k' : Type u) [Field k'] [Algebra k k'], IrreducibleSpace (PrimeSpectrum (R ⊗[k] k')),
        ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
          [Algebra.IsSeparable k k'], IrreducibleSpace (PrimeSpectrum (R ⊗[k] k')),
        IrreducibleSpace (PrimeSpectrum (R ⊗[k] ksep)),
        IrreducibleSpace (PrimeSpectrum (R ⊗[k] kbar)),
        GeometricallyIrreducible (Spec.map (ofHom (algebraMap k R)))] := by
  have : IsSepClosed ksep := IsSepClosure.sep_closed k
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k ksep := Algebra.IsIntegral.isAlgebraic
  tfae_have 1 → 2 := fun h k' _ _ _ _ ↦ h k'
  tfae_have 2 → 3 := by
    intro h2
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
    exact isPrime_nilradical_tensorProduct_of_forall_finiteDimensional (R := R) fun E _ ↦
      PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.1 (h2 E)
  tfae_have 3 → 1 := by
    intro h3 k' _ _
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical] at h3 ⊢
    exact isPrime_nilradical_tensorProduct_of_isSepClosed_extension ksep k' h3
  tfae_have 1 → 4 := fun h ↦ h kbar
  tfae_have 4 → 3 := by
    intro h4
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical] at h4 ⊢
    exact isPrime_nilradical_of_injective _
      (injective_tensorProduct_map_id (R := R) (IsAlgClosed.lift : ksep →ₐ[k] kbar)
        (RingHom.injective _)) h4
  tfae_have 1 ↔ 5 :=
    (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct k R).symm
  tfae_finish

end DCAG.Irreducibility.SeparableCriteria

open AlgebraicGeometry CommRingCat TensorProduct

namespace DCAG.Irreducibility.SepClosedField

/-- Let `k` be a separably algebraically closed field and let `R` be a `k`-algebra. Then `R` is
geometrically irreducible over `k` if and only if the spectrum of `R` is irreducible. -/
@[stacks 037M]
theorem _root_.Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum
    (k R : Type u) [Field k] [IsSepClosed k] [CommRing R] [Algebra k R] :
    Algebra.IsGeometricallyIrreducible k R ↔ IrreducibleSpace (PrimeSpectrum R) :=
  ((AlgebraicGeometry.geometricallyIrreducible_tfae k R k (AlgebraicClosure k)).out 5 3).trans
    (PrimeSpectrum.homeomorphOfRingEquiv
      (Algebra.TensorProduct.rid k k R).toRingEquiv).irreducibleSpace_iff

end DCAG.Irreducibility.SepClosedField
