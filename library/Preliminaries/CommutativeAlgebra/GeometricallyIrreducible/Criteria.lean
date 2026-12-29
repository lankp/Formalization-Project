/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIrreducible/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Defs
import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.SeparableClosure.SeparableTensor
import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.SeparableClosure.IrreducibilityDescent
import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.SeparableClosure.AlgClosedBase
import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.SeparableClosure.SeparablyClosedBase
import Preliminaries.Tags.EgaSgaAttribute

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

section Nilradical

variable {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]

/-- A ring map whose kernel consists of nilpotent elements pulls the nilradical back to the
nilradical, `√(0) = φ⁻¹(√(0))`: both sides are the radical of an ideal squeezed between `0` and
`√(0)`. Equivalently, such a map reflects nilpotency. -/
@[ega "0 1.1.1" "special case"]
private theorem nilradical_eq_comap (φ : F) (hφ : RingHom.ker φ ≤ nilradical A) :
    nilradical A = (nilradical B).comap φ := by
  rw [nilradical, nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, Ideal.zero_eq_bot,
    ← RingHom.ker_eq_comap_bot]
  exact le_antisymm (Ideal.radical_mono bot_le)
    (Ideal.radical_idem (⊥ : Ideal A) ▸ Ideal.radical_mono hφ)

/-- An injective ring map pulls the nilradical back to the nilradical: an element is nilpotent
exactly when its image is. -/
theorem nilradical_eq_comap_of_injective (φ : F) (hφ : Function.Injective φ) :
    nilradical A = (nilradical B).comap φ :=
  nilradical_eq_comap φ (by
    rw [RingHom.ker_eq_comap_bot, Ideal.comap_bot_of_injective φ hφ]; exact bot_le)

/-- A ring map whose kernel consists of nilpotents transports a prime nilradical downwards. With
`φ` the reduction map this is the passage from a ring to its reduced quotient. -/
private theorem isPrime_nilradical_of_ker_le_nilradical (φ : F)
    (hφ : RingHom.ker φ ≤ nilradical A) (h : (nilradical B).IsPrime) :
    (nilradical A).IsPrime := by
  rw [nilradical_eq_comap φ hφ]; exact h.comap _

/-- The nilradical of a subring of a ring with prime nilradical is prime: it is the contraction
of the nilradical upstairs, and the contraction of a prime ideal is prime. This is the whole of
the source's descent steps, for which the source invokes flatness and going down. -/
theorem isPrime_nilradical_of_injective (φ : F) (hφ : Function.Injective φ)
    (h : (nilradical B).IsPrime) : (nilradical A).IsPrime := by
  rw [nilradical_eq_comap_of_injective φ hφ]; exact h.comap _

/-- A ring map carries the nilradical into the nilradical, since it preserves nilpotency. -/
private theorem map_nilradical_le (φ : F) : (nilradical A).map φ ≤ nilradical B := by
  rw [nilradical, nilradical]
  exact le_trans (Ideal.map_radical_le (f := φ)) (Ideal.radical_mono (by simp))

end Nilradical

section TensorMap

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- Base changing `R` along an injective map of `k`-algebras is injective, because `R` is flat
over the field `k`. -/
theorem injective_tensorProduct_map_id {E L : Type*} [CommRing E] [Algebra k E]
    [CommRing L] [Algebra k L] (f : E →ₐ[k] L) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k R) f) := by
  have h : Function.Injective (TensorProduct.map (LinearMap.id : R →ₗ[k] R) f.toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat' _ _ Function.injective_id hf
  intro x y hxy
  refine h (a₁ := x) (a₂ := y) ?_
  simpa [← AlgHom.toLinearMap_apply, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq] using hxy

variable {K : Type*} [Field K] [Algebra k K]

/-- The image of `R ⊗[k] E` in `R ⊗[k] K` grows with the intermediate field `E`, because base
changing `R` along `E₁ ⊆ E₂ ⊆ K` factors through the base change along `E₂ ⊆ K`. -/
private theorem range_tensorProduct_map_val_mono {E₁ E₂ : IntermediateField k K} (h : E₁ ≤ E₂) :
    (Algebra.TensorProduct.map (AlgHom.id k R) E₁.val).range ≤
      (Algebra.TensorProduct.map (AlgHom.id k R) E₂.val).range := by
  have hcomp : (Algebra.TensorProduct.map (AlgHom.id k R) E₂.val).comp
      (Algebra.TensorProduct.map (AlgHom.id k R) (IntermediateField.inclusion h)) =
      Algebra.TensorProduct.map (AlgHom.id k R) E₁.val := by
    rw [← Algebra.TensorProduct.map_comp]; rfl
  rw [← hcomp]
  exact AlgHom.range_comp_le_range _ _

/-- For `K/k` algebraic, every element of `R ⊗[k] K` comes from `R ⊗[k] E` for some finite
intermediate field `E`: a pure tensor `r ⊗ a` comes from `E = k⟮a⟯`, and a sum is handled by the
compositum of two such, which is again finite over `k`. -/
private theorem exists_finiteDimensional_mem_range [Algebra.IsAlgebraic k K] (x : R ⊗[k] K) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      x ∈ (Algebra.TensorProduct.map (AlgHom.id k R) E.val).range := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
      exact ⟨IntermediateField.adjoin k {a},
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a),
        ⟨r ⊗ₜ ⟨a, IntermediateField.subset_adjoin k _ rfl⟩, by simp⟩⟩
  | add x y hx hy =>
      obtain ⟨E₁, h₁, hx⟩ := hx
      obtain ⟨E₂, h₂, hy⟩ := hy
      exact ⟨E₁ ⊔ E₂, IntermediateField.finiteDimensional_sup E₁ E₂,
        add_mem (range_tensorProduct_map_val_mono le_sup_left hx)
          (range_tensorProduct_map_val_mono le_sup_right hy)⟩

/-- The union argument of the source's `(2) ⇒ (3)`, in the form it is used: if `K/k` is algebraic
and `nilradical (R ⊗[k] E)` is prime for every finite intermediate field `E`, then
`nilradical (R ⊗[k] K)` is prime. Two elements of `R ⊗[k] K` whose product is nilpotent come from
a single finite `E`, where the hypothesis applies; the contraction identity
`nilradical (R ⊗[k] E) = (nilradical (R ⊗[k] K)).comap` transports the alternative in both
directions, and at `E = ⊥` it also rules out `nilradical (R ⊗[k] K) = ⊤`. -/
private theorem isPrime_nilradical_tensorProduct_of_forall_finiteDimensional
    [Algebra.IsAlgebraic k K]
    (h : ∀ E : IntermediateField k K, FiniteDimensional k E → (nilradical (R ⊗[k] E)).IsPrime) :
    (nilradical (R ⊗[k] K)).IsPrime := by
  have key : ∀ E : IntermediateField k K, nilradical (R ⊗[k] E) =
      (nilradical (R ⊗[k] K)).comap (Algebra.TensorProduct.map (AlgHom.id k R) E.val) := fun E =>
    nilradical_eq_comap_of_injective _
      (injective_tensorProduct_map_id E.val E.val.toRingHom.injective)
  refine Ideal.isPrime_iff.2 ⟨fun htop => (h ⊥ inferInstance).ne_top ?_, fun {x y} hxy => ?_⟩
  · rw [key ⊥, htop, Ideal.comap_top]
  · obtain ⟨E₁, h₁, hx⟩ := exists_finiteDimensional_mem_range (R := R) x
    obtain ⟨E₂, h₂, hy⟩ := exists_finiteDimensional_mem_range (R := R) y
    obtain ⟨E, hE₁, hE₂, hfd⟩ :
        ∃ E : IntermediateField k K, E₁ ≤ E ∧ E₂ ≤ E ∧ FiniteDimensional k E :=
      ⟨E₁ ⊔ E₂, le_sup_left, le_sup_right, IntermediateField.finiteDimensional_sup E₁ E₂⟩
    have hprime := h E hfd
    rw [key E] at hprime
    obtain ⟨a, ha⟩ := (AlgHom.mem_range _).1 (range_tensorProduct_map_val_mono (R := R) hE₁ hx)
    obtain ⟨b, hb⟩ := (AlgHom.mem_range _).1 (range_tensorProduct_map_val_mono (R := R) hE₂ hy)
    have hab : a * b ∈ Ideal.comap (Algebra.TensorProduct.map (AlgHom.id k R) E.val)
        (nilradical (R ⊗[k] K)) := by
      rw [Ideal.mem_comap, map_mul, ha, hb]; exact hxy
    rcases hprime.mem_or_mem hab with hm | hm
    · exact Or.inl (by rw [← ha]; exact Ideal.mem_comap.1 hm)
    · exact Or.inr (by rw [← hb]; exact Ideal.mem_comap.1 hm)

end TensorMap

/-- A local restatement of Stacks 00I7 in nilradical form, used by this file. Let `K` be a
separably closed field and let `A`, `B` be `K`-algebras each with a unique minimal prime, that is,
with prime nilradical. Then `A ⊗[K] B` has a unique minimal prime. The registered statement of
00I7 is `existsUnique_mem_minimalPrimes_tensorProduct_of_isSepClosed`.

Separable closedness of `K` is what makes this true rather than formal: for `K'/K` a nontrivial
finite separable extension `Spec K'` is a point, hence irreducible, while `Spec (K' ⊗[K] K')` has
at least two points, no two of which are comparable.

The analytic content — a field extension of a separably closed field is a geometrically
irreducible algebra over it — is `geomPure_baseChange_irreducible`. What is added here is the
reduction of the pair `(A, B)` to a pair (domain, field): the surjection
`A ⊗[K] B → (A/√0) ⊗[K] (B/√0)` has kernel generated by nilpotents, so it reflects nilpotency,
and `(A/√0) ⊗[K] (B/√0)` embeds in `(A/√0) ⊗[K] Frac (B/√0)`. -/
private theorem isPrime_nilradical_tensorProduct_of_isSepClosed (K : Type*) [Field K]
    [IsSepClosed K] (A B : Type*) [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hA : (nilradical A).IsPrime) (hB : (nilradical B).IsPrime) :
    (nilradical (A ⊗[K] B)).IsPrime := by
  have hAd : IsDomain (A ⧸ nilradical A) := Ideal.Quotient.isDomain _
  have hBd : IsDomain (B ⧸ nilradical B) := Ideal.Quotient.isDomain _
  refine isPrime_nilradical_of_ker_le_nilradical
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (nilradical A))
      (Ideal.Quotient.mkₐ K (nilradical B))) ?_ ?_
  · rw [Algebra.TensorProduct.map_ker _ _ (Ideal.Quotient.mkₐ_surjective K _)
      (Ideal.Quotient.mkₐ_surjective K _), ← RingHom.ker_coe_toRingHom,
      ← RingHom.ker_coe_toRingHom (Ideal.Quotient.mkₐ K (nilradical B)),
      Ideal.Quotient.mkₐ_ker, Ideal.Quotient.mkₐ_ker]
    exact sup_le (map_nilradical_le _) (map_nilradical_le _)
  · have hF : (nilradical ((A ⧸ nilradical A) ⊗[K]
        FractionRing (B ⧸ nilradical B))).IsPrime := by
      rw [← PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
      exact geomPure_baseChange_irreducible K (A ⧸ nilradical A)
        (FractionRing (B ⧸ nilradical B))
        (IntermediateField.eq_bot_of_isSepClosed_of_isSeparable _)
    exact isPrime_nilradical_of_injective _
      (injective_tensorProduct_map_id (R := A ⧸ nilradical A)
        (IsScalarTower.toAlgHom K (B ⧸ nilradical B) (FractionRing (B ⧸ nilradical B)))
        (IsFractionRing.injective _ _)) hF

/-- **The mathematical heart of Stacks 037K**, its step `(3) ⇒ (1)`: if `nilradical (R ⊗[k] ksep)`
is prime for one separably closed extension field `ksep/k`, then `nilradical (R ⊗[k] k')` is prime
for *every* field extension `k'/k`.

Choose a maximal ideal `m` of `ksep ⊗[k] k'`, which is nonzero being a tensor product of nonzero
`k`-vector spaces, and put `F := (ksep ⊗[k] k') ⧸ m`; this is a field receiving both `ksep` and
`k'`. Over the separably closed `ksep`, Stacks 00I7 applied to the pair `F`, `ksep ⊗[k] R` gives
that `nilradical (F ⊗[ksep] (ksep ⊗[k] R))` is prime, and that ring is `R ⊗[k] F` by
`Algebra.TensorProduct.cancelBaseChange`. Finally `R ⊗[k] k'` is a subring of `R ⊗[k] F`, so it
inherits a prime nilradical.

Only `IsSepClosed ksep` is used, not that `ksep` is algebraic over `k`. -/
@[ega "IV 4.3.3" "forward implication"]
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

/-- **Stacks 037K.** Let `k` be a field, `R` a commutative `k`-algebra, `k^{sep}` a separable
closure of `k` and `k̄` an algebraic closure of `k`. The following are equivalent:
1. the spectrum of `R ⊗[k] k'` is irreducible for every field extension `k'/k`;
2. the spectrum of `R ⊗[k] k'` is irreducible for every finite separable field extension `k'/k`;
3. the spectrum of `R ⊗[k] k^{sep}` is irreducible;
4. the spectrum of `R ⊗[k] k̄` is irreducible;
5. `Spec R ⟶ Spec k` is geometrically irreducible. -/
@[stacks 037K]
public theorem _root_.AlgebraicGeometry.geometricallyIrreducible_tfae (k R : Type u) [Field k]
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
  tfae_have 1 → 2 := fun h k' _ _ _ _ => h k'
  tfae_have 2 → 3 := by
    intro h2
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
    exact isPrime_nilradical_tensorProduct_of_forall_finiteDimensional (R := R) fun E _ =>
      PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.1 (h2 E)
  tfae_have 3 → 1 := by
    intro h3 k' _ _
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical] at h3 ⊢
    exact isPrime_nilradical_tensorProduct_of_isSepClosed_extension ksep k' h3
  tfae_have 1 → 4 := fun h => h kbar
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

/-- **Stacks 037M.** Let `k` be a separably algebraically closed field and let `R` be a
`k`-algebra. Then `R` is geometrically irreducible over `k` if and only if the spectrum of `R`
is irreducible. -/
@[stacks 037M]
public theorem _root_.Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum
    (k R : Type u) [Field k] [IsSepClosed k] [CommRing R] [Algebra k R] :
    Algebra.IsGeometricallyIrreducible k R ↔ IrreducibleSpace (PrimeSpectrum R) :=
  ((AlgebraicGeometry.geometricallyIrreducible_tfae k R k (AlgebraicClosure k)).out 5 3).trans
    (PrimeSpectrum.homeomorphOfRingEquiv
      (Algebra.TensorProduct.rid k k R).toRingEquiv).irreducibleSpace_iff

end DCAG.Irreducibility.SepClosedField

end
