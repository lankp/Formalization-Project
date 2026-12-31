/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/SeparablyClosedBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the proofs
replaced by shorter ones.
-/
module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.SeparableClosure.SeparableTensor
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Irreducibility of the spectrum of a tensor product over a field

The spectrum of a ring is irreducible if and only if the nilradical of the ring is prime.

## Main results

* `isDomain_tensorProduct_of_isAlgClosed`: over an algebraically closed field, the tensor product
  of two domains is a domain.
* `isPrime_nilradical_tensorProduct_of_isSepClosed`: over a separably closed field, the tensor
  product of two algebras with prime nilradical has a prime nilradical.
* `irreducibleSpace_tensor_of_separableClosure_eq_bot`: if `F` is separably closed in `L`, then
  `Spec (B ⊗[F] L)` is irreducible for every domain `B` over `F`.
-/

@[expose] public section

open scoped TensorProduct

namespace DCAG.Irreducibility.SeparableCriteria

section Nilradical

variable {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]

/-- The preimage of the nilradical under a ring homomorphism with nil kernel is the nilradical. -/
private theorem nilradical_eq_comap (φ : F) (hφ : RingHom.ker φ ≤ nilradical A) :
    nilradical A = (nilradical B).comap φ := by
  rw [nilradical, nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, Ideal.zero_eq_bot,
    ← RingHom.ker_eq_comap_bot]
  exact le_antisymm (Ideal.radical_mono bot_le)
    (Ideal.radical_idem (⊥ : Ideal A) ▸ Ideal.radical_mono hφ)

/-- The preimage of the nilradical under an injective ring homomorphism is the nilradical. -/
theorem nilradical_eq_comap_of_injective (φ : F) (hφ : Function.Injective φ) :
    nilradical A = (nilradical B).comap φ :=
  nilradical_eq_comap φ (by
    rw [RingHom.ker_eq_comap_bot, Ideal.comap_bot_of_injective φ hφ]; exact bot_le)

private theorem isPrime_nilradical_of_ker_le_nilradical (φ : F)
    (hφ : RingHom.ker φ ≤ nilradical A) (h : (nilradical B).IsPrime) :
    (nilradical A).IsPrime := by
  rw [nilradical_eq_comap φ hφ]; exact h.comap _

/-- The nilradical of a subring of a ring with prime nilradical is prime. -/
theorem isPrime_nilradical_of_injective (φ : F) (hφ : Function.Injective φ)
    (h : (nilradical B).IsPrime) : (nilradical A).IsPrime := by
  rw [nilradical_eq_comap_of_injective φ hφ]; exact h.comap _

private theorem map_nilradical_le (φ : F) : (nilradical A).map φ ≤ nilradical B := by
  rw [nilradical, nilradical]
  exact le_trans (Ideal.map_radical_le (f := φ)) (Ideal.radical_mono (by simp))

end Nilradical

/-- For algebras over a field `k`, the map `R ⊗[k] E → R ⊗[k] L` given by an injective map `E → L`
is injective. -/
theorem injective_tensorProduct_map_id {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {E L : Type*} [CommRing E] [Algebra k E] [CommRing L] [Algebra k L] (f : E →ₐ[k] L)
    (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k R) f) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := R) f.toLinearMap hf

/-- Let `A` be a domain of finite type over the algebraically closed field `k`, and `a ≠ 0` in `A`.
Then some `k`-algebra homomorphism `A → k` does not vanish at `a`. -/
private theorem exists_algHom_apply_ne_zero {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {a : A} (ha : a ≠ 0) :
    ∃ φ : A →ₐ[k] k, φ a ≠ 0 := by
  have : Nontrivial (Localization.Away a) :=
    (IsLocalization.injective (Localization.Away a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha)).nontrivial
  have : Algebra.FiniteType A (Localization.Away a) := inferInstance
  have : Algebra.FiniteType k (Localization.Away a) := .trans (S := A) ‹_› ‹_›
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Localization.Away a)
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (Localization.Away a ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  refine ⟨((IsAlgClosed.lift : (Localization.Away a ⧸ m) →ₐ[k] k).comp
    (Ideal.Quotient.mkₐ k m)).comp (IsScalarTower.toAlgHom k A _), ?_⟩
  exact ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map
    ((IsAlgClosed.lift : (Localization.Away a ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m))).ne_zero

/-- Over an algebraically closed field, let `A` be a domain of finite type and `B` a domain. Then
`A ⊗[k] B` has no zero divisors. -/
private theorem eq_zero_or_eq_zero_of_finiteType {k A B : Type*} [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [CommRing B] [IsDomain B]
    [Algebra k B] {x y : A ⊗[k] B} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_contra hxy
  push Not at hxy
  let b := (Module.Free.chooseBasis k B).baseChange A
  have hb (z : A ⊗[k] B) (hz : z ≠ 0) : ∃ i, b.repr z i ≠ 0 := by
    by_contra hi
    push Not at hi
    exact hz (b.repr.map_eq_zero_iff.1 (Finsupp.ext hi))
  obtain ⟨i, hi⟩ := hb x hxy.1
  obtain ⟨j, hj⟩ := hb y hxy.2
  obtain ⟨φ, hφ⟩ := exists_algHom_apply_ne_zero (k := k) (mul_ne_zero hi hj)
  let ψ : A ⊗[k] B →ₐ[k] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId k B).comp φ) (AlgHom.id k B) fun _ _ ↦ .all _ _
  have hψ (z : A ⊗[k] B) (l) : (Module.Free.chooseBasis k B).repr (ψ z) l = φ (b.repr z l) := by
    induction z using TensorProduct.inductionOn with
    | tmul a c => simp [ψ, b, Algebra.ofId_apply, ← Algebra.smul_def, mul_comm (φ a)]
    | add z w hz hw => simp [hz, hw]
  have h0 : ψ x * ψ y = 0 := by rw [← map_mul, h, map_zero]
  rw [map_mul] at hφ
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact left_ne_zero_of_mul hφ (by rw [← hψ, h0]; simp)
  · exact right_ne_zero_of_mul hφ (by rw [← hψ, h0]; simp)

/-- An element of `A ⊗[k] B` that comes from `A ⊗[k] C` comes from `A ⊗[k] D` for all `D ≥ C`. -/
private theorem exists_map_val_eq_of_le {k A B : Type*} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {C D : Subalgebra k B} (h : C ≤ D) {x : A ⊗[k] B}
    (hx : x ∈ C.baseChange A) :
    ∃ z : A ⊗[k] D, Algebra.TensorProduct.map (AlgHom.id k A) D.val z = x := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨Algebra.TensorProduct.map (AlgHom.id k A) (Subalgebra.inclusion h) z,
    DFunLike.congr_fun (Algebra.TensorProduct.map_comp (AlgHom.id k A) (AlgHom.id k A)
      D.val (Subalgebra.inclusion h)).symm z⟩

/-- Over an algebraically closed field, the tensor product of two domains is a domain. -/
theorem isDomain_tensorProduct_of_isAlgClosed (k A B : Type*) [Field k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [CommRing B] [IsDomain B] [Algebra k B] :
    IsDomain (A ⊗[k] B) := by
  have : NoZeroDivisors (A ⊗[k] B) := ⟨fun {x y} h ↦ by
    obtain ⟨C, hC, hx⟩ := exists_fg_and_mem_baseChange x
    obtain ⟨D, hD, hy⟩ := exists_fg_and_mem_baseChange y
    obtain ⟨x, rfl⟩ := exists_map_val_eq_of_le (le_sup_left : C ≤ C ⊔ D) hx
    obtain ⟨y, rfl⟩ := exists_map_val_eq_of_le (le_sup_right : D ≤ C ⊔ D) hy
    have : Algebra.FiniteType k ↥(C ⊔ D) := (C ⊔ D).fg_iff_finiteType.1 (hC.sup hD)
    let e := Algebra.TensorProduct.comm k A ↥(C ⊔ D)
    have h0 : x * y = 0 := injective_tensorProduct_map_id (R := A) (C ⊔ D).val
      Subtype.val_injective (by simpa using h)
    refine (eq_zero_or_eq_zero_of_finiteType (x := e x) (y := e y)
      (by rw [← map_mul, h0, map_zero])).imp ?_ ?_ <;> intro hz <;>
      rw [e.map_eq_zero_iff.1 hz, map_zero]⟩
  exact NoZeroDivisors.to_isDomain _

/-- If `A → E` is injective and `E ⊗[k] B` has a prime nilradical, then so has `A ⊗[k] B`. -/
private theorem isPrime_nilradical_tensorProduct_of_algHom {k A B E : Type*} [Field k]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing E] [Algebra k E]
    (f : A →ₐ[k] E) (hf : Function.Injective f) (h : (nilradical (E ⊗[k] B)).IsPrime) :
    (nilradical (A ⊗[k] B)).IsPrime :=
  isPrime_nilradical_of_injective (Algebra.TensorProduct.map f (AlgHom.id k B))
    (Module.Flat.rTensor_preserves_injective_linearMap (M := B) f.toLinearMap hf) h

private theorem isPrime_nilradical_of_isDomain (A : Type*) [CommRing A] [IsDomain A] :
    (nilradical A).IsPrime := by
  rw [nilradical_eq_bot_iff.2 inferInstance]; exact Ideal.isPrime_bot

/-- If the nilradical of `(A ⧸ √0) ⊗[K] (B ⧸ √0)` is prime, then so is that of `A ⊗[K] B`. -/
private theorem isPrime_nilradical_tensorProduct_of_quotient (K A B : Type*) [Field K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (h : (nilradical ((A ⧸ nilradical A) ⊗[K] (B ⧸ nilradical B))).IsPrime) :
    (nilradical (A ⊗[K] B)).IsPrime := by
  refine isPrime_nilradical_of_ker_le_nilradical
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (nilradical A))
      (Ideal.Quotient.mkₐ K (nilradical B))) ?_ h
  rw [Algebra.TensorProduct.map_ker _ _ (Ideal.Quotient.mkₐ_surjective K _)
    (Ideal.Quotient.mkₐ_surjective K _), ← RingHom.ker_coe_toRingHom,
    ← RingHom.ker_coe_toRingHom (Ideal.Quotient.mkₐ K (nilradical B)),
    Ideal.Quotient.mkₐ_ker, Ideal.Quotient.mkₐ_ker]
  exact sup_le (map_nilradical_le _) (map_nilradical_le _)

private theorem isPrime_nilradical_tensorProduct_algebraicClosure (K A : Type*) [Field K]
    [IsSepClosed K] [CommRing A] [Algebra K A] (hA : (nilradical A).IsPrime) :
    (nilradical (AlgebraicClosure K ⊗[K] A)).IsPrime := by
  rw [← PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical] at hA
  have := (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable K (AlgebraicClosure K)
    A).homeomorph.irreducibleSpace_iff.2 hA
  exact isPrime_nilradical_of_injective (Algebra.TensorProduct.comm K (AlgebraicClosure K) A)
    (AlgEquiv.injective _) (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.1 this)

/-- Let `A` and `B` be algebras over a separably closed field `K`. If their nilradicals are prime,
then so is that of `A ⊗[K] B`. -/
theorem isPrime_nilradical_tensorProduct_of_isSepClosed (K A B : Type*) [Field K]
    [IsSepClosed K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hA : (nilradical A).IsPrime) (hB : (nilradical B).IsPrime) :
    (nilradical (A ⊗[K] B)).IsPrime := by
  let L := AlgebraicClosure K
  have h := isPrime_nilradical_tensorProduct_of_quotient L (L ⊗[K] A) (L ⊗[K] B) (by
    have := isPrime_nilradical_tensorProduct_algebraicClosure K A hA
    have := isPrime_nilradical_tensorProduct_algebraicClosure K B hB
    have := isDomain_tensorProduct_of_isAlgClosed L
      ((L ⊗[K] A) ⧸ nilradical (L ⊗[K] A)) ((L ⊗[K] B) ⧸ nilradical (L ⊗[K] B))
    exact isPrime_nilradical_of_isDomain _)
  have h' := isPrime_nilradical_of_injective
    (Algebra.TensorProduct.cancelBaseChange K L L (L ⊗[K] A) B).symm (AlgEquiv.injective _) h
  exact isPrime_nilradical_tensorProduct_of_algHom Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective) h'

/-- Let `B → E` be an injective `k`-algebra homomorphism to a domain over the separably closed
extension `F` of `k`, and let `F ⊗[k] L` be a domain. Then the nilradical of `B ⊗[k] L` is prime. -/
private theorem isPrime_nilradical_tensorProduct_of_isScalarTower {k F B E L : Type*} [Field k]
    [Field F] [IsSepClosed F] [Algebra k F] [CommRing B] [Algebra k B] [CommRing E] [IsDomain E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] [CommRing L] [Algebra k L]
    [IsDomain (F ⊗[k] L)] (f : B →ₐ[k] E) (hf : Function.Injective f) :
    (nilradical (B ⊗[k] L)).IsPrime :=
  isPrime_nilradical_tensorProduct_of_algHom f hf <| isPrime_nilradical_of_injective
    (Algebra.TensorProduct.cancelBaseChange k F F E L).symm (AlgEquiv.injective _)
    (isPrime_nilradical_tensorProduct_of_isSepClosed F E (F ⊗[k] L)
      (isPrime_nilradical_of_isDomain _) (isPrime_nilradical_of_isDomain _))

end DCAG.Irreducibility.SeparableCriteria

open DCAG.Irreducibility.SeparableCriteria

/-- If `F` is separably closed in `L`, then `Spec (B ⊗[F] L)` is irreducible for every domain `B`
over `F`. -/
@[ega "IV 4.3.2" "more general"]
theorem irreducibleSpace_tensor_of_separableClosure_eq_bot
    (Ls : Type*) [Field Ls] (B : Type*) [CommRing B] [IsDomain B] [Algebra Ls B]
    (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) :
    IrreducibleSpace (PrimeSpectrum (B ⊗[Ls] L)) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (SeparableClosure Ls ⊗[Ls] FractionRing B)
  have : IsDomain (SeparableClosure Ls ⊗[Ls] L) :=
    have := (isField_tensor_separableClosure Ls L hsc).isDomain
    (Algebra.TensorProduct.comm Ls (SeparableClosure Ls) L).toMulEquiv.isDomain
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  exact isPrime_nilradical_tensorProduct_of_isScalarTower (F := SeparableClosure Ls)
    (((Ideal.Quotient.mkₐ Ls m).comp Algebra.TensorProduct.includeRight).comp
      (IsScalarTower.toAlgHom Ls B (FractionRing B)))
    ((RingHom.injective ((Ideal.Quotient.mkₐ Ls m).comp
      Algebra.TensorProduct.includeRight).toRingHom).comp
        (IsFractionRing.injective B (FractionRing B)))
