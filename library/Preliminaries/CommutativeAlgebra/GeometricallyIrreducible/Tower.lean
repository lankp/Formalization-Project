/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIrreducible/Tower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.SeparableClosure.SeparablyClosedBase
import Mathlib.RingTheory.Etale.Field

/-!
# Geometric irreducibility in towers and of field extensions

## Main results

* `Algebra.IsGeometricallyIrreducible.trans`: let `K/k` be a field extension. If `K` is
  geometrically irreducible over `k` and `S` over `K`, then `S` is geometrically irreducible over
  `k`.
* `Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot`: if `k` is algebraically closed in
  `K`, then `K` is geometrically irreducible over `k`.
* `separableClosure.eq_bot_iff_geometricallyIrreducible`: `k` is separably closed in `K` if and only
  if `K` is geometrically irreducible over `k`.
* `DCAG.Irreducibility.TrivialSepClosure.isGeometricallyIrreducible_of_injective`: a subalgebra of a
  geometrically irreducible `k`-algebra is geometrically irreducible.

## References

* [Stacks Project, Tag 0G30](https://stacks.math.columbia.edu/tag/0G30)
* [Stacks Project, Tag 037P](https://stacks.math.columbia.edu/tag/037P)
* [Stacks Project, Tag 0G33](https://stacks.math.columbia.edu/tag/0G33)
-/

@[expose] public section

universe u

/-! ### Transitivity in a tower -/

namespace DCAG.Irreducibility.TowerTransitivity

open AlgebraicGeometry CategoryTheory CommRingCat

/-- In a tower of algebras `R → A → B` the structure morphism `Spec B ⟶ Spec R` is the composite
of `Spec B ⟶ Spec A` and `Spec A ⟶ Spec R`. -/
private theorem specMap_algebraMap_eq_comp (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] :
    Spec.map (ofHom (algebraMap R B)) =
      Spec.map (ofHom (algebraMap A B)) ≫ Spec.map (ofHom (algebraMap R A)) := by
  rw [IsScalarTower.algebraMap_eq R A B, ofHom_comp, Spec.map_comp]

/-- Let `K/k` be a geometrically irreducible field extension and let `S` be a geometrically
irreducible `K`-algebra. Then `S` is geometrically irreducible over `k`. -/
@[stacks 0G30]
theorem _root_.Algebra.IsGeometricallyIrreducible.trans (k K S : Type u) [Field k] [Field K]
    [CommRing S] [Algebra k K] [Algebra K S] [Algebra k S] [IsScalarTower k K S]
    [Algebra.IsGeometricallyIrreducible k K] [Algebra.IsGeometricallyIrreducible K S] :
    Algebra.IsGeometricallyIrreducible k S := by
  rw [Algebra.IsGeometricallyIrreducible, specMap_algebraMap_eq_comp k K S]
  exact GeometricallyIrreducible.comp _ _

end DCAG.Irreducibility.TowerTransitivity

/-! ### Field extensions -/

namespace DCAG.Irreducibility.TrivialSepClosure

open AlgebraicGeometry CommRingCat

open scoped IntermediateField TensorProduct

/-- The spectrum of a subring of a ring with irreducible spectrum is irreducible. -/
theorem irreducibleSpace_primeSpectrum_of_injective {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) (hf : Function.Injective f)
    (h : IrreducibleSpace (PrimeSpectrum B)) : IrreducibleSpace (PrimeSpectrum A) :=
  PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
    (SeparableCriteria.isPrime_nilradical_of_injective f hf
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp h))

/-- If `B ⊗[k] A` has irreducible spectrum, so does `A ⊗[k] B`. -/
private theorem irreducibleSpace_primeSpectrum_tensorProduct_comm {k : Type*} (A B : Type*)
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (h : IrreducibleSpace (PrimeSpectrum (B ⊗[k] A))) :
    IrreducibleSpace (PrimeSpectrum (A ⊗[k] B)) :=
  irreducibleSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.comm k A B).toRingHom (AlgEquiv.injective _) h

/-- A subalgebra of a geometrically irreducible `k`-algebra is geometrically irreducible. -/
theorem isGeometricallyIrreducible_of_injective {k A B : Type u} [Field k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra.IsGeometricallyIrreducible k B]
    (f : A →ₐ[k] B) (hf : Function.Injective f) : Algebra.IsGeometricallyIrreducible k A := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro F _ _
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := F) f.toLinearMap hf
  have heq : ((Algebra.TensorProduct.map f (AlgHom.id k F)).toLinearMap :
      (A ⊗[k] F) →ₗ[k] (B ⊗[k] F)) = LinearMap.rTensor F f.toLinearMap := by
    ext x y; simp
  rw [← heq] at hinj
  exact irreducibleSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.map f (AlgHom.id k F)).toRingHom hinj
    ((Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct k B).mp
      ‹_› F)

/-- Let `L/k` be a finite separable field extension and let `k̄` be an algebraic closure of `k`.
If the spectrum of `L ⊗[k] k̄` is irreducible, then `[L : k] = 1`. -/
private theorem finrank_eq_one_of_irreducibleSpace (k L : Type u) [Field k] [Field L]
    [Algebra k L] [Algebra.IsSeparable k L] [FiniteDimensional k L]
    (h : IrreducibleSpace (PrimeSpectrum (L ⊗[k] AlgebraicClosure k))) :
    Module.finrank k L = 1 := by
  have : Algebra.FormallyEtale k L := .of_isSeparable k L
  have hred : IsReduced (AlgebraicClosure k ⊗[k] L) :=
    Algebra.FormallyUnramified.isReduced_of_field (AlgebraicClosure k) _
  have hirr : IrreducibleSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] L)) :=
    irreducibleSpace_primeSpectrum_tensorProduct_comm _ _ h
  have hbot : (⊥ : Ideal (AlgebraicClosure k ⊗[k] L)).IsPrime := by
    rw [← nilradical_eq_bot_iff.mpr hred]
    exact PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hirr
  have : IsDomain (AlgebraicClosure k ⊗[k] L) := .of_bot_isPrime _
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := AlgebraicClosure k) (K := AlgebraicClosure k ⊗[k] L)
  rw [← Module.finrank_baseChange (R := AlgebraicClosure k) (S := k) (M' := L)]
  simpa using (AlgEquiv.ofBijective (Algebra.ofId (AlgebraicClosure k)
    (AlgebraicClosure k ⊗[k] L)) hb).toLinearEquiv.finrank_eq.symm

/-- If `k` is separably closed in `K`, then `K` is geometrically irreducible over `k`. -/
theorem _root_.Algebra.IsGeometricallyIrreducible.of_separableClosure_eq_bot (k K : Type u)
    [Field k] [Field K] [Algebra k K] (h : separableClosure k K = ⊥) :
    Algebra.IsGeometricallyIrreducible k K := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro F _ _
  exact irreducibleSpace_primeSpectrum_tensorProduct_comm _ _
    (irreducibleSpace_tensor_of_separableClosure_eq_bot k F K h)

/-- If `k` is algebraically closed in `K`, then `K` is geometrically irreducible over `k`. -/
@[stacks 037P]
theorem _root_.Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot (k K : Type u)
    [Field k] [Field K] [Algebra k K] (h : algebraicClosure k K = ⊥) :
    Algebra.IsGeometricallyIrreducible k K :=
  .of_separableClosure_eq_bot k K (eq_bot_iff.2 fun _ hx ↦
    h ▸ mem_algebraicClosure_iff.2 (mem_separableClosure_iff.1 hx).isIntegral.isAlgebraic)

/-- Let `K/k` be an extension of fields. Then `k` is separably closed in `K` if and only if `K`
is geometrically irreducible over `k`. -/
@[stacks 0G33]
theorem _root_.separableClosure.eq_bot_iff_geometricallyIrreducible (k K : Type u) [Field k]
    [Field K] [Algebra k K] :
    separableClosure k K = ⊥ ↔ GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) := by
  refine ⟨Algebra.IsGeometricallyIrreducible.of_separableClosure_eq_bot k K,
    fun h ↦ eq_bot_iff.2 fun α hα ↦ ?_⟩
  have hsep : IsSeparable k α := mem_separableClosure_iff.mp hα
  have : FiniteDimensional k ↥k⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional hsep.isIntegral
  have : Algebra.IsSeparable k ↥k⟮α⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable k K).mpr hsep
  have : Algebra.IsGeometricallyIrreducible k ↥k⟮α⟯ :=
    isGeometricallyIrreducible_of_injective (B := K) k⟮α⟯.val Subtype.val_injective
  rw [← IntermediateField.adjoin_simple_eq_bot_iff]
  refine IntermediateField.finrank_eq_one_iff.mp
    (finrank_eq_one_of_irreducibleSpace k _ ?_)
  exact (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
    k ↥k⟮α⟯).mp ‹_› (AlgebraicClosure k)

end DCAG.Irreducibility.TrivialSepClosure
