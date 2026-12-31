/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/GenericFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.SeparableBaseChange
public import SchemeTheory.MoreOnMorphisms.ReducedLocus

/-!
# Fibres of a base change that are not reduced

Let `T` and `E` be algebras over a ring `D`.

## Main definitions

* `Algebra.fibreTensorEquiv`: the isomorphism `T ⊗[D] F ≅ F ⊗[E] (E ⊗[D] T)` for an `E`-algebra `F`.

## Main results

* `Algebra.not_mem_fibreLocus_comap`: if the fibre of `E ⊗[D] T` at a prime `q` of `E` does not have
  a property `P`, then the preimage of `q` in `D` is not in the fibre locus of `P` for `T`.
* `Algebra.exists_ne_zero_forall_not_mem_geometricallyReducedFibreLocus_of_free`: if `E ⊗[D] T` is
  free over `E` and not reduced, then the primes in a nonempty basic open of `Spec E` lie over
  primes of `D` with fibre that is not geometrically reduced.
* `Module.Free.one_tmul_ne_zero`: for a free module `M` over `E` and an injective `E → F`, the map
  `M → F ⊗[E] M` is injective.

## References

* [Stacks Project, Tag 0577](https://stacks.math.columbia.edu/tag/0577)
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace TensorProduct

/-- Let `F` be an `R`-algebra and `φ : M → F` a linear map with `φ a ≠ 0`.  Then `1 ⊗ a ≠ 0` in `F
⊗[R] M`. -/
theorem one_tmul_ne_zero_of_apply_ne_zero {R M F : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing F] [Algebra R F] (φ : M →ₗ[R] F) {a : M} (h : φ a ≠ 0) :
    (1 : F) ⊗ₜ[R] a ≠ 0 := by
  intro ha
  refine h ?_
  have := congrArg ((LinearMap.mul' R F).comp
    (TensorProduct.map (LinearMap.id (R := R) (M := F)) φ)) ha
  simpa using this

end TensorProduct

namespace Module.Free

/-- Let `M` be a free module over `E`, and `F` an `E`-algebra with `E → F` injective.  If `a ≠ 0` in
`M`, then `1 ⊗ a ≠ 0` in `F ⊗[E] M`. -/
theorem one_tmul_ne_zero (E F : Type u) {M : Type u} [CommRing E] [CommRing F] [Algebra E F]
    [AddCommGroup M] [Module E M] [Module.Free E M] (hinj : Function.Injective (algebraMap E F))
    {a : M} (ha : a ≠ 0) : (1 : F) ⊗ₜ[E] a ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero E ha
  exact TensorProduct.one_tmul_ne_zero_of_apply_ne_zero ((Algebra.linearMap E F).comp φ)
    fun h ↦ hφ (hinj (by simpa using h))

end Module.Free

namespace Algebra

/-- Let `E` be a `D`-algebra and `F` an `E`-algebra.  The isomorphism `T ⊗[D] F ≅ F ⊗[E] (E ⊗[D]
T)`. -/
noncomputable def fibreTensorEquiv (D T E F : Type u) [CommRing D] [CommRing T] [Algebra D T]
    [CommRing E] [Algebra D E] [CommRing F] [Algebra D F] [Algebra E F] [IsScalarTower D E F] :
    (T ⊗[D] F) ≃+* (F ⊗[E] (E ⊗[D] T)) :=
  (TensorProduct.comm D T F).toRingEquiv.trans
    (TensorProduct.cancelBaseChange D E E F T).symm.toRingEquiv

variable {D T : Type u} [CommRing D] [CommRing T] [Algebra D T]

/-- A prime `p` of `D` is not in the fibre locus of `P` if and only if `T ⊗[D] K` does not have the
property `P` for some field `K` over `D` with `ker (D → K) = p`. -/
theorem not_mem_fibreLocus_iff {P : ∀ (R : Type u) [CommRing R], Prop} (p : PrimeSpectrum D) :
    p ∉ fibreLocus D T P ↔
      ∃ (K : Type u) (_ : Field K) (_ : Algebra D K),
        RingHom.ker (algebraMap D K) = p.asIdeal ∧ ¬ P (T ⊗[D] K) := by
  refine ⟨fun h ↦ ?_, fun ⟨K, _, _, hker, hnd⟩ hmem ↦ hnd (hmem K hker)⟩
  simp only [fibreLocus, Set.mem_ofPred_eq, not_forall] at h
  obtain ⟨K, hfield, halg, hker, hnd⟩ := h
  exact ⟨K, hfield, halg, hker, hnd⟩

/-- A prime `p` of `D` is not in the geometrically reduced fibre locus if and only if `T ⊗[D] K` is
not reduced for some field `K` over `D` with `ker (D → K) = p`. -/
theorem not_mem_geometricallyReducedFibreLocus_iff (p : PrimeSpectrum D) :
    p ∉ geometricallyReducedFibreLocus D T ↔
      ∃ (K : Type u) (_ : Field K) (_ : Algebra D K),
        RingHom.ker (algebraMap D K) = p.asIdeal ∧ ¬ IsReduced (T ⊗[D] K) := by
  rw [geometricallyReducedFibreLocus_eq_fibreLocus]
  exact not_mem_fibreLocus_iff p

variable (E : Type u) [CommRing E] [Algebra D E]

/-- Let `P` be invariant under isomorphisms, and `q` a prime of `E`.  If `κ(q) ⊗[E] (E ⊗[D] T)` does
not have the property `P`, then the preimage of `q` in `D` is not in the fibre locus of `P` for `T`.
-/
theorem not_mem_fibreLocus_comap {P : ∀ (R : Type u) [CommRing R], Prop}
    (hP : ∀ (R S : Type u) [CommRing R] [CommRing S], (R ≃+* S) → (P R ↔ P S))
    (q : PrimeSpectrum E) (hq : ¬ P (q.asIdeal.ResidueField ⊗[E] (E ⊗[D] T))) :
    PrimeSpectrum.comap (algebraMap D E) q ∉ fibreLocus D T P := by
  intro hmem
  refine hq ((hP _ _ (fibreTensorEquiv D T E q.asIdeal.ResidueField)).mp
    (hmem q.asIdeal.ResidueField ?_))
  rw [IsScalarTower.algebraMap_eq D E q.asIdeal.ResidueField, ← RingHom.comap_ker,
    Ideal.ker_algebraMap_residueField]
  rfl

/-- Let `q` be a prime of `E`.  If `κ(q) ⊗[E] (E ⊗[D] T)` is not reduced, then the preimage of `q`
in `D` is not in the geometrically reduced fibre locus of `T`. -/
theorem not_mem_geometricallyReducedFibreLocus_comap (q : PrimeSpectrum E)
    (hq : ¬ IsReduced (q.asIdeal.ResidueField ⊗[E] (E ⊗[D] T))) :
    PrimeSpectrum.comap (algebraMap D E) q ∉ geometricallyReducedFibreLocus D T :=
  geometricallyReducedFibreLocus_eq_fibreLocus D T ▸
    not_mem_fibreLocus_comap E (fun _ _ _ _ e ↦ isReduced_congr e) q hq

/-- Let `φ : M → E` be linear and `q` a prime with `φ a ∉ q`.  Then `1 ⊗ a ≠ 0` in `κ(q) ⊗[E] M`. -/
private theorem one_tmul_ne_zero_residueField {M : Type*} [AddCommGroup M] [Module E M]
    (φ : M →ₗ[E] E) {a : M} (q : Ideal E) [q.IsPrime] (h : φ a ∉ q) :
    (1 : q.ResidueField) ⊗ₜ[E] a ≠ 0 :=
  TensorProduct.one_tmul_ne_zero_of_apply_ne_zero ((Algebra.linearMap E _).comp φ)
    (by simpa [Ideal.algebraMap_residueField_eq_zero] using h)

/-- Let `E ⊗[D] T` be free over `E` with a nonzero nilpotent element.  Then there is `h ≠ 0` in `E`
such that each prime of `E` not containing `h` lies over a prime of `D` that is not in the
geometrically reduced fibre locus of `T`. -/
theorem exists_ne_zero_forall_not_mem_geometricallyReducedFibreLocus_of_free
    [Module.Free E (E ⊗[D] T)] {a : E ⊗[D] T} (ha : a ≠ 0) (hnil : IsNilpotent a) :
    ∃ h : E, h ≠ 0 ∧ ∀ q : PrimeSpectrum E, h ∉ q.asIdeal →
      PrimeSpectrum.comap (algebraMap D E) q ∉ geometricallyReducedFibreLocus D T := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero E ha
  obtain ⟨n, hn⟩ := hnil
  refine ⟨φ a, hφ, fun q hq ↦ ?_⟩
  refine not_mem_geometricallyReducedFibreLocus_comap E q fun hred ↦ ?_
  refine one_tmul_ne_zero_residueField E φ q.asIdeal hq (hred.eq_zero _ ⟨n, ?_⟩)
  rw [TensorProduct.tmul_pow, one_pow, hn, _root_.TensorProduct.tmul_zero]

end Algebra
