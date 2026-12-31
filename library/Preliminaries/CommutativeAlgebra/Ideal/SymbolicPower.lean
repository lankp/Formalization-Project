/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/SymbolicPower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Prime ideals along a flat ring map

`comap_map_eq_of_flat_isPrime`: if the extension of a prime `p` along a flat ring map is prime, then
it lies over `p`.

## References

* [Stacks 0313](https://stacks.math.columbia.edu/tag/0313), Definition 10.64.1.
-/

@[expose] public section

/-! ### Symbolic powers along a flat ring map -/

open Ideal

/-- For a flat ring map `φ` and a prime `p` whose extension `p S` is prime, the contraction of
`p S` is `p` again. -/
theorem comap_map_eq_of_flat_isPrime {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hφ : φ.Flat) (p : Ideal R) [p.IsPrime] (hq : (p.map φ).IsPrime) : (p.map φ).comap φ = p := by
  let := φ.toAlgebra
  have hflat : Module.Flat R S := hφ
  have hbc : Module.Flat (R ⧸ p) (TensorProduct R (R ⧸ p) S) := Module.Flat.baseChange R (R ⧸ p) S
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor (A := R) S p
  have hflatq : Module.Flat (R ⧸ p) (S ⧸ Ideal.map (algebraMap R S) p) :=
    Module.Flat.of_linearEquiv e.toLinearEquiv
  have : Nontrivial (S ⧸ Ideal.map (algebraMap R S) p) :=
    (Ideal.Quotient.nontrivial_iff).mpr hq.ne_top
  have : Module.IsTorsionFree (R ⧸ p) (S ⧸ Ideal.map (algebraMap R S) p) :=
    Module.Flat.isTorsionFree
  have : FaithfulSMul (R ⧸ p) (S ⧸ Ideal.map (algebraMap R S) p) :=
    Module.IsTorsionFree.to_faithfulSMul
  have hinj : Function.Injective (algebraMap (R ⧸ p) (S ⧸ Ideal.map (algebraMap R S) p)) :=
    FaithfulSMul.algebraMap_injective _ _
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  rw [Ideal.mem_comap] at hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply hinj
  rw [map_zero]
  change Ideal.Quotient.mk (Ideal.map (algebraMap R S) p) (φ x) = 0
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr hx
