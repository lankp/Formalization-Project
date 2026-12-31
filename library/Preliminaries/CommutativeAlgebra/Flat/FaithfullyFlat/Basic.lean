/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FaithfullyFlat/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.Tags.StacksAttribute

/-!
# Faithfully flat modules and algebras

## Main results

* `faithfullyFlat_of_flat_of_isLocalHom`: a flat local homomorphism of local rings is faithfully
  flat.

## References

* For `Module.FaithfullyFlat.iff_zero_iff_rTensor_zero`: [EGA, 0 6.6.1], [EGA, IV 2.2.7]
* For `Module.FaithfullyFlat.iff_zero_iff_lTensor_zero`: [EGA, 0 6.6.1], [EGA, IV 2.2.7]
* For `Module.FaithfullyFlat.of_flat_of_isLocalHom`: [SGA, 1 IV 2.6], [EGA, 0 6.6.1],
  [EGA, 0 6.6.2], [EGA, IV 2.5.5.4], [SGA, 1 IV 2.2]
* For `Module.FaithfullyFlat.iff_zero_iff_rTensor_zero`: [SGA, 1 IV 2.1], [EGA, 0 6.4.1]
* For `Module.FaithfullyFlat.iff_zero_iff_lTensor_zero`: [SGA, 1 IV 2.1], [EGA, 0 6.4.1]
-/

@[expose] public section

open Module TensorProduct

universe u v

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

open PrimeSpectrum

/-! ### Faithful flatness detects zero maps, and the local case -/

add_to_stacks 00HO Module.FaithfullyFlat.iff_zero_iff_rTensor_zero
add_to_stacks 00HO "the `lTensor` variant" Module.FaithfullyFlat.iff_zero_iff_lTensor_zero
add_to_stacks 00HR Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- A flat local homomorphism of local rings is faithfully flat. See also [EGA, 0 6.6.1],
[EGA, 0 6.6.2], [SGA, 1 IV 2.2], [SGA, 1 IV 2.6]. -/
theorem faithfullyFlat_of_flat_of_isLocalHom {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ] (hφ : φ.Flat) :
    φ.FaithfullyFlat := by
  let := φ.toAlgebra
  have : Module.Flat A B := hφ
  have : IsLocalHom (algebraMap A B) := by rwa [RingHom.algebraMap_toAlgebra]
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom
