/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/FreeBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Coordinates under a semilinear map that matches two bases

## Main results

* `Module.Basis.repr_map_of_map_basis`: a semilinear map that sends one basis to another acts on
  coordinates by the ring homomorphism.
-/

@[expose] public section

universe u v w

/-- Let `u` be `ρ`-semilinear and send the `i`-th vector of the basis `b` to the `i`-th vector of
the basis `b'`.  Then the `i`-th coordinate of `u m` is the image under `ρ` of the `i`-th coordinate
of `m`. -/
theorem Module.Basis.repr_map_of_map_basis {ι : Type*} [Finite ι] {R S M N : Type*}
    [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (b : Module.Basis ι R M) (b' : Module.Basis ι S N) {ρ : R →+* S} (u : M →ₛₗ[ρ] N)
    (hu : ∀ i, u (b i) = b' i) (m : M) (i : ι) :
    b'.repr (u m) i = ρ (b.repr m i) := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← b.sum_repr m]
  rw [map_sum]
  have h : ∀ j, u (b.repr m j • b j) = ρ (b.repr m j) • b' j := fun j ↦ by
    rw [map_smulₛₗ, hu]
  rw [Finset.sum_congr rfl fun j _ ↦ h j, b'.repr_sum_self]

end
