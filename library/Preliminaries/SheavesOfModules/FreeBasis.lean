/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/FreeBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.SheavesOfModules.Differential

/-!
# Bases for the sectionwise exterior powers of a finite free presheaf of modules

`StacksFrontier.AlgebraicGeometry.Koszul.Sheaf.Sequence` builds `PresheafOfModules.finFree O r`, the
free presheaf of modules of rank `r` over a presheaf of commutative rings `O`, whose sections over
`X` are the `r`-tuples of sections of `O`. Its sectionwise exterior power of degree `n` is the
degree-`n` piece of the Koszul complex `K_•(O, f₁, …, f_r)` of Stacks tag 062L.

This file equips those exterior powers with a basis which is **natural in `X`**: the index type is
the set of `n`-element subsets of `Fin r`, which does not depend on the object, and the restriction
maps carry each basis vector to the basis vector with the same index. So the degree-`n` piece of
the Koszul complex is free of rank `C(r, n)` over the structure presheaf, uniformly in `X`.

## Main results

* `Module.Basis.repr_map_of_map_basis`: a semilinear map which takes a basis to a basis transports
  coordinates by the ring homomorphism.

## Implementation notes

**Everything is spelled with `(O ⋙ forget₂ CommRingCat RingCat).obj X` as the ring of sections.**
A presheaf of modules is indexed by a presheaf of rings, so that is the spelling in which the
module instance on the sections of `finFree O r` and on the sections of its exterior powers is
found. Writing `O.obj X` instead names the same ring, but its `Semiring` instance is reached
through `CommRingCat` rather than through `RingCat`, and a definitional unfolding that compares the
two exhausts the elaborator's budget on these types; so a statement mixing the two spellings is
written only where the consumer forces it.

**The standard basis section is given a name of its own.** The sections of `finFree O r` over `X`
are the functions `Fin r → O(X)` definitionally, so `Pi.single k 1` is such a section; but the
module instances Lean finds at the two spellings of that type are different terms, and an exterior
power formed at the wrong one is not the one the sectionwise exterior algebra talks about.
`finFreeSingle` fixes the spelling once, and every statement below is phrased through it.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 062L](https://stacks.math.columbia.edu/tag/062L)
-/

@[expose] public section

open CategoryTheory Opposite

open scoped ExteriorAlgebra

universe u v w

/-- **A semilinear map matching two bases transports coordinates along its ring homomorphism.**
If `u` is `ρ`-semilinear and carries the `i`-th vector of a basis `b` of the source to the `i`-th
vector of a basis `b'` of the target, then the `i`-th coordinate of `u m` is the image under `ρ`
of the `i`-th coordinate of `m`. -/
theorem Module.Basis.repr_map_of_map_basis {ι : Type*} [Finite ι] {R S M N : Type*}
    [CommRing R] [CommRing S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (b : Module.Basis ι R M) (b' : Module.Basis ι S N) {ρ : R →+* S} (u : M →ₛₗ[ρ] N)
    (hu : ∀ i, u (b i) = b' i) (m : M) (i : ι) :
    b'.repr (u m) i = ρ (b.repr m i) := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← b.sum_repr m]
  rw [map_sum]
  have h : ∀ j, u (b.repr m j • b j) = ρ (b.repr m j) • b' j := fun j => by
    rw [map_smulₛₗ, hu]
  rw [Finset.sum_congr rfl fun j _ => h j, b'.repr_sum_self]

end
