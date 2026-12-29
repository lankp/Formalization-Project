/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/FactorizationIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison

/-!
# The relative dualizing module does not depend on the factorization

The relative dualizing module `ω_{B/A} = Hom_A(B', A) ⊗_{B'} B` of Tag 0BSZ is computed from a
finite-open factorization `A → B' → B`, and a quasi-finite map of Noetherian rings admits many
such factorizations. That the module is independent of the factorization is the content of
`SchemeTheory.DiscriminantsAndDifferents.DualizingModuleChange` (comparison of the module
computed from a factorization with the one computed from a larger finite algebra inside `B`) and
`SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison` (the canonical comparison
`DCAG.Discriminant.dualizingModuleEquiv` of two factorizations, and its coherence), both of
which this file re-exports.

What remains here is the ring epimorphism half of the flatness/epimorphism pair that the
comparison rests on, obtained by descent along `ULift`.

## Main results

* `DCAG.Discriminant.algebraEpi_of_ulift`: being an epimorphism of algebras descends along
  `ULift`.

## Implementation notes

`finiteOpenFactorization_epi` goes through
`DCAG.Discriminant.specMap_ulift_isOpenImmersion`, which upgrades the affine ring-theoretic
open-immersion data recorded in `DCAG.Discriminant.FiniteOpenFactorization` to a
scheme-theoretic open immersion. The `ULift` appears only because `Spec` needs its two rings in
one universe, and the factorization's intermediate algebra is deliberately left in an
independent universe; `algebraEpi_of_ulift` is what brings the conclusion back down.

## References

* [Stacks Project, Tag 0BT1](https://stacks.math.columbia.edu/tag/0BT1)
* [Stacks Project, Tag 0BT0](https://stacks.math.columbia.edu/tag/0BT0)
* [Stacks Project, Tag 0BSZ](https://stacks.math.columbia.edu/tag/0BSZ)
-/

@[expose] public section

open CategoryTheory Opposite
open scoped TensorProduct

universe u v w

namespace DCAG.Discriminant

/-- If the `ULift` of an algebra map is an epimorphism of algebras, so is the map itself. -/
theorem algebraEpi_of_ulift
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    (h : letI : Algebra (ULift.{w} R) (ULift.{w} S) := ULift.algebra' R (ULift.{w} S)
      Algebra.IsEpi (ULift.{w} R) (ULift.{w} S)) : Algebra.IsEpi R S := by
  let : Algebra (ULift.{w} R) (ULift.{w} S) := ULift.algebra' R (ULift.{w} S)
  rw [Algebra.isEpi_iff_forall_one_tmul_eq] at h ⊢
  intro s
  let e : ULift.{w} (S ⊗[R] S) ≃ₐ[R]
      ULift.{w} S ⊗[ULift.{w} R] ULift.{w} S :=
    Algebra.TensorProduct.uliftEquiv.{w, w, w, w} R R S S
  have hs := congrArg e.symm (h (ULift.up s))
  dsimp [e] at hs
  simp only [Algebra.TensorProduct.uliftEquiv_symm_tmul] at hs
  simpa using congrArg ULift.down hs

end DCAG.Discriminant

end
