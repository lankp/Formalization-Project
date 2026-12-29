/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/ShiftHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Preliminaries.MoreOnAlgebra.HomComplex.TensorHom

/-!
# Shifts of Hom complexes

Let `R` be a commutative ring, let `M` and `K` be cochain complexes of `R`-modules and let `a`
and `b` be integers. Shifting the Hom complex `Hom^•(M, K)` by `a - b` canonically identifies it
with the Hom complex `Hom^•(M[b], K[a])` from the `b`-shift of the source to the `a`-shift of
the target. Transporting that identification into a morphism
`Hom^•(M, K) ⟶ Hom^•(M[b], K[a])[b - a]` multiplies a degree-`n` cochain by `(-1)^(n b)` before
reindexing.

## Main results

The specification carried by `homComplexShiftIso` is the content of the tag: its first conjunct
gives the degreewise sign `(-1)^(n b)` relating the isomorphism to the evident reindexing of
homogeneous components, and its second conjunct is the differential calculation, namely that the
differential in the shifted target is `(-1)^b` times the reindexed source differential.

## Implementation notes

The Hom complex is `CochainComplex.HomComplexR`. The unscaled reindexing appearing in the
specification is written out explicitly on homogeneous components, as the cochain whose
`(p, q)`-component is the component of the original cochain at `(p + b, q + a)`, conjugated by
the canonical identifications of the terms of a shifted complex. Because the degree-dependent
sign `(-1)^(n b)` is what turns that reindexing into a morphism of complexes, the two conjuncts
have to be stated separately: the second one is about the reindexing before the sign is
inserted.

The isomorphism is bundled with its specification as a subtype rather than being defined and
then characterized, because the specification is what the source asserts and the underlying
identification is only determined up to the stated formulas.

Universes are left fully general: the ring and the module universe are independent, since no
tensor product of complexes occurs.

## References

* [The Stacks Project, Tag 0FNN](https://stacks.math.columbia.edu/tag/0FNN)
-/

@[expose] public section

open CategoryTheory
open CochainComplex.HomComplex

namespace CochainComplex.HomComplex

section ShiftHom

/-- Multiplication by the sign `(-1)^k`, as an `R`-linear automorphism of a module. -/
public noncomputable def negOnePowLinearEquiv (R V : Type*) [CommRing R]
    [AddCommGroup V] [Module R V] (k : ℤ) : V ≃ₗ[R] V where
  toFun x := k.negOnePow • x
  invFun x := k.negOnePow • x
  left_inv x := by
    change k.negOnePow • (k.negOnePow • x) = x
    rw [smul_smul, Int.units_mul_self, one_smul]
  right_inv x := by
    change k.negOnePow • (k.negOnePow • x) = x
    rw [smul_smul, Int.units_mul_self, one_smul]
  map_add' x y := by simp
  map_smul' r x := smul_comm k.negOnePow r x

end ShiftHom

end CochainComplex.HomComplex

end
