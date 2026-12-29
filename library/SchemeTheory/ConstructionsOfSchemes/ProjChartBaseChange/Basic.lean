/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjChartBaseChange/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjAwayBaseChange.Basic

/-!
# The chart-level base change of `Proj`

Let `A` be a graded `R`-algebra with grading `𝒜 : ℕ → Submodule R A`, let `S` be an `R`-algebra,
and give `S ⊗[R] A` Mathlib's base-changed grading `fun i ↦ (𝒜 i).baseChange S`
(`DCAG.ProjBaseChange.grading`). For `a` homogeneous of degree `d` this file proves the
chart-level content of the base change of `Proj`: the comparison

`(S ⊗[R] 𝒜) 0 ⊗_{𝒜 0} Away 𝒜 a ⟶ Away (S ⊗[R] 𝒜) (1 ⊗ₜ a)`,  `s ⊗ z ↦ s · awayMap z`

is a ring isomorphism.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjChartBaseChange.zeroAlgebra`: the `𝒜 0`-algebra structure on
  `(S ⊗[R] 𝒜) 0` given by `DCAG.AlgebraicGeometry.ProjAwayBaseChange.gradedZeroMap`.

## Implementation notes

The `𝒜 0`-algebra structure `DCAG.AlgebraicGeometry.ProjChartBaseChange.zeroAlgebra` on
`(S ⊗[R] 𝒜) 0`, the induced one `DCAG.AlgebraicGeometry.ProjChartBaseChange.chartAlgebra` on
`Away (S ⊗[R] 𝒜) (1 ⊗ₜ a)` and their compatibility
`DCAG.AlgebraicGeometry.ProjChartBaseChange.isScalarTower_chart` are only local instances: they
depend on the ring homomorphism `DCAG.AlgebraicGeometry.ProjAwayBaseChange.gradedZeroMap`, which
is data.

The numerator map `num` is built with `TensorProduct.liftAddHom` rather than `TensorProduct.lift`,
since its target `S ⊗[R] A` carries no `𝒜 0`-module structure; the balancedness is the identity
`(1 ⊗ₜ c) * s * (1 ⊗ₜ x) = s * (1 ⊗ₜ (c * x))`.

The `𝒜 0`-module structure on the homogeneous pieces is
`DCAG.AlgebraicGeometry.ProjAwayBaseChange.piece₀ 𝒜 i`, a `Submodule (𝒜 0) A` with the same
carrier as `𝒜 i`; `DCAG.AlgebraicGeometry.ProjChartBaseChange.toPiece₀` is the identity map
between the two.

The tensor product here is taken over `𝒜 0`, in contrast to
`DCAG.ProjStandardOpenBaseChange.standardOpenBaseChange`, which identifies
`R' ⊗[R] Away 𝒜 f` with `Away ((𝒜 ·).baseChange R') (1 ⊗ₜ f)`, a tensor product over `R`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open HomogeneousLocalization TensorProduct
open DCAG.ProjBaseChange DCAG.AlgebraicGeometry.ProjAwayBaseChange

universe u

namespace DCAG.AlgebraicGeometry.ProjChartBaseChange

/-! ### Degree-zero scalars as fractions -/

section Fractions

variable {ι B τ : Type*} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] [AddCommMonoid ι]
  [DecidableEq ι] (ℬ : ι → τ) [GradedRing ℬ] {f : B} {d : ι} (hf : f ∈ ℬ d)

/-- Fractions with a common denominator and equal numerators agree. -/
public theorem awayMk_congr (n : ℕ) {x y : B} (hx : x ∈ ℬ (n • d)) (hy : y ∈ ℬ (n • d))
    (h : x = y) : Away.mk ℬ hf n x hx = Away.mk ℬ hf n y hy := by
  subst h
  rfl

end Fractions

/-! ### The degree-zero algebra structures -/

section Algebras

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (S : Type u) [CommRing S] [Algebra R S]

/-- The degree-zero part of the base-changed grading, as an algebra over the degree-zero part of
`𝒜`, along `DCAG.AlgebraicGeometry.ProjAwayBaseChange.gradedZeroMap`. -/
@[instance_reducible]
public def zeroAlgebra : Algebra (𝒜 0) (grading 𝒜 S 0) :=
  (gradedZeroMap 𝒜 S).toAlgebra

attribute [local instance] zeroAlgebra

/-- The structure map of `zeroAlgebra` is `gradedZeroMap`. -/
@[simp]
public theorem algebraMap_zeroAlgebra :
    algebraMap (𝒜 0) (grading 𝒜 S 0) = gradedZeroMap 𝒜 S := rfl

/-- The base-changed chart, as an algebra over the degree-zero part of `𝒜`. -/
@[instance_reducible]
public def chartAlgebra (a : A) :
    Algebra (𝒜 0) (Away (grading 𝒜 S) ((1 : S) ⊗ₜ[R] a)) :=
  ((algebraMap (grading 𝒜 S 0) (Away (grading 𝒜 S) ((1 : S) ⊗ₜ[R] a))).comp
    (gradedZeroMap 𝒜 S)).toAlgebra

attribute [local instance] chartAlgebra

/-- The two degree-zero structure maps into the base-changed chart agree. -/
public theorem isScalarTower_chart (a : A) :
    IsScalarTower (𝒜 0) (grading 𝒜 S 0) (Away (grading 𝒜 S) ((1 : S) ⊗ₜ[R] a)) :=
  .of_algebraMap_eq' rfl

end Algebras

end DCAG.AlgebraicGeometry.ProjChartBaseChange

end
