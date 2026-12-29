/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GradedAlgebra/Veronese.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Veronese subrings of a finitely generated graded ring are generated in degree one

Throughout, fix a graded ring `S`. Following the Stacks Project (Tag 00JL), this
means a commutative ring `S` together with a direct sum decomposition of its
underlying additive group `S = ⨁_{d ≥ 0} S_d` indexed by the non-negative
integers `d ≥ 0`, such that `1 ∈ S_0` and `S_d · S_e ⊆ S_{d+e}` for all
`d, e ≥ 0`. In particular each `S_d` is an `S_0`-module, `S_0` is a subring of
`S`, and there are no nonzero elements in negative degrees.

We model such an `S` as a commutative ring `A` together with a family
`𝒜 : ℕ → σ` of additive subgroups (a `SetLike` family) such that `[GradedRing 𝒜]`
holds. In this version of Mathlib the class `GradedRing 𝒜` bundles together:
* `SetLike.GradedMonoid 𝒜`, i.e. `1 ∈ 𝒜 0` and `𝒜 i · 𝒜 j ⊆ 𝒜 (i + j)`; and
* `DirectSum.Decomposition 𝒜`, i.e. the additive group of `A` is the *direct sum*
  `⨁_{d} 𝒜 d` (every element decomposes uniquely into finitely many homogeneous
  pieces).
Thus `[GradedRing 𝒜]` is exactly the genuine graded-ring decomposition required
by the problem; in particular the exhaustiveness and uniqueness of the
homogeneous decomposition are part of the hypothesis (they are recorded by
`GradedRing.toDecomposition : DirectSum.Decomposition 𝒜`). Since the index type
is `ℕ`, the "no nonzero elements in negative degrees" condition is built in. The
degree-zero part `S_0` is the subring `SetLike.GradeZero.subring 𝒜`, over which
`A` is an algebra.

If `A` is finitely generated as an `S_0`-algebra, then for all
sufficiently divisible `d` the Veronese subring `S^{(d)} = ⨁_{n} S_{nd}` is
generated in degree `1` over `S_0`, i.e. for every `n ≥ 1` the `S_0`-module
`S_{nd}` is spanned by the `n`-fold products `g_1 ⋯ g_n` with each `g_i ∈ S_d`.
-/

@[expose] public section

namespace DCAG.Veronese

variable {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The reindexed family of components `n ↦ S_{nd}` is again a graded monoid: it
contains `1` in degree `0` and is closed under multiplication of degrees. This is
the multiplicative skeleton of the Veronese subring `S^{(d)}` viewed as a graded
ring with `(S^{(d)})_n = S_{nd}`. -/
@[ega "II 2.1.1" "partial"]
instance veroneseGradedMonoid (d : ℕ) :
    SetLike.GradedMonoid (fun n => 𝒜 (n * d)) where
  one_mem := by simpa using SetLike.GradedOne.one_mem (A := 𝒜)
  mul_mem := by
    intro i j gi gj hi hj
    rw [add_mul]
    exact SetLike.GradedMul.mul_mem hi hj

end DCAG.Veronese
