/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/CurveDeltaDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.Degrees.ZeroCycleDegree
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Glueing.ProjectiveLineFiniteType
public import SchemeTheory.Schemes.Glueing.ProjectiveLineSeparated
public import SchemeTheory.Varieties.Curve.Defs
public import Preliminaries.Topology.Dimension.LocalKrullDim

/-!
# The delta-dimension of an integral scheme over a field is its topological dimension

Over `DCAG.Chow.fieldChowSituation k` — the spectrum of a field with the constant-zero
dimension function — the delta-dimension of an integral scheme `X` locally of finite type over
`k` is the topological Krull dimension of `X`: `dim_δ(X) = n` as soon as `dim(X) = n`.

Both directions of the comparison are Stacks 02QO, available here as
`DCAG.Chow.topologicalKrullDim_eq_relativeDimension_toNat` and
`DCAG.Chow.relativeDimension_nonneg`: over a Jacobson base whose dimension function vanishes at
closed points, the dimension of an integral closed subscheme is the relative dimension at its
generic point, and that relative dimension is nonnegative. The spectrum of a field is Jacobson
and its dimension function is identically zero, so both hypotheses are free; taking the closed
subscheme to be `X` itself gives the statement.

## Implementation notes

The dimension hypothesis is stated as `topologicalKrullDim X = (n : WithBot ℕ∞)` for a natural
number `n`: that is the form in which the dimension of the projective line is available, and the
two coercion towers `ℕ → ℕ∞ → WithBot ℕ∞` and `ℤ → WithTop ℤ → DCAG.Chow.EInt` meet only
through a literal natural number.

The base scheme of `DCAG.Chow.fieldChowSituation k` is `Spec k` definitionally but not
reducibly, so an instance such as `LocallyOfFiniteType` found for a morphism to `Spec k` is not
found again for the same morphism viewed over the base of the situation. Each statement below
therefore takes its morphism with target `(fieldChowSituation k).S`, and the application to the
projective line supplies the instance by hand.

## References

* [Stacks Project, Tag 02QO](https://stacks.math.columbia.edu/tag/02QO)
* [Stacks Project, Tag 02QP](https://stacks.math.columbia.edu/tag/02QP)
* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

variable {k : Type u} [Field k]

/-- The base scheme of `DCAG.Chow.fieldChowSituation k`, the spectrum of a field, is a Jacobson
space. -/
instance fieldChowSituation_jacobsonSpace (k : Type u) [Field k] :
    JacobsonSpace (fieldChowSituation k).S :=
  inferInstanceAs (JacobsonSpace (AlgebraicGeometry.Spec (CommRingCat.of k)))

end DCAG.Chow

end
