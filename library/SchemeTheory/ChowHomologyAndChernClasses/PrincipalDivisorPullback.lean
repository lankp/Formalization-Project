/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/PrincipalDivisorPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Proper pushforward of the principal divisor of a pulled-back rational function

Let `C = (S, δ)` be the base situation of chapter 42 of the Stacks Project, let `X` and `Y` be
integral and locally of finite type over `S` with `dim_δ(X) = dim_δ(Y) = n`, and let `p : X ⟶ Y`
be a proper dominant morphism over `S`. For a nonzero rational function `g` on `Y`, pulled back
to `X` along the induced extension `R(Y) ⊆ R(X)` of function fields,

  `p_*(div_X(g)) = [R(X) : R(Y)] div_Y(g)`.

This is the displayed equation in the proof of
[Stacks, Tag 02ST](https://stacks.math.columbia.edu/tag/02ST), that is, Tag 02ST in the case
`L = 𝒪_Y`, where a meromorphic section of `L` is a rational function. It follows from Tag 02RT,
`DCAG.Chow.properPushforward_principalDivisorCycle`, together with the identity
`Nm_{R(X)/R(Y)}(g) = g^{[R(X) : R(Y)]}` for `g ∈ R(Y)^*`, which is Mathlib's
`Algebra.norm_algebraMap`, and the additivity of the principal divisor in the function.

## Main results

* `AlgebraicGeometry.Scheme.ord_pow` — the order of vanishing of a power.

## What this is not

No declaration here carries the `@[stacks 02ST]` attribute, and this is **not** Tag 02ST. The
tag states the identity

  `p_*(div_{p^*L}(p^*s)) = [R(X) : R(Y)] div_L(s)`

for an arbitrary invertible module `L` on `Y` and a nonzero meromorphic section `s` of `L`,
together with its consequence for the first Chern class cap product. Two things stand between
this file and that statement, and neither is here:

* the pullback `p^*s` of a meromorphic section. In the generic-stalk model used throughout
  `StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder` a meromorphic section of `L` is an
  element of the stalk `L_η` at the generic point, and no map
  `L_{η_Y} → (p^*L)_{η_X}` is defined anywhere in this repository. The ingredients for it are
  `AlgebraicGeometry.pullbackUnitSections` and its naturality in the open,
  `AlgebraicGeometry.pullbackUnitSections_naturality`, in
  `DCAG.AlgebraicGeometry.F3b.PullbackSections.Qcqs`;
* the identification of coordinates. `DCAG.Divisors.orderOfVanishing` reads
  `ord_{Z, L}(s)` through a basis of the stalk `L_ξ` at the generic point of `Z` and the
  coordinate of `s` in it (`DCAG.Divisors.IsCoordinateAt`). Reducing Tag 02ST to the equation
  of this file at each point `y` of `Y` amounts to: a basis `m` of `L_y` pulls back to a basis
  of `(p^*L)_x` for every `x` above `y`, and the coordinate of `p^*s` in it is the image of the
  coordinate of `s` in `m` under `R(Y) → R(X)`.

With those two in place the reduction is pointwise and needs no locality argument on `Y`: for
each `y` one basis of `L_y` serves the whole fibre `p^{-1}(y)`, and the equation below applies to
the single rational function it produces.

## References

* [Stacks Project, Tag 02ST](https://stacks.math.columbia.edu/tag/02ST)
* [Stacks Project, Tag 02RT](https://stacks.math.columbia.edu/tag/02RT)
* [Stacks Project, Tag 02RP](https://stacks.math.columbia.edu/tag/02RP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- The order of vanishing of a power of a nonzero rational function is the multiple of its
order of vanishing, the companion of `AlgebraicGeometry.Scheme.ord_mul`. -/
theorem ord_pow {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {g : X.functionField} (hg : g ≠ 0) (m : ℕ) (x : X) :
    X.ord (g ^ m) x = m * X.ord g x := by
  induction m with
  | zero =>
    have h := X.ord_mul (x := x) (f := 1) (g := 1)
      (one_ne_zero (α := X.functionField)) (one_ne_zero (α := X.functionField))
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ m ih =>
    rw [pow_succ, X.ord_mul (pow_ne_zero m hg) hg, ih]
    push_cast
    ring

end AlgebraicGeometry.Scheme

end
