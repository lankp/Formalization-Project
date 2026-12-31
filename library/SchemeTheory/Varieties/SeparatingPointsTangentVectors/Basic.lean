/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/SeparatingPointsTangentVectors/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DualNumber
public import Preliminaries.Tags.StacksAttribute

/-!
# Separating points and tangent vectors

Let `k` be an algebraically closed field, let `f : X ⟶ Y` be a morphism of `k`-schemes, let `ℳ`
be a module on `Y` and let `θ : f^* ℳ ≅ ℒ` identify its pullback with a module `ℒ` on `X`. A
family of global sections of `ℳ`, transported to `ℒ` along `θ`, is said to *separate the closed
points* of `X` if for every ordered pair of distinct closed points one member of the family
vanishes at the first and not at the second, and to *separate tangent vectors* if for every
closed point and every nonzero tangent vector there one member of the family vanishes at the
point while its pullback along the tangent vector does not.

This file proves that the first condition makes `f` injective on `k`-points, that the second
makes every tangent map of `f` at a closed point injective, and that an injective-on-points,
proper, formally unramified morphism is a closed immersion. These are the three geometric steps
of the criterion of [Stacks, Tag 0E8S](https://stacks.math.columbia.edu/tag/0E8S) for a linear
system to define a closed immersion into projective space.

## Main definitions

* `AlgebraicGeometry.pullbackSectionTop` is the canonical map `Γ(Y, ℳ) → Γ(X, f^* ℳ)` on global
  sections induced by a morphism `f : X ⟶ Y`.
* `AlgebraicGeometry.VanishesAlong` says that a global section of a module on `X` pulls back to
  zero along a morphism into `X`. Taking the morphism to be the residue-field point of `x` is
  "vanishes at `x`"; taking it to be a dotted tangent arrow is "the pullback by the tangent
  vector is zero".

## Which points are quantified over

The source quantifies conditions (1) and (2) of Tag 0E8S over the **closed points** of `X`, and
so do `AlgebraicGeometry.SeparatesClosedPoints` and
`AlgebraicGeometry.SeparatesTangentVectors` here; `IsClosed {x}` is the only form of the
condition used. For `X` locally of finite type over an algebraically closed field the closed
points correspond bijectively to the `k`-rational points, by Mathlib's
`AlgebraicGeometry.pointEquivClosedPoint`, and that equivalence is how
`AlgebraicGeometry.injective_of_separatesClosedPoints` is applied below; no statement here
quantifies over geometric points of a larger field.

## What is not proved here

Nothing in this file is registered as Tag 0E8S. The three geometric steps proved here
are assembled in the sibling file `SeparatingPointsTangentVectors/ClosedImmersion.lean`, where
condition (2) is converted into formal unramifiedness through
[Stacks, Tag 0B2G](https://stacks.math.columbia.edu/tag/0B2G); so
`AlgebraicGeometry.isClosedImmersion_of_separatesClosedPoints` below still takes formal
unramifiedness as a hypothesis, while the statements there derive it from condition (2).

Neither file produces the canonical morphism `φ_{ℒ,V} : X → 𝐏(V)` attached to a subspace
`V ⊂ H⁰(X, ℒ)` generating `ℒ`, nor the identification `φ_{ℒ,V}^* 𝒪(1) ≅ ℒ` — that is
[Stacks, Tag 0FCY](https://stacks.math.columbia.edu/tag/0FCY). Both are supplied, from the two
separation conditions alone, in `SeparatingPointsTangentVectors/Canonical.lean`, which is where
Tag 0E8S is registered.

## A degenerate case in which the source statement fails

Tag 0E8S asserts its conclusion for an arbitrary subspace `V ⊂ H⁰(X, ℒ)` satisfying (1) and (2),
and its proof opens with "condition (1) implies in particular that the elements of `V` generate
`ℒ`". That implication needs `X` to have at least two closed points: for `X` with a single closed
point both (1) and (2) can hold while `V` generates nothing, and then `φ_{ℒ,V}` does not exist.
Two witnesses, both proper over `k`: `X = Spec k` with `ℒ = 𝒪_X` and `V = 0`, where (1) and (2)
are vacuous and `𝐏(V) = ∅`; and `X = Spec (k[t]/t²)` with `ℒ = 𝒪_X` and `V = k·t`, where (1) is
vacuous, (2) holds because `t` pulls back to a nonzero multiple of `ε` along every nonzero
tangent vector, and `t` lies in the maximal ideal so does not generate `ℒ` at the closed point.
Nothing below asserts that (1) implies generation, and no statement below depends on that
implication. In `SeparatingPointsTangentVectors/Canonical.lean` that implication appears as
`AlgebraicGeometry.generatesStalks_of_separatesClosedPoints`, guarded by the precise side
condition these two witnesses violate — that no closed point of `X` is its only one.

## References

* [Stacks Project, Tag 0E8S](https://stacks.math.columbia.edu/tag/0E8S)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe v u

namespace AlgebraicGeometry

/-! ### Global sections and pullback -/

section Sections

/-- The canonical map `Γ(Y, ℳ) → Γ(X, f^* ℳ)` on global sections attached to a morphism
`f : X ⟶ Y` and a module `ℳ` on `Y`, namely the unit of the pullback-pushforward adjunction
evaluated on the top open. -/
def pullbackSectionTop {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
    M.val.obj (op ⊤) → ((Scheme.Modules.pullback f).obj M).val.obj (op ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op ⊤)

/-- A section of a module on `X` *vanishes along* a morphism `r : T ⟶ X` if it pulls back to the
zero section of `r^* ℒ`. Vanishing along the residue-field point of `x` is vanishing at `x`, and
vanishing along a dotted tangent arrow is vanishing of the pullback by that tangent vector. -/
def VanishesAlong {X T : Scheme.{u}} (r : T ⟶ X) {L : X.Modules} (s : L.val.obj (op ⊤)) : Prop :=
  pullbackSectionTop r L s = 0

end Sections

end AlgebraicGeometry

end
