/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/Normal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# Geometrically normal schemes over a field

A scheme over a field is geometrically normal at a point if, after every field extension, the local
rings at the points above it are normal, and geometrically normal if this holds at every point.

## Main definitions

* `AlgebraicGeometry.IsGeometricallyNormalAt`: geometric normality at a point.
* `AlgebraicGeometry.IsGeometricallyNormal`: geometric normality at every point.

## References

* [Stacks Project, Tag 038M](https://stacks.math.columbia.edu/tag/038M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A scheme `X` over a field `k` is geometrically normal at `x` if, for every field extension
`K / k`, the local rings of `X ×ₖ Spec K` at the points above `x` are normal. -/
@[stacks 038M "part (1)", ega "IV 6.7.6", ega "IV 6.7.8"]
def IsGeometricallyNormalAt (f : X ⟶ Spec (.of k)) (x : X) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K]
    (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})),
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base x' = x →
      IsNormalRing
        ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk x')

/-- A scheme over a field is geometrically normal if it is so at every point. -/
@[stacks 038M "part (2)", ega "IV 6.7.6"]
def IsGeometricallyNormal (f : X ⟶ Spec (.of k)) : Prop :=
  ∀ x : X, IsGeometricallyNormalAt f x

/-- A scheme `X` over `k` is geometrically normal at `x` if and only if, for every field extension
`K / k`, the local rings of `X ×ₖ Spec K` at the points above `x` are normal. -/
@[simp]
theorem isGeometricallyNormalAt_iff (f : X ⟶ Spec (.of k)) (x : X) :
    IsGeometricallyNormalAt f x ↔
      ∀ (K : Type u) [Field K] [Algebra k K]
        (x' : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u})),
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).base x' = x →
          IsNormalRing
            ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).presheaf.stalk x') :=
  Iff.rfl

/-- A scheme over a field is geometrically normal if and only if it is so at every point. -/
@[simp]
theorem isGeometricallyNormal_iff (f : X ⟶ Spec (.of k)) :
    IsGeometricallyNormal f ↔ ∀ x : X, IsGeometricallyNormalAt f x :=
  Iff.rfl

end AlgebraicGeometry
