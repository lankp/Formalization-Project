/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CoherentStack.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points

/-!
# The situation of coherent sheaves with proper support

[Stacks, Tag 08KB] considers a morphism $X \to Y$ of algebraic spaces of finite presentation and
the coherent modules on the base changes $X_T$ to schemes `T` over `Y`.

## Main definitions

* `AlgebraicGeometry.Space.CoherentSituation`: the morphism, with the base changes $X_T$.

## References

* [Stacks, Tag 08KB]
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

/-- A morphism $f \colon X \to Y$ of finite presentation of algebraic spaces over `S`, the situation
of [Stacks, Tag 08KB]. -/
@[stacks 08KB "the relative algebraic space"]
structure CoherentSituation (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) where
  /-- The source of the morphism. -/
  X : AlgebraicSpaces B S hS
  /-- The target of the morphism. -/
  Y : AlgebraicSpaces B S hS
  /-- The morphism. -/
  f : X ⟶ Y
  /-- The morphism is of finite presentation. -/
  finitePresentation : IsFinitePresentation B S hS f.hom

namespace CoherentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (D : CoherentSituation B S hS)

/-- The base change $X_T = X \times_Y T$ to a scheme `T` over `Y`. -/
abbrev space (T : SchemesOver D.Y) : AlgebraicSpaces B S hS := baseChangeSpace D.f T

/-- The projection $X_T \to T$. -/
abbrev projection (T : SchemesOver D.Y) : D.space T ⟶ (schemeSpaceFunctor B S hS).obj T.left :=
  baseChangeInclusion D.f T

/-- The morphism $X_T \to X_{T'}$ induced by a morphism $T \to T'$ of schemes over `Y`. -/
abbrev relativeMap {T T' : SchemesOver D.Y} (h : T ⟶ T') : D.space T ⟶ D.space T' :=
  baseChangeMap D.f h

end CoherentSituation

end AlgebraicGeometry.Space
