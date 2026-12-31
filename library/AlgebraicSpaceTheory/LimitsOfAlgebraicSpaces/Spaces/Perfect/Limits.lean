/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/Limits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine

/-!
# Directed inverse systems of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.DescentSituation`: a directed inverse system of quasi-compact and
  quasi-separated algebraic spaces with affine transition morphisms, a limit that is an algebraic
  space, and an index.

## References

* [Stacks Project, Tag 09RH](https://stacks.math.columbia.edu/tag/09RH)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry.Space

/-- A directed inverse system of quasi-compact and quasi-separated algebraic spaces over `S` with
affine transition morphisms, with a limit cone and an index. -/
@[stacks 09RH, stacks 084R, stacks 0CPY]
structure DescentSituation (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (I : Type v) [Preorder I] [IsDirected I (· ≤ ·)] where
  /-- The inverse system. -/
  system : Iᵒᵖ ⥤ ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
  /-- Every stage is an algebraic space over `S`. -/
  algebraicSpace : ∀ i : I, IsAlgebraicSpace B S hS (system.obj (Opposite.op i))
  /-- Every transition morphism is affine. -/
  transition_affine : ∀ {i j : Iᵒᵖ} (f : i ⟶ j), IsAffineHom B S hS (system.map f)
  /-- Every stage is quasi-compact. -/
  quasiCompact : ∀ i : I, IsQuasiCompactSpace B S hS (system.obj (Opposite.op i))
  /-- Every stage is quasi-separated. -/
  quasiSeparated :
    ∀ i : I, IsAbsolutelyQuasiSeparated B S hS (system.obj (Opposite.op i))
  /-- The cone. -/
  limitCone : Cone system
  /-- It is a limit. -/
  isLimit : IsLimit limitCone
  /-- The limit is an algebraic space over `S`. -/
  limitAlgebraicSpace : IsAlgebraicSpace B S hS limitCone.pt
  /-- The index. -/
  base : I

end AlgebraicGeometry.Space
