/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/NoetherianSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Limits of directed systems of Noetherian schemes

## Main definitions

* `AlgebraicGeometry.LimitNoetherianSituation`: a directed inverse system of Noetherian schemes with
  affine transition morphisms and a limit of it.
* `AlgebraicGeometry.LimitNoetherianSituation.limitScheme`: the limit.

## References

* [Stacks Project, Tag 0CNM](https://stacks.math.columbia.edu/tag/0CNM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry

/-- A directed inverse system of Noetherian schemes with affine transition morphisms and a chosen
limiting cone. -/
@[stacks 0CNM]
structure LimitNoetherianSituation (I : Type v) [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] where
  /-- The inverse system `(S_i)`. -/
  system : Iᵒᵖ ⥤ Scheme.{u}
  /-- Every scheme in the system is Noetherian. -/
  noetherian : ∀ i : I, IsNoetherian (system.obj (op i))
  /-- Every transition morphism in the system is affine. -/
  transition_affine : ∀ {i j : Iᵒᵖ} (f : i ⟶ j), IsAffineHom (system.map f)
  /-- The chosen cone whose point is the scheme `S`. -/
  limitCone : Cone system
  /-- The chosen cone is a limit cone. -/
  isLimit : IsLimit limitCone

namespace LimitNoetherianSituation

/-- The limit scheme `S` of a limit-Noetherian situation. -/
abbrev limitScheme {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : LimitNoetherianSituation.{v, u} I) : Scheme.{u} :=
  D.limitCone.pt

end LimitNoetherianSituation

end AlgebraicGeometry
