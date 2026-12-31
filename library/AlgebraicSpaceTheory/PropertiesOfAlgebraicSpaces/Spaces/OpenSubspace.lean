/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# The schematic locus of an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.schematicLocus`: the supremum of the open subspaces of `F` represented by
  a scheme over `S`.

## Main results

* `AlgebraicGeometry.Space.le_schematicLocus`: it contains every open subspace represented by a
  scheme.

## References

* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The schematic locus of `F`: the union of all open subspaces of `F` represented by a scheme over
`S`. -/
@[stacks 03JH "schematic locus"]
def schematicLocus (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Subfunctor F :=
  sSup {G : Subfunctor F | IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable}

/-- Every open subspace represented by a scheme over `S` is contained in the schematic locus. -/
@[stacks 03JH "maximality"]
theorem le_schematicLocus (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (G : Subfunctor F)
    (hG : IsOpenSubspace B S hS G) (hGrep : G.toFunctor.IsRepresentable) :
    G ≤ schematicLocus B S hS F :=
  le_sSup ⟨hG, hGrep⟩

end AlgebraicGeometry.Space

end
