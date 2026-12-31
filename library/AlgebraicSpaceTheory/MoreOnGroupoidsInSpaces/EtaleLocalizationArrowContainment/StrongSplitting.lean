/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EtaleLocalizationArrowContainment/
StrongSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.EtaleLocalizationStrongSplitting
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.Splittings
public import Preliminaries.Tags.StacksAttribute

/-!
# Field-valued points from sections over a residue field

Let `u` be a point of the object scheme of a groupoid scheme.  A section of an algebraic space over
the spectrum of the residue field at `u` determines a field-valued point of the space,
`AlgebraicGeometry.Space.residueSectionValuedPoint`.  For the étale localization of the groupoid at
`u` the space is the object space of the finite part of the source, and the point is the one over
`u`.

## References

* [Stacks Project, Tag 03FM](https://stacks.math.columbia.edu/tag/03FM)
-/
@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry.Space

open GroupoidInAlgebraicSpaces

section Fibre

variable {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S)
  (C : BigFppfSite.{u}) (hS : C.Contains S) (hU : C.Contains G.objects.left)
  (hR : C.Contains G.arrows.left) (u : G.objects.left)
  (hK : C.Contains (Spec (G.objects.left.residueField u)))
  (hP : C.Contains (pullback G.source G.target).left)
  (F : FinitePartUniversalOpen (G.realization C hS hU hR hP))
  (W : (G.source.left.fiber u).Opens)
  (hW : ∀ x : G.source.left.fiber u,
    x ∈ W ↔ G.target.left (G.source.left.fiberι u x) = u)
  (hWfin : AlgebraicGeometry.IsFinite (W.ι ≫ G.source.left.fiberToSpecResidueField u))

/-! ### The field-valued point of a section -/

/-- The field-valued point of an algebraic space determined by a section of it over the
spectrum of the residue field at `u`. -/
def residueSectionValuedPoint (X : AlgebraicSpaces C S hS)
    (v : X.obj.obj (Opposite.op (schemeSiteObject C hS (X := residueOver G u) hK))) :
    FieldValuedPoint C S hS X.obj where
  carrier := G.objects.left.residueField u
  contained := hK
  toBase := G.objects.left.fromSpecResidueField u ≫ G.objects.hom
  value := v

end Fibre

end AlgebraicGeometry.Space

end
