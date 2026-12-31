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
# The arrow containment of Stacks 03FM: the strong splitting

This file defines the point `u'` of `|U'|` (`AlgebraicGeometry.Space.fibreValuedPoint`), proves
the arrow containment `AlgebraicGeometry.Space.contains_arrows_fibreValuedPoint`, builds
`Z_univ` as a strong splitting of `R|_{U'}` at `u'`
(`AlgebraicGeometry.Space.restrictedStrongSplitting`), and concludes Stacks 03FM,
`AlgebraicGeometry.Space.exists_stronglySplit_of_strongSplittingSituation`.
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

/-! ### The point `u'` of `|U'|` and the strong splitting -/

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
