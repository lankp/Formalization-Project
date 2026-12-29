/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleQuotientPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SmallSite

/-!
# Presentations of a quotient sheaf in an arbitrary universe

The quotient sheaf of a pre-relation on the big fppf site of `S` takes its values in `Type u`,
the universe of morphisms of `S`-schemes. This file lifts the quotient construction to
`Type (max u v)`: the quotient presheaf is composed with `ULift` before sheafification, and the
relation is the kernel pair of the canonical map from the lifted functor of points.

## Main definitions

* `AlgebraicGeometry.Space.EtalePresentation` is a presentation of a sheaf with values in an
  arbitrary universe by an étale equivalence relation, with representability measured against
  `CategoryTheory.uliftYoneda`.

## References

* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Groupoids

universe u v w

namespace AlgebraicGeometry.Space

/-- For a fully faithful functor `F` presenting a site of `S`-schemes, the restricted functor
of points of `F.obj U` is the presheaf represented by `U`. -/
def pointsYonedaIso {C : Type v} [Category.{u} C] {S : Scheme.{u}} (F : C ⥤ Over S)
    [F.Full] [F.Faithful] (U : C) : points F (F.obj U) ≅ yoneda.obj U := by
  let hF : F.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful F
  refine NatIso.ofComponents (fun X ↦ Equiv.toIso hF.homEquiv.symm) ?_
  intro X Y f
  ext g
  simp [points, hF, Functor.FullyFaithful.homEquiv, Functor.FullyFaithful.ofFullyFaithful]

end AlgebraicGeometry.Space

end
