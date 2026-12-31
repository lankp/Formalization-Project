/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedFibreBettiNumbers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedModulePullbacksExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CommonBigSites

/-!
# Field-valued points as morphisms of algebraic spaces

Let `Y` be an algebraic space over a scheme `S`.  A point of `Y` is represented by a field-valued
point `p : Spec(k) ⟶ Y` (Stacks 03BU).  The derived fibre of `K ∈ D(𝒪_Y)` at `p` is the derived
pullback `Lp^*K` along the morphism of algebraic spaces defined here.

## Main definitions

* `AlgebraicGeometry.Space.FieldValuedPoint.toSpace`: the morphism `Spec(k) ⟶ Y` of algebraic
  spaces of a field-valued point.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/- The standard model of the derived category is forced by
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullback`. -/
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace FieldValuedPoint

variable {Y : AlgebraicSpaces B S hS}

/-- The morphism `Spec(k) ⟶ Y` of algebraic spaces corresponding to a field-valued point of `Y`,
by the Yoneda lemma. -/
def toSpace (p : FieldValuedPoint B S hS Y.1) : schemeSpace p.siteObject ⟶ Y :=
  ObjectProperty.homMk (yonedaEquiv.symm p.value)

end FieldValuedPoint

variable (Y : AlgebraicSpaces B S hS)

/-- The morphism of a field-valued point of `Y'` followed by `g : Y' ⟶ Y` is the morphism of the
image field-valued point of `Y`. -/
theorem FieldValuedPoint.toSpace_map {Y' : AlgebraicSpaces B S hS} (g : Y' ⟶ Y)
    (p : FieldValuedPoint B S hS Y'.1) :
    (p.map B S hS Y'.1 g.hom).toSpace = p.toSpace ≫ g := by
  apply ObjectProperty.hom_ext
  change yonedaEquiv.symm (g.hom.app _ p.value) = yonedaEquiv.symm p.value ≫ g.hom
  rw [yonedaEquiv_symm_naturality_right]

end AlgebraicGeometry.Space

end
