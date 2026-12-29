/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SimplicialSpaces/EtaleSubsites.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Over
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleLocalization
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Coverage
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.Tactic.CategoryTheory.Slice
public import Mathlib.CategoryTheory.Bicategory.Modification.Lax
public import Mathlib.CategoryTheory.PUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC

/-!
# The affine and scheme subsites of the small étale site of a simplicial algebraic space

Let `a : U → X` be an augmented simplicial algebraic space and `U_{spaces, étale}` the site of
Lemma 09WC of the simplicial object in sites `n ↦ U_{n, spaces, étale}` (Section 0DE7). Its full
subcategories `U_{affine, étale} ⊂ U_étale ⊂ U_{spaces, étale}` of the objects whose underlying
algebraic space is an affine scheme, respectively a scheme, with the topologies induced from
`U_{spaces, étale}`, have the same topos: every object of `U_{spaces, étale}`, an algebraic space
étale over some `U_n`, is covered by affine étale charts through each of its points.

## Implementation notes

The source endows `U_{affine, étale}` and `U_étale` with their natural topologies, those of
Lemma 09WC for the simplicial objects in sites `n ↦ U_{n, affine, étale}` and
`n ↦ U_{n, étale}`. Here they carry the topologies induced from `U_{spaces, étale}`; in each
degree the coverings are the families of étale morphisms jointly surjective on points, as in
Lemma 04JS and Definition 03ED, and the families of `U_{spaces, étale}` covering in a single
degree are such families.

## References

* [Stacks Project, Tag 0DE7](https://stacks.math.columbia.edu/tag/0DE7)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (A : SimplicialObject.Augmented (AlgebraicSpaces B S hS))

/-- The algebraic space represented by an object of the big fppf site over `S`. -/
abbrev representedSpace (W : BigFppfOver B S hS) : AlgebraicSpaces B S hS :=
  ⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩

end AlgebraicGeometry.Space

end
