/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Simplicial/DerivedSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorsTriangle
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.Grp.Basic
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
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
public import Mathlib.CategoryTheory.Bicategory.Modification.Lax
public import Mathlib.CategoryTheory.PUnit

/-!
# Simplicial systems in derived categories (Stacks 0D9G)

A simplicial system for a simplicial-site situation `S` consists of an object of the
unbounded derived category of abelian sheaves on each component site, together with a map
from the derived inverse image along every simplex map, compatible with composition. It is
*cartesian* when every one of those transition maps is an isomorphism.

## Implementation notes

`derivedInverseImage` localizes the exact abelian inverse image `abelianTransition` of the
actual geometric transition morphism of `S`. Its compositor and unit come from the canonical
*geometric* comparisons `CategoryTheory.SimplicialSiteSituation.canonicalCompositionComparison`
and `canonicalIdentityComparison`, transported through internal abelian groups and then localized.
The localization universe is independent of the universe of the given topoi; `HasDerivedCategory`
specifies a model of localization.

Internalizing and externalizing abelian sheaves are inverse to each other by
`CategoryTheory.Sites.AbelianSheaf.internalExternalIso` and `externalInternalIso`.

## References

* [Stacks Project, Tag 0D9G](https://stacks.math.columbia.edu/tag/0D9G)
-/

@[expose] public noncomputable section

namespace CategoryTheory

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sites

universe u v w w'

namespace Functor

/-- A functor applied to an identity, composed with a morphism, is that morphism. -/
theorem map_id_comp {C : Type*} [Category C] {D : Type*} [Category D]
    (F : C ⥤ D) {X : C} {Y : D} (h : F.obj X ⟶ Y) : F.map (𝟙 X) ≫ h = h := by
  rw [F.map_id, Category.id_comp]

end Functor

end CategoryTheory
