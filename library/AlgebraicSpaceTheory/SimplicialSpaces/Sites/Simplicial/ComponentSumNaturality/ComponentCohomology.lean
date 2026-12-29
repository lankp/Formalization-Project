/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Simplicial/ComponentSumNaturality/ComponentCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Colimits
public import Mathlib.Algebra.Category.Grp.Basic
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Coverage
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Mathlib.Algebra.Category.MonCat.Shrink
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Logic.Small.Set
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison

/-!
# Cohomology over an object of a simplicial component

Stacks 0DBZ says that for a simplicial-site situation of Stacks 09WE, the cohomology of an
abelian sheaf on the total site over an object lying in one simplicial degree agrees with the
cohomology, over that object, of the restriction of the sheaf to that degree.

Restriction is the pullback of sheaves along the cocontinuous component inclusion, and cohomology
is Mathlib's `Ext`-based `CategoryTheory.Sheaf.H'`. The statement is an instance of
`DCAG.Cohomology.BiggerSite.cohomologyObjIso` — Stacks 03YU, statement 2, objectwise — whose
one non-formal hypothesis is the exactness of the abelian lower shriek along the functor
concerned. For a component inclusion that hypothesis is Stacks 09WG (7), supplied by
`DCAG.Sites.ComponentSumFormula.preservesMonomorphisms_sheafPullback_componentFunctor`.

## Main results

* `DCAG.Cohomology.SimplicialComponent.extChgUnivAddEquiv`: Mathlib's
  `CategoryTheory.Abelian.Ext.chgUniv` is additive, so the `Ext`-group of an abelian category does
  not depend on its auxiliary universe even as an abelian group.

## Implementation notes

`DCAG.Cohomology.BiggerSite.cohomologyObjIso` is available only for `Ext` in the morphism
universe of the sites, because the corepresentation it is transported along identifies sections
over an object with a `preadditiveCoyoneda`, whose values live in that universe; the
implementation notes of
`library/Preliminaries/CommutativeAlgebra/CohomologyPresheaf/SiteSectionsComparison.lean` record
this. The statement
below is for an arbitrary `Ext` universe, and the two are bridged by
`extChgUnivAddEquiv`: Mathlib's `CategoryTheory.Abelian.Ext.chgUniv` is a bijection of the two
`Ext`-groups, and it is additive because `CategoryTheory.Abelian.Ext.homEquiv_chgUniv` says it
commutes with the identification of an `Ext`-group with a group of morphisms of the derived
category, along which the group structure on `Ext` is defined. Note that the two cohomology groups
live in *different* categories — `AddCommGrpCat` at two universes — so the bridge cannot be an
isomorphism and has to be an additive equivalence.

The four instance binders are those of the tagged statement, kept verbatim. `HasSheafify J Ab` is in
fact an
instance for every Grothendieck topology on a small site, and so is `HasExt` in the site's own
universe; both are therefore redundant, but `CategoryTheory.HasSheafify` and
`CategoryTheory.HasExt` are `Prop`-valued classes, so a redundant binder cannot make the statement
about a different sheafification.

## References

* [Stacks Project, Tag 03YU](https://stacks.math.columbia.edu/tag/03YU)
* [Stacks Project, Tag 09WE](https://stacks.math.columbia.edu/tag/09WE)
* [Stacks Project, Tag 09WG](https://stacks.math.columbia.edu/tag/09WG)
* [Stacks Project, Tag 0DBZ](https://stacks.math.columbia.edu/tag/0DBZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

universe w w' v u

namespace DCAG.Cohomology.SimplicialComponent

section Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasExt.{w'} C]

/-- **`CategoryTheory.Abelian.Ext.chgUniv` is additive.** The abelian group structure on an
`Ext`-group is transported from a group of morphisms of the derived category along
`CategoryTheory.Abelian.Ext.homEquiv`, and
`CategoryTheory.Abelian.Ext.homEquiv_chgUniv` says that the change of universe commutes with that
identification. -/
theorem extChgUniv_add {X Y : C} {n : ℕ} (e₁ e₂ : Ext.{w} X Y n) :
    Ext.chgUniv.{w'} (e₁ + e₂) = Ext.chgUniv.{w'} e₁ + Ext.chgUniv.{w'} e₂ := by
  let := HasDerivedCategory.standard C
  refine (Ext.homEquiv (X := X) (Y := Y) (n := n)).injective ?_
  have h := Ext.homEquiv_chgUniv (e₁ + e₂)
  have h1 := Ext.homEquiv_chgUniv e₁
  have h2 := Ext.homEquiv_chgUniv e₂
  rw [h]
  change (e₁ + e₂).hom = (Ext.chgUniv.{w'} e₁ + Ext.chgUniv.{w'} e₂).hom
  rw [Ext.add_hom, Ext.add_hom]
  exact (congrArg (fun z => z + Ext.hom e₂) h1.symm).trans
    (congrArg (fun z => Ext.hom (Ext.chgUniv.{w'} e₁) + z) h2.symm)

/-- **An `Ext`-group does not depend on its auxiliary universe, as an abelian group.** This is
`CategoryTheory.Abelian.Ext.chgUniv` promoted to an additive equivalence. -/
def extChgUnivAddEquiv {X Y : C} {n : ℕ} : Ext.{w} X Y n ≃+ Ext.{w'} X Y n :=
  { Ext.chgUniv.{w'} with map_add' := extChgUniv_add }

end Ext

end DCAG.Cohomology.SimplicialComponent

end
