/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ExtensionZeroCoherent/DeligneSystemHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import SchemeTheory.Schemes.Duality.ExtensionZeroCoherent.SheafSubmodule
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Order.Monotone.Basic
public import Preliminaries.CohomologyOfSheaves.RestrictExact

/-!
# Maps out of a Deligne system

Let `j : U ⟶ X` be an open immersion of Noetherian schemes. A *Deligne system* is an inverse
system `(K_n)` in `D^b_{Coh}(𝒪_X)` isomorphic to `(𝓘^n 𝓕^•)` for a bounded complex `𝓕^•` of
coherent `𝒪_X`-modules and a quasi-coherent ideal sheaf `𝓘` with `V(𝓘) = X ∖ U`. Because the
transition maps of `(𝓘^n 𝓕^•)` restrict to isomorphisms on `U`, the restricted system
`(K_n|_U)` is constant; its value `K` is an object of `D^b_{Coh}(𝒪_U)`, and Stacks 0G2H
identifies

`colim_n Hom_X(K_n, L) = Hom_U(K, L|_U)`

for every `L` in `D^b_{Coh}(𝒪_X)`. This file sets up the geometry of that statement: the
category `D^b_{Coh}(𝒪_X)`, the structure of a Deligne system, the pro-object of
`Pro-D^b_{Coh}(𝒪_X)` it determines, and the canonical restriction transformation
`colim_n Mor_X(K_n, -) ⟶ Mor_U(K, (-)|_U)` whose bijectivity is the displayed identification.
It then derives from that identification the pro-category form of Stacks 0G2H and the unique
lifting of morphisms of Stacks 0G4L(1).

## Main definitions

* `AlgebraicGeometry.BoundedCoherentDerived`: the category `D^b_{Coh}(𝒪_X)`.

## Implementation notes

**What is assumed.** The identification of Stacks 0G2H is carried as the field
`AlgebraicGeometry.DeligneSystem.Value.isIso_restrictionNatTrans` of a structure, that is, it
is *supplied as data*: its proof in the source is a dévissage on `L` followed by an Artin-Rees
induction resting on the first display of [Stacks, Tag 01YB], and is not formalized here. This
is the same device by which `CategoryTheory.DeligneSystemAssignment` carries it for Stacks
0G4N. What the field assumes is the bijectivity of one explicitly constructed, canonically
characterized transformation, so nothing is hidden in its shape; and both results below are
proofs from it, following the argument of the source.

**The index category.** `CategoryTheory.Pro.coyonedaColim` takes the colimit over a copy of
`ℕᵒᵖ` lifted into the morphism universe of the ambient category, so `colim_n Hom_X(K_n, L)` is
literally a colimit over that lifted copy. `CategoryTheory.Pro.natToLiftedIndex` exhibits `ℕ`
as a cofinal subdiagram of it, which is what makes the colimit the one indexed by the natural
numbers.

**Universes.** `AlgebraicGeometry.BoundedCoherentDerived` is the full subcategory of the
derived category of `𝒪_X`-modules taken with `CategoryTheory.HasDerivedCategory.standard`, the
localization in the larger universe; this is the choice under which the derived category of a
scheme is available at all.

## References

* [Stacks Project, Tag 0G2G](https://stacks.math.columbia.edu/tag/0G2G)
* [Stacks Project, Tag 0G2H](https://stacks.math.columbia.edu/tag/0G2H)
* [Stacks Project, Tag 0G4L](https://stacks.math.columbia.edu/tag/0G4L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] HasDerivedCategory.standard

universe v u

namespace CategoryTheory.Pro

/-- The index category of a lifted inverse sequence is connected: it is equivalent to the
cofiltered category `ℕᵒᵖ`. -/
public instance isConnected_liftedSequenceIndex :
    IsConnected (ULiftHom.{v} (ULift.{v} ℕᵒᵖ)) :=
  have : IsConnected ℕ := IsFiltered.isConnected ℕ
  have : IsConnected (ℕᵒᵖ) := isConnected_op
  isConnected_of_equivalent (ULiftHomULiftCategory.equiv ℕᵒᵖ)

end CategoryTheory.Pro

namespace AlgebraicGeometry

/-- `D^b_{Coh}(𝒪_X)` as a property of objects of `D(𝒪_X)`: cohomologically bounded, with
coherent cohomology sheaves. -/
public abbrev boundedCoherentDerived (X : Scheme.{u}) :=
  DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules => M.IsCoherent)

/-- The bounded derived category `D^b_{Coh}(𝒪_X)` of `𝒪_X`-modules with coherent cohomology. -/
public abbrev BoundedCoherentDerived (X : Scheme.{u}) :=
  (boundedCoherentDerived X).FullSubcategory

end AlgebraicGeometry
