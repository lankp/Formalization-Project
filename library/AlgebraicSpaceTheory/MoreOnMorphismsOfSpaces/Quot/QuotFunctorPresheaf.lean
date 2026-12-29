/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/QuotFunctorPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.RelativeHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ModuleSupportProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStackPullbackStability
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact
public import Preliminaries.HomologicalAlgebra.Filtration.GradedPieces
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Preliminaries.HomologicalAlgebra.Subobject.Limits
public import Preliminaries.HomologicalAlgebra.Abelian.Subobject
public import Preliminaries.HomologicalAlgebra.Filtration.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Pullbacks
public import Preliminaries.HomologicalAlgebra.Filtration.Preadditive
public import Preliminaries.HomologicalAlgebra.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Preliminaries.HomologicalAlgebra.Subobject.Lattice
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.GradedObject
public import Preliminaries.DerivedCategories.DerivedCategory.Filtered.Defs

/-!
# The Quot functor as a functor and as a presheaf on the site

Let `f : X ⟶ B` be a morphism of algebraic spaces over a scheme `S` of a big fppf site which is
of finite presentation and let `F` be a quasi-coherent `𝒪_X`-module. To a scheme `T` over `B` is
attached the set `Quot_{F/X/B}(T)` of quotients of `F_T` which are quasi-coherent, of finite
presentation, flat over `T` and with support proper over `T`; that set is
`AlgebraicGeometry.Space.QuotSituation.properlySupportedQuotients`. This file assembles those sets
into a functor on the test schemes over `B`, and reads that functor as a presheaf on the schemes
of the site together with a canonical morphism to `B`.

## Main results

* `AlgebraicGeometry.Space.hasProperSupport_of_iso`: having support proper over the base is an
  invariant of the isomorphism class of a module.

## Implementation notes

Quotients are recorded by their kernels, so a section of the functor over `T` is a subobject of
`F_T` and lives one universe up: the Quot functor takes values in `Type (u + 1)` while an
algebraic space takes values in `Type u`. A model in `Type u` is recorded by the structure
`AlgebraicGeometry.Space.QuotSitePresheafModel`.

## References

* [Stacks Project, Tag 09TR](https://stacks.math.columbia.edu/tag/09TR)
* [Stacks Project, Tag 082M](https://stacks.math.columbia.edu/tag/082M)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 0CZJ](https://stacks.math.columbia.edu/tag/0CZJ)
* [Stacks Project, Tag 0CZY](https://stacks.math.columbia.edu/tag/0CZY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Proper support is an invariant of the isomorphism class -/

/-- Having support proper over the base depends on the support only, so it transports along an
equality of supports. -/
theorem hasProperSupport_congr_support {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (g : X ⟶ Y)
    (hg : IsLocallyOfFiniteType B S hS g) {s t : Set (points B S hS X)} (hst : s = t)
    (h : ∃ hcl : IsClosed s, IsProperOver B S hS hX hY g hg s hcl) :
    ∃ hcl : IsClosed t, IsProperOver B S hS hX hY g hg t hcl :=
  hst ▸ h

/-- Having support proper over the base is an invariant of the isomorphism class of a
module. -/
theorem hasProperSupport_of_iso {X : AlgebraicSpaces B S hS}
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y) (g : X.1 ⟶ Y)
    (hg : IsLocallyOfFiniteType B S hS g) {M N : Modules.{u, u} B S hS X.1 X.2} (e : M ≅ N)
    (h : HasProperSupport B S hS X.property hY g hg ((SheafOfModules.toSheaf _).obj M)) :
    HasProperSupport B S hS X.property hY g hg ((SheafOfModules.toSheaf _).obj N) :=
  hasProperSupport_congr_support X.property hY g hg (supportOfSheaf_eq_of_iso B S hS X e) h

end AlgebraicGeometry.Space

end
