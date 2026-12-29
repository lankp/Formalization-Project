/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedKernelIdealSquareMapAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.IdealSheafPowers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcompSlice
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSectionGenerators
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleNatIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraAmbient
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraFunctorial
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnitValue
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpUnit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.KernelIdealSheafIsoInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushSelfChart
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import SchemeTheory.Descent.AssociatedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentials
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTwoIsoAtlasReduction
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproducts
public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Preliminaries.SitesAndSheaves.SemiRepresentable.PushPullNaturality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RepresentedZariskiDefiningIdeal
public import Preliminaries.Categories.CommutingSquares
public import Mathlib.CategoryTheory.Equivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChangeComp

/-!
# The ideal-sheaf level of part (2) of Stacks 04G2, in the closed case

Let
```
R --j--> V
|        |
b        a
↓        ↓
R' -j'-> V'
```
be a commutative square of the big fppf category over a scheme `S` contained in a big fppf site
`B`, with the two underlying morphisms of schemes `j` and `j'` closed immersions.  Two maps of
sheaves of ideals are attached to it.

* The **spaces** one.  `AlgebraicGeometry.Space.kernelIdealSquareMap` in degree one is the map
  `g^*Ker((i')^♯) ⟶ Ker(i^♯)` of the represented square of algebraic spaces, which is the step
  `g^♯(𝓘') ⊆ 𝓘` of the proof of [Stacks Project, Tag 04CP].
* The **schemes** one.  `DCAG.ClosedImmersion.idealSheafMap` is the map `a^*ℐ_{j'} ⟶ ℐ_j` of
  Morphisms, Lemma [Stacks Project, Tag 01R4], induced by `a^♯`.

This file proves that they agree, across the identification of the two sheaves of ideals of
`MorphismsOfAlgebraicSpaces/Spaces/RepresentedZariskiDefiningIdeal.lean` and the transport of
the inverse image of
`PropertiesOfAlgebraicSpaces/Spaces/RepresentedModulePullbackBaseChange.lean`.  That is the
**ideal-sheaf level** of part (2) of [Stacks Project, Tag 04G2]: both canonical maps of conormal
modules factor as a square comparison followed by the inverse image along the upper morphism of
exactly these maps of ideal sheaves, and the two square comparisons are already compared at the
structure sheaf.

## Route

Both maps of ideal sheaves are determined by their composite with the inclusion of the target
sheaf of ideals into the structure sheaf, which is a monomorphism: schemes-side that composite is
`DCAG.ClosedImmersion.idealSheafMap_comp_ι`, spaces-side it is
`AlgebraicGeometry.Space.kernelIdealSquareMap_comp_ι`, and both say "the inverse image of the
inclusion followed by pullback of regular functions".  So the agreement follows from

* the compatibility of the ideal-sheaf identification with the two inclusions, which is
  `AlgebraicGeometry.Space.representedAssociatedModuleIdealSheafIso_hom_comp_ι_comp` of
  `StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAssociatedIdealSheafInclusion.lean`, carried
  across the equality of sheaves of ideals above;
* the **naturality in the module** of
  `AlgebraicGeometry.Space.representedAssociatedModulePullbackIso`, which moves the transport of
  the inverse image past the inclusion; and
* its **unit-module compatibility**
  `AlgebraicGeometry.Space.structureModulePullbackMap_representedAssociatedModulePullbackIso`,
  which says that the transport carries pullback of regular functions along the represented
  morphism to the associated module of pullback of regular functions along the morphism of
  schemes.

## Implementation notes

Three measurements decide the shape of this file; all three are instances of the same rule, that
at this scale the cost is dominated by whether the elaborator is handed a term or has to find it.

**The generic lemma takes every morphism as an implicit argument determined by one of its six
hypotheses.**  With the two transposes passed explicitly instead — that is, with the right-hand
side of a hypothesis restated at the geometric instance — the cognate step of
`StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAssociatedIdealSheafInclusion.lean` is an
`isDefEq` timeout; here the same change is a `whnf` timeout.

**Four objects must nevertheless be pinned at the instantiation**: the two structure sheaves of
the representing schemes, in the `AlgebraicGeometry.Scheme.ringCatSheaf` spelling, and the two
structure sheaves of their small étale sites.  Left to unification the elaborator meets
`F.obj ?O =?= CategoryTheory.SheafOfModules.unit (AlgebraicGeometry.Space.structureRingSheaf …)`
with `?O` a metavariable under a functor's `obj`, which is not a pattern, and weak-head
normalising the transport of the inverse image to decide it exhausts the budget.  With the four
objects given, the file checks in about twelve seconds.  The same applies to
`DCAG.ClosedImmersion.idealSheafMap`, whose four implicit morphisms are written out: left to
unification against the expected type the statement alone is a `whnf` timeout, and with them
written out it is free.

**The monomorphism is an explicit argument.**  `Mono` of the inclusion of the degree-one piece of
the kernel ideal sheaf is an instance, but instance search for it inside the application of the
generic lemma fails; supplied as a term through an explicit argument it is immediate.  This is the
same shape as the invertibility hypotheses of a transport lemma having to be explicit.

**Not** needed here, contrary to the practice of the neighbouring files:
`attribute [local irreducible] modulePullback modulePullbackCompIso`.  With the four objects
pinned nothing asks for the inverse image to be unfolded, and the attribute changes neither the
outcome nor the time.

No declaration here carries a `stacks` tag.  What is proved is the ideal-sheaf level of part (2)
of Stacks 04G2 and not part (2) itself: the passage from the ideal sheaves to the conormal modules
is the inverse image along the upper morphism of the square together with the comparison of the
two square comparisons, and that is not asserted here.

## References

* [Stacks Project, Tag 04G2](https://stacks.math.columbia.edu/tag/04G2), part (2).
* [Stacks Project, Tag 04CP](https://stacks.math.columbia.edu/tag/04CP), the spaces-side
  canonical map whose ideal-sheaf factor this is.
* [Stacks Project, Tag 01R4](https://stacks.math.columbia.edu/tag/01R4), the schemes-side one.
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB), the defining ideal sheaf
  of a closed subspace.
* [Stacks Project, Tag 03LC](https://stacks.math.columbia.edu/tag/03LC), part (1), the base change
  of the associated module which the transport is built from.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The two squares a commutative square of the site induces -/

/-- **Passing to represented algebraic spaces carries the identity to the identity.**  It is
`CategoryTheory.Functor.map_id` for `yoneda`, read in the full subcategory of algebraic spaces.
Unlike `AlgebraicGeometry.Space.representedSpaceMap_comp` this is *not* `rfl`: the Yoneda image of
an identity is the natural transformation `g ↦ g ≫ 𝟙`, which is the identity only after the unit
law of the site. -/
theorem representedSpaceMap_id (T : BigFppfOver B S hS) :
    representedSpaceMap B S hS (𝟙 T) =
      𝟙 (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) :=
  ObjectProperty.hom_ext _ (yoneda.map_id T)

end AlgebraicGeometry.Space

end
