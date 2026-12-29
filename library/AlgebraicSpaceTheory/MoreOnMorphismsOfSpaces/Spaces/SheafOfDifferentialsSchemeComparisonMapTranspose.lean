/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SheafOfDifferentialsSchemeComparisonMapTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InternalHomMapLeftConjugate
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentials
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.Canonical
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleInverseImageStructureSheaf
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Localization.InverseImageComparison
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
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
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Over
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentialsRepresented

/-!
# The naturality square of Stacks 04CS, transposed

`AlgebraicGeometry.Space.SchemeDifferentialsComparisonMapNaturality`
(`StacksFrontier/AlgebraicGeometry/Spaces/SheafOfDifferentialsSchemeComparisonMap.lean`) is the
square which says that the identification of Stacks 04CS between the small Zariski and the small
étale relative differentials of a morphism of schemes of the site is compatible with the
comparison maps of a composable pair.  Both of its sides are morphisms out of an inverse image
of modules, and nothing computes an inverse image on sections.  This file moves the square
across the adjunctions, where both sides become computable, and records the two
determinacy statements that make that move legitimate.

## The two transposes

For `ψ : U ⟶ V` and `χ : V ⟶ W` of the big fppf category over `S`, the square compares two
morphisms `ψ̃^*Ω_{χ̃} ⟶ (Ω_{U/W})^a`.  There are two useful ways to transpose it.

* Across the inverse image of Stacks 03LU alone: by
  `AlgebraicGeometry.Space.eq_of_homEquiv_universalDerivation` the square follows from the
  agreement of the two transposes on the universal differentials `d_{χ̃}(t)` of local sections
  of `𝒪` on the small étale site of the represented algebraic space of `V`.
* Across the whole composite from Zariski modules on the scheme underlying `V`: both sides of
  the square, read with the identification of Stacks 04CS cancelled, are morphisms out of
  `(ψ^*Ω_{V/W})^a`, and by
  `AlgebraicGeometry.Space.eq_of_postcomp_universalRelativeDerivation` the square follows from
  the agreement of the composite transposes on the *Zariski* universal derivation `d_{V/W}`.
  This is the useful one: it lands on sections over the opens of a scheme, which is where the
  pinning of Stacks 03LC (1) is available.

## Main definitions

* `AlgebraicGeometry.Space.representedAssociatedModuleAdjunction`: the transported
  associated-module functor of a represented algebraic space is a left adjoint.

## References

* [Stacks Project, Tag 04CS](https://stacks.math.columbia.edu/tag/04CS)
* [Stacks Project, Tag 04CX](https://stacks.math.columbia.edu/tag/04CX)
* [Stacks Project, Tag 01UV](https://stacks.math.columbia.edu/tag/01UV)
* [Stacks Project, Tag 03LC](https://stacks.math.columbia.edu/tag/03LC)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section AssociatedAdjunction

/-- **The transported associated-module functor of a represented algebraic space is a left
adjoint**: it is the associated-module functor of the small étale site of the scheme, which is
one by Stacks 03DU (4), followed by the equivalence of module categories of Stacks 03DX (2). -/
def representedAssociatedModuleAdjunction (U : BigFppfOver B S hS) :
    representedAssociatedModule B S hS U (schemeSpace U).property ⊣
      (representedModuleSiteEquivalence B S hS U).inverse ⋙
        _root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property :=
  (_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).comp
    (representedModuleSiteEquivalence B S hS U).toAdjunction

end AssociatedAdjunction

end AlgebraicGeometry.Space

end
