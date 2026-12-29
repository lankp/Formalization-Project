/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ChernClassDerived/TwistByInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.SheavesOfModules.LocallyFree
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.SheavesOfModules.Blowup.TwistFlatness
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.FullSubcategory
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Triangulated
public import Preliminaries.SheavesOfModules.Perfect.ResolutionProperty
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeTFAE
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.CohomologyOfSheaves.ImmersionIndependence
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.LocalTorAmplitude
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatOpcycles
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Restriction
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.BoundedFlatRepresentative
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeColimit
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.LocallyFiniteCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.FreeTensorFree
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Enumerative.DyckWord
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
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Small.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleSecondFactor
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.CanonicalSheafCertificate
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Twisting an object of the derived category by an invertible module

Let `X` be a scheme and `ℒ` an invertible `𝒪_X`-module. For `E` in `D(𝒪_X)` the object
`E ⊗ ℒ` of chapter 42 of the Stacks Project is the derived tensor product `E ⊗^L_{𝒪_X} ℒ[0]`.
Since `ℒ` is flat, `ℒ[0]` is K-flat, so on a complex `P` it is computed by the termwise tensor
product `P^n ⊗_{𝒪_X} ℒ`; and it commutes with derived pullback, by Stacks 079U and because the
derived pullback of the K-flat complex `ℒ[0]` is the termwise pullback `(f^*ℒ)[0]`.

These facts together show that twisting by `ℒ` preserves the condition of Stacks 0F9E (1)
under which the Chern classes of `E` are defined: an envelope `f : Y ⟶ X` with `Lf^*E`
represented by a locally bounded complex `P` of finite locally free `𝒪_Y`-modules gives the
same envelope with `Lf^*(E ⊗ ℒ)` represented by `P ⊗ f^*ℒ`, which is again locally bounded and
finite locally free, of the same ranks. This is the reduction used in the proof of Stacks 0FAF.

## Main definitions

* `DCAG.Chow.derivedTwist` — the twist `E ⊗^L ℒ[0]` of an object `E` of `D(𝒪_X)`.
* `DCAG.Chow.twistComplex` — the termwise twist `P^n ⊗ ℒ` of a complex of `𝒪_X`-modules.

## Implementation notes

The derived tensor product is `DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor`,
the one Stacks 079U (`DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso`) is
stated for, and the termwise tensor product is its underlying
`DCAG.SheafOfModules.Tensor.sheafTensor`, so that the comparison of the derived tensor
product with a K-flat right factor applies without transport.

## References

* [Stacks Project, Tag 0FAF](https://stacks.math.columbia.edu/tag/0FAF)
* [Stacks Project, Tag 0F9E](https://stacks.math.columbia.edu/tag/0F9E)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 09J5](https://stacks.math.columbia.edu/tag/09J5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor canonicalDerivedTensorProduct)
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace DCAG.Chow

-- The standard model of the derived category is the one `DCAG.Chow.EnvelopePresentation` and
-- the derived pullback are stated at; the priority beats the locally small model, which is a
-- global instance.
attribute [local instance 10000] HasDerivedCategory.standard

attribute [local implicit_reducible] structureSheafRing DCAG.KFlat.modulePullback

/-! ### The twist of an object and of a complex -/

section Twist

variable {X : Scheme.{u}}

/-- The complex `ℒ[0]`: the `𝒪_X`-module `ℒ` placed in degree zero. -/
abbrev singleZero (L : X.Modules) : CochainComplex X.Modules ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj L

/-- **The twist of an object of `D(𝒪_X)` by an `𝒪_X`-module**: the derived tensor product
`E ⊗^L_{𝒪_X} ℒ[0]`. For an invertible `ℒ` this is the object `E ⊗ ℒ` of Stacks 0FAF. -/
def derivedTwist (E : DerivedCategory X.Modules) (L : X.Modules) : DerivedCategory X.Modules :=
  ((derivedTensorProductFunctor X.sheaf).obj E).obj (DerivedCategory.Q.obj (singleZero L))

/-- Tensoring on the right with a fixed `𝒪_X`-module, `M ↦ M ⊗_{𝒪_X} ℒ`. -/
def twistFunctor (L : X.Modules) : X.Modules ⥤ X.Modules :=
  (DCAG.SheafOfModules.Tensor.sheafTensor X.sheaf).flip.obj L

/-- Tensoring on the right with a fixed module is additive. -/
instance (L : X.Modules) : (twistFunctor L).Additive :=
  RingedSpace.sheafTensor_flip_additive X.toRingedSpace L

/-- **The termwise twist of a complex**: the complex `n ↦ P^n ⊗_{𝒪_X} ℒ`, with the
differentials `d ⊗ 1`. -/
def twistComplex (P : CochainComplex X.Modules ℤ) (L : X.Modules) : CochainComplex X.Modules ℤ :=
  ((twistFunctor L).mapHomologicalComplex (ComplexShape.up ℤ)).obj P

end Twist

/-! ### Invertible modules are flat and of rank one -/

section Invertible

variable {X : Scheme.{u}}

/-- **An invertible module on a scheme is flat**: its stalks are invertible modules over the
local rings, hence flat. -/
theorem isFlat_of_isInvertible (L : X.Modules)
    [h : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) L :=
  DCAG.SheafOfModules.isFlat_of_isInvertible (X := X.toRingedSpace) L
    (DCAG.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ h)

end Invertible

end DCAG.Chow

end
