/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineSpaceModuleCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleChartModuleCohomologyVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpacePresentedSections
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleImageSections
public import SchemeTheory.EtaleCohomology.FppfEtaleComparison.ModuleHigherVanishing
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicAnySite
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Preliminaries.SitesAndSheaves.Density
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicDirectImage
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.Locality

/-!
# Cohomology of a scheme read as an algebraic space

Let `U` be an object of the big fppf site over a scheme `S`, with underlying scheme `T`, and let
`h_U = yoneda.obj U` be the algebraic space it represents.  A quasi-coherent `𝒪_{h_U}`-module `M`
lives on the small étale site of `h_U`; its restriction `ε_* M` to the Zariski opens of `T` is a
quasi-coherent `𝒪_T`-module.  This file proves that the cohomology of `M` on the small étale site
is the Zariski cohomology of `ε_* M`, in every degree, as modules over `Γ(T, 𝒪_T)`.

The comparison is the Leray collapse for the morphism of ringed sites
`ε : (h_U)_étale ⟶ T_Zar` given by the inclusion of the Zariski opens of `T` among the étale
charts of `h_U`, as in [Stacks, Tag 03DW] and [Stacks, Tag 03P2].  Its two inputs are:

* the higher direct images `R^q ε_* M` vanish for `q > 0`: by [Stacks, Tag 072W] in the form
  `DCAG.Cohomology.ModuleDirectImageOnACover.isZero_rightDerived_pushforward_of_presieve`, it
  suffices that the higher cohomology of `M` vanish over the affine opens of `T`, read as affine
  étale charts of `h_U`, which is the étale Serre vanishing
  `AlgebraicGeometry.Space.isZero_rightDerived_evaluation_of_isQuasicoherentOnSite`;
* the direct image along `ε` of an injective module is acyclic for the global sections over `T`:
  its underlying abelian sheaf is totally acyclic by
  `DCAG.Cohomology.AdjointPushforward.isTotallyAcyclic_of_injective`, the direct image of
  abelian sheaves having an exact left adjoint by [Stacks, Tag 08NH] because the inclusion of
  the Zariski opens has the image-open functor as a left adjoint (openness of étale morphisms,
  [Stacks, Tag 03WT]); and a totally acyclic module is acyclic for sections over an object
  ([Stacks, Tag 0731], part (1)).

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03P2](https://stacks.math.columbia.edu/tag/03P2)
* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
* [Stacks Project, Tag 072Z](https://stacks.math.columbia.edu/tag/072Z)
* [Stacks Project, Tag 0731](https://stacks.math.columbia.edu/tag/0731)
* [Stacks Project, Tag 08NH](https://stacks.math.columbia.edu/tag/08NH)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance 5000] SheafOfModules.instAbelian

-- As in `StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicSections.lean`:
-- stating `Functor.rightAcyclic` needs a `HasRightDerivedFunctor` instance, and the cheap one
-- coming from `EnoughInjectives` is given precedence over the default route.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- `ε_*` is additive: on underlying presheaves it is restriction along the inclusion of the
Zariski opens. -/
instance additive_representedZariskiDirectImage :
    (SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS U)).Additive where
  map_add := rfl

/-- `ε_*` is left exact: limits of sheaves of modules are computed on underlying presheaves,
where `ε_*` is restriction along the inclusion of the Zariski opens. -/
instance preservesFiniteLimits_representedZariskiDirectImage :
    PreservesFiniteLimits (SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS U)) :=
  DCAG.SheafOfModules.preservesFiniteLimits_pushforward _

/-- The `𝒪_{h_U}`-modules have enough injectives, at the spelling
`SheafOfModules (representedStructureRingSheaf B S hS U)` of
`AlgebraicGeometry.Space.modules_eq_sheafOfModules_representedStructureRingSheaf`. -/
theorem enoughInjectives_representedModules :
    EnoughInjectives (SheafOfModules.{u} (representedStructureRingSheaf B S hS U)) :=
  enoughInjectives_modules B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U)

end AlgebraicGeometry.Space

end
