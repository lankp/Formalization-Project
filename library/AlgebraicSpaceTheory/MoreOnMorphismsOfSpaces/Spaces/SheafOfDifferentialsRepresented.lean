/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SheafOfDifferentialsRepresented.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.LocallyRingedSites.IsLocallyRingedCriterion
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedToposHom
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOfModules.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAssociatedSections
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedObjectRestriction
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.ModulesOnSites.Sheaf.DifferentialsPresheafFunctorial
public import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.RingHom.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Preliminaries.CommutativeAlgebra.Kaehler.JacobiZariski
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import SchemeTheory.MorphismsOfSchemes.Differentials.FormallyUnramified
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.Away.Basic
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
public import Mathlib.AlgebraicGeometry.Gluing
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import Preliminaries.CommutativeAlgebra.CechAcyclicity
public import SchemeTheory.TopologiesOnSchemes.ZariskiQuasicoherentSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import SchemeTheory.MorphismsOfSchemes.Unramified.Differentials
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAffineImageCover
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Divisors.Immersion
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import Preliminaries.ModulesOnSites.Differentials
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
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleComparison
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentials
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentialsSchemeComparison

/-!
# The sheaf of differentials of a morphism of represented algebraic spaces

Let `α : U ⟶ V` be a morphism of the big fppf site over a scheme `S`, and let
`ψ = schemeSpaceMap α : yoneda.obj U ⟶ yoneda.obj V` be the morphism of algebraic spaces it
represents.  This module compares the spaces-level sheaf of differentials `Ω_{ψ}` of Stacks 04CT
with the small-étale module `(Ω_{U/V})^a` associated to the Zariski sheaf of relative
differentials of the morphism of schemes underlying `α`.

Both objects corepresent a class of derivations of the structure sheaf of the small étale site:
`Ω_{ψ}` the `ψ♯`-derivations (`AlgebraicGeometry.Space.universalDerivation_isUniversal`), and
`(Ω_{U/V})^a` the derivations annihilating the functions pulled back from an open of `V`
(Stacks 04CS, `AlgebraicGeometry.SmallEtale.existsUnique_postcomp_associatedDerivation`).  The
comparison
is therefore a matter of matching the two classes, and the matching is the content of this file:
a derivation of `𝒪` on the small étale site of a represented algebraic space annihilates the
image of `ψ♯` exactly when it annihilates every *chartwise pullback of a regular function* from
the target.

## Main definitions

* `AlgebraicGeometry.Space.representedModuleSiteEquivalence` is the equivalence of the module
  categories of the two small étale sites, and
  `AlgebraicGeometry.Space.representedChartBase` is the structure morphism of an étale chart of
  a represented algebraic space, read as a morphism of the big fppf site over `S`.
* `AlgebraicGeometry.Space.representedOpenChart` reads an open of the scheme underlying `U` as
  an étale chart of `yoneda.obj U`, and
  `AlgebraicGeometry.Space.representedOpenChartDiagram` is the diagram of charts an open of the
  target and its preimage make up.
* `AlgebraicGeometry.Space.representedUniversalDerivation` is the canonical derivation `d^a` of
  Stacks 04CS read on the small étale site of the represented algebraic space, as a
  `ψ`-derivation, and `AlgebraicGeometry.Space.representedDifferentialsComparison` is the
  comparison map `(Ω_{U/V})^a ⟶ Ω_{ψ}` it produces.

## Main results

* `AlgebraicGeometry.Space.isZero_representedAssociatedModule_iff`: the comparison functor
  detects the zero object at a quasi-coherent module.

## Implementation notes

**Why `representedModuleSiteEquivalence` is built here rather than reused.**
`AlgebraicGeometry.Space.representedModuleEquivalence`
(`PropertiesOfAlgebraicSpaces/Spaces/AffineChartSchemeModuleComparison.lean:189`) is the same
construction, universe-polymorphic in the module universe, and reusing it would be the right
thing.  It cannot be imported here: `AffineChartSchemeModuleComparison` drags
`ChartSpaceGlobalPresentation` into this file's import closure, and that makes
`StacksFrontier/AlgebraicGeometry/Spaces/UniversalThickeningFormallyEtale.lean:283` fail with
`stuck at solving universe constraint u + 1 =?= max (u + 1) ?u` while unifying
`Abelian (Modules …)` with `Abelian.{max (u + 1) ?u, …} (SheafOfModules.{max (u + 1) u ?u, …} …)`.
So the two constructions are deliberately kept apart until that constraint is fixed at its
source; neither is to be deleted in favour of the other meanwhile.

The sections of an inverse image `f^{-1}𝒪_Y` are not described by a formula anywhere in this
development, so the vanishing of a derivation on them is never checked sectionwise.  It is
checked in the direct-image form of the structure map, where
`AlgebraicGeometry.Space.moduleChartProjection_ext` presents the sections over an étale chart
`V` of `Y` as a limit over the étale charts of `X` above `X ×_Y V`, and
`AlgebraicGeometry.Space.moduleChartProjection_app_structureSharp` computes the chart projection
of `f♯` as `AlgebraicGeometry.Space.chartPullback`; the two forms of the structure map are
matched by `AlgebraicGeometry.Space.structureSharpInverseImage_of_structureSharpSetComp` and
`AlgebraicGeometry.Space.structureSharpSetComp_of_structureSharpInverseImage`.

This pin elaborates with strict transparency, and the terms of the small étale ringed site are
large.  Two consequences shape the statements below.  First, the naturality of a chart
projection is quoted through `DCAG.Sites.natTrans_app_apply`, an abstract restatement of
`CategoryTheory.NatTrans.naturality_apply`: applying the Mathlib lemma directly at the small
étale site is a deterministic `whnf` timeout, while applying the abstract one is immediate.
Second, `AlgebraicGeometry.Space.representedChartBase` exists so that the structure morphism of
a chart carries the type `AlgebraicGeometry.Space.chartBaseChangeMap` composes with; the Yoneda
element `yonedaEquiv V.1.hom` has a definitionally equal but syntactically different type, which
`rw` rejects.

## References

* [Stacks Project, Tag 04CS](https://stacks.math.columbia.edu/tag/04CS)
* [Stacks Project, Tag 04CT](https://stacks.math.columbia.edu/tag/04CT)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8), the structure map of a
  morphism of algebraic spaces in its two forms.
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU), the chartwise
  description of the direct image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite

universe u v₁ v₂ u₁ u₂

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The equivalence of module categories of a represented algebraic space -/

/-- The first coherence identity of the two structure-sheaf comparisons of the equivalence of
small étale sites: both comparisons are identities and the counit of the equivalence does not
move the underlying scheme of an object. -/
theorem representedStructureMap_counit_coherence (C : BigFppfOver B S hS) :
    Functor.whiskerRight (NatTrans.op (representedSmallEtaleEquivalence B S hS C).counit)
        (AlgebraicGeometry.SmallEtale.structureSheaf (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj C) C.left.property).obj =
      (representedStructureMapInverse B S hS C).hom ≫
        (representedSmallEtaleEquivalence B S hS C).inverse.op.whiskerLeft
          (representedStructureMap B S hS C).hom := by
  ext : 2
  exact rfl

/-- The second coherence identity of the two structure-sheaf comparisons of the equivalence of
small étale sites. -/
theorem representedStructureMap_unit_coherence (C : BigFppfOver B S hS) :
    (representedStructureMap B S hS C).hom ≫
        (representedSmallEtaleEquivalence B S hS C).functor.op.whiskerLeft
          (representedStructureMapInverse B S hS C).hom ≫
        Functor.whiskerRight (NatTrans.op (representedSmallEtaleEquivalence B S hS C).unit)
          (ringStructureSheaf B S hS (yoneda.obj C)).obj =
      𝟙 (ringStructureSheaf B S hS (yoneda.obj C)).obj := by
  ext : 2
  exact rfl

/-- **The modules on the small étale site of a represented algebraic space are the modules on
the small étale site of the representing scheme.**  The equivalence of sites matches the two
structure sheaves on the nose, so the two transports of modules along it,
`AlgebraicGeometry.Space.representedModulePushforward` and
`AlgebraicGeometry.Space.representedModuleRestriction`, are mutually inverse. -/
noncomputable def representedModuleSiteEquivalence (C : BigFppfOver B S hS) :
    SheafOfModules.{u} (AlgebraicGeometry.SmallEtale.structureSheaf
        (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj C) C.left.property) ≌
      SheafOfModules.{u} (ringStructureSheaf B S hS (yoneda.obj C)) :=
  SheafOfModules.pushforwardPushforwardEquivalence
    (representedSmallEtaleEquivalence B S hS C)
    (representedStructureMap B S hS C) (representedStructureMapInverse B S hS C)
    (representedStructureMap_counit_coherence B S hS C)
    (representedStructureMap_unit_coherence B S hS C)

variable {X Y : AlgebraicSpaces B S hS}

/-! ### Charts of a represented algebraic space -/

variable {U' V' : BigFppfOver B S hS} (α : U' ⟶ V')

/-! ### The Zariski restriction of the universal `ψ`-derivation -/

variable {U'' V'' : BigFppfOver B S hS} (β : U'' ⟶ V'')

/-! ### The comparison map is an isomorphism -/

/-- Transport of modules along the equivalence of small étale sites is full. -/
instance full_representedModulePushforward (C : BigFppfOver B S hS) :
    (representedModulePushforward B S hS C).Full :=
  inferInstanceAs ((representedModuleSiteEquivalence B S hS C).functor).Full

/-! ### Zero objects and the comparison functor -/

/-- **The comparison functor to the small étale site of a represented algebraic space detects
the zero object** at a quasi-coherent module.  It preserves the zero object because it is
additive, and it reflects it because the associated-module functor of the small étale site of a
scheme does at a quasi-coherent module (Stacks 08H8) and because transport along the
equivalence of sites is an equivalence of module categories. -/
theorem isZero_representedAssociatedModule_iff (C : BigFppfOver B S hS)
    (N : ((BigFppfOver.toScheme B S hS).obj C).Modules) [N.IsQuasicoherent] :
    CategoryTheory.Limits.IsZero
        ((representedAssociatedModule B S hS C (schemeSpace C).property).obj N) ↔
      CategoryTheory.Limits.IsZero N := by
  have := additive_representedAssociatedModule B S hS C (schemeSpace C).property
  refine ⟨fun h ↦ ?_, fun h ↦ Functor.map_isZero _ h⟩
  refine AlgebraicGeometry.SmallEtale.isZero_of_isZero_associatedModule
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj C) C.left.property N ?_
  exact CategoryTheory.Limits.IsZero.of_iso
    (Functor.map_isZero (representedModuleRestriction B S hS C) h)
    ((representedModuleSiteEquivalence B S hS C).unitIso.app _)

end AlgebraicGeometry.Space

end
