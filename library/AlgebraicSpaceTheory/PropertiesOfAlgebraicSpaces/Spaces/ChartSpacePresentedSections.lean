/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSpacePresentedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.PointSetCoverLocallySurjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEtaleDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import Preliminaries.CohomologyOnSites.Localization.RestrictionPreservesInjectivesEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianChartDiagramsOfQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpaceGlobalPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal

/-!
# Presentations of a quasi-coherent module on an affine étale chart

Let $M$ be a quasi-coherent $𝒪_X$-module and $W$ an affine étale chart of $X$. The restriction of
$M$ to $W$ has a presentation, and $M(W)$ is the cokernel of the map that it gives on sections over
$W$.

## Main definitions

* `AlgebraicGeometry.Space.isTerminalIdEtaleChart`: the identity is a terminal object of the small
  étale site of a representable algebraic space.
* `AlgebraicGeometry.Space.presentationModulePullback`: the pullback of a presentation of a module
  along a morphism of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.nonempty_presentation_etaleModulePullback_chartToSpace_of_isAffine`: the
  presentation of the restriction of $M$.
* `AlgebraicGeometry.Space.exists_presentation_rightExact_app_idEtaleChart`: exactness on sections
  over $W$.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The identity chart is terminal -/

/-- The identity is a terminal object of the small étale site of the algebraic space represented by
an object of the big fppf site over $S$. -/
noncomputable def isTerminalIdEtaleChart (U : BigFppfOver B S hS) :
    IsTerminal (idEtaleChart B S hS U) :=
  IsTerminal.ofUniqueHom
    (fun A ↦ ObjectProperty.homMk
      ((CostructuredArrow.mkIdTerminal (S := yoneda) (Y := U)).from A.obj))
    (fun _ m ↦ ObjectProperty.hom_ext _
      ((CostructuredArrow.mkIdTerminal (S := yoneda) (Y := U)).hom_ext m.hom
        ((CostructuredArrow.mkIdTerminal (S := yoneda) (Y := U)).from _)))

/-! ### A presentation of the restriction -/

/-- The restriction of a quasi-coherent $𝒪_X$-module to an affine étale chart has a presentation. -/
theorem nonempty_presentation_etaleModulePullback_chartToSpace_of_isAffine
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (W : SmallEtale B S hS X.1)
    (hW : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Nonempty ((etaleModulePullback B S hS (chartToSpace B S hS X W)
      (isEtale_chartToSpace B S hS X W)).obj M).Presentation :=
  (nonempty_presentation_modulePullback_chartToSpace_of_isAffine B S hS X M hM W hW).elim
    (fun P ↦ ⟨SheafOfModules.Presentation.ofIsIso
      ((modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X W)
        (isEtale_chartToSpace B S hS X W)).app M).hom P⟩)

/-! ### The sections over an affine chart -/

/-- The restriction of a quasi-coherent $𝒪_X$-module $M$ to an affine étale chart $W$ has a
presentation whose sections over $W$ form an exact sequence of the relations, the generators and
$M(W)$, with surjective maps onto the kernel and onto $M(W)$. -/
theorem exists_presentation_rightExact_app_idEtaleChart
    (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite)
    (W : SmallEtale B S hS X.1)
    (hW : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    ∃ P : ((etaleModulePullback B S hS (chartToSpace B S hS X W)
            (isEtale_chartToSpace B S hS X W)).obj M).Presentation,
      Function.Surjective (P.generators.π.val.app
          (op (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj W)))) ∧
      Function.Surjective (P.relations.π.val.app
          (op (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj W)))) ∧
      Function.Exact ((P.relations.π ≫ kernel.ι P.generators.π).val.app
          (op (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj W))))
        (P.generators.π.val.app
          (op (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj W)))) := by
  have hq : ((etaleModulePullback B S hS (chartToSpace B S hS X W)
      (isEtale_chartToSpace B S hS X W)).obj M).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_etaleModulePullback B S hS (chartToSpace B S hS X W)
      (isEtale_chartToSpace B S hS X W) M hM
  refine (nonempty_presentation_etaleModulePullback_chartToSpace_of_isAffine
    B S hS X M hM W hW).elim (fun P ↦ ⟨P, ?_, ?_, ?_⟩)
  · exact surjective_generators_app_of_isAffine B S hS (chartSpace B S hS X W).1
      (chartSpace B S hS X W).2 hq P _ hW
  · exact surjective_relations_app_of_isAffine B S hS (chartSpace B S hS X W).1
      (chartSpace B S hS X W).2 hq P _ hW
  · exact exact_app_of_presentation B S hS (chartSpace B S hS X W).1
      (chartSpace B S hS X W).2 hq P _ hW

/-! ### Pullback of a presentation -/

variable {X}

/-- The pullback of modules along a morphism of algebraic spaces preserves the colimits indexed by
categories in `Type u`. -/
theorem preservesColimitsOfSize_modulePullback {Z : AlgebraicSpaces B S hS} (a : X ⟶ Z) :
    PreservesColimitsOfSize.{u, u} (modulePullback B S hS a) :=
  have : (modulePullback B S hS a).IsLeftAdjoint :=
    ⟨_, ⟨modulePullbackAdjunction B S hS a⟩⟩
  preservesColimitsOfSize_shrink.{u, u + 1, u, u + 1} _

/-- The pullback of a presentation of a module along a morphism of algebraic spaces, with the same
generators and relations. -/
noncomputable def presentationModulePullback {Z : AlgebraicSpaces B S hS} (a : X ⟶ Z)
    {M : Modules.{u, u} B S hS Z.1 Z.2} (P : M.Presentation) :
    ((modulePullback B S hS a).obj M).Presentation :=
  have := preservesColimitsOfSize_modulePullback B S hS a
  P.map (modulePullback B S hS a) (modulePullbackUnitIso B S hS a).symm

end AlgebraicGeometry.Space

end
