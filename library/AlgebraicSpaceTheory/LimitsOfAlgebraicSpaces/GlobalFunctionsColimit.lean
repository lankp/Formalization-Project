/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/GlobalFunctionsColimit.lean and
StacksFrontier/AlgebraicGeometry/Spaces/Limits/StructureSectionsColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files joined and revised;
reduced to the declarations that this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.CandidateEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.AbsolutelyQuasiSeparatedAffine
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcMorphismDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescentToLimitSituation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GlobalFunctionsMap
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.LimitPreservingOfFinitePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.InverseSystemSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringComposition
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAffineLine
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
public import Preliminaries.Topology.Noetherian.Defs
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation

/-!
# Global functions on a limit of algebraic spaces

Let `X = lim X_i` be a directed limit of quasi-compact and quasi-separated algebraic spaces with
affine transition morphisms.  Then `Γ(X, 𝒪_X) = colim Γ(X_i, 𝒪_{X_i})`: global functions are the
morphisms to the affine line, which is of finite presentation over `S`.

## Main definitions

* `AlgebraicGeometry.Space.affineLineToBase`: the morphism `𝔸¹_S ⟶ S`.
* `AlgebraicGeometry.Space.DescentSituation.IsGlobalFunctionsColimit`: the rings `Γ(X_i, 𝒪_{X_i})`
  have the colimit `Γ(X, 𝒪_X)`.

## Main results

* `isGlobalFunctionsColimit_of_siteContainsBaseChangeLimits`, in the namespace
  `AlgebraicGeometry.Space.DescentSituation`
* `AlgebraicGeometry.Space.DescentSituation.isGlobalFunctionsColimit`: the same for an index set
  that is small for the site.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI): for every quasi-coherent
  module; here the module is `𝒪`.
* [Stacks Project, Tag 0CP4](https://stacks.math.columbia.edu/tag/0CP4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe v u

namespace AlgebraicGeometry.Space

/-! ### The affine line -/

section AffineLine

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphism `𝔸¹_S ⟶ S` in the big fppf site over `S`. -/
noncomputable def affineLineToBase :
    affineLineBigFppfOver B S hS ⟶ baseTerminal B S hS :=
  Over.homMk (affineLineBigFppfOver B S hS).hom (Category.comp_id _)

/-- The affine line over `S` is locally of finite presentation over `S`. -/
theorem isLocallyOfFinitePresentation_affineLineToBase :
    IsLocallyOfFinitePresentation B S hS (yoneda.map (affineLineToBase B S hS)) :=
  holdsOnEveryEtaleChart_yoneda_map B S hS
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget _
    (inferInstanceAs (LocallyOfFinitePresentation (AffineSpace PUnit.{u + 1} S ↘ S)))

end AffineLine

namespace DescentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Definition

variable {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (D : DescentSituation B S hS I)

/-- The ring `Γ(X, 𝒪_X)` of the limit is the filtered colimit of the rings `Γ(X_i, 𝒪_{X_i})`. -/
def IsGlobalFunctionsColimit : Prop :=
  DCAG.IsStagesColimit
    (G := fun i : I => globalFunctions' B S hS (D.stage i).obj)
    (T := globalFunctions' B S hS D.limitSpace.obj)
    (fun _ _ h s => globalFunctionsMap B S hS (D.transition h) s)
    (fun i s => globalFunctionsMap B S hS (D.projection i) s)

/-- If `Γ(X, 𝒪_X) = colim Γ(X_i, 𝒪_{X_i})`, the restrictions are compatible, every function on `X`
comes from some `X_i`, and a function on `X_i` that vanishes on `X` vanishes on some `X_j`. -/
theorem ringPackage_of_isGlobalFunctionsColimit (h : D.IsGlobalFunctionsColimit) :
    (∀ (i j : I) (hij : i ≤ j) (s : globalFunctions' B S hS (D.stage i).obj),
        globalFunctionsMap B S hS (D.projection j)
          (globalFunctionsMap B S hS (D.transition hij) s)
          = globalFunctionsMap B S hS (D.projection i) s) ∧
      (∀ t : globalFunctions' B S hS D.limitSpace.obj,
        ∃ (i : I) (s : globalFunctions' B S hS (D.stage i).obj),
          globalFunctionsMap B S hS (D.projection i) s = t) ∧
      ∀ (i : I) (s : globalFunctions' B S hS (D.stage i).obj),
        globalFunctionsMap B S hS (D.projection i) s = 0 →
          ∃ (j : I) (hij : i ≤ j), globalFunctionsMap B S hS (D.transition hij) s = 0 :=
  ⟨h.ι_trans, h.exists_stage, DCAG.IsStagesColimit.exists_map_eq_zero h⟩

end Definition

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : DescentSituation B S hS I)

/-- Let `X = lim X_i` be a directed limit of quasi-compact and quasi-separated algebraic spaces with
affine transition morphisms, such that the limits of the affine charts lie in the site.  Then
`Γ(X, 𝒪_X) = colim Γ(X_i, 𝒪_{X_i})`. -/
theorem isGlobalFunctionsColimit_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.system) : D.IsGlobalFunctionsColimit := by
  have : Nonempty I := ⟨D.base⟩
  have hT := isTerminalYonedaTerminalObj B S hS
  have hφ := isLocallyOfFinitePresentation_affineLineToBase B S hS
  refine ⟨fun i j h s ↦ ?_, fun t ↦ ?_, fun i s s' h ↦ ?_⟩
  · rw [← RingHom.comp_apply, ← globalFunctionsMap_comp, D.projection_comp_transition h]
  · obtain ⟨j, -, g, hg, -⟩ := exists_stage_map_of_siteContainsBaseChangeLimits D.isLimit hconv
      (fun i ↦ D.algebraicSpace i.unop) (fun i ↦ D.quasiCompact i.unop) D.transition_affine
      (affineLineSpace B S hS).property (terminalSpace B S hS).property _ hφ
      (fun i ↦ D.quasiSeparated i.unop) (globalFunctionsHomEquiv B S hS D.limitSpace t).hom
      (hT.from (D.system.obj (op D.base))) (hT.hom_ext _ _)
    refine ⟨j.unop, (globalFunctionsHomEquiv B S hS (D.stage j.unop)).symm
      (ObjectProperty.homMk g), (globalFunctionsHomEquiv B S hS D.limitSpace).injective ?_⟩
    rw [globalFunctionsHomEquiv_natural, Equiv.apply_symm_apply]
    exact ObjectProperty.hom_ext _ hg
  · have hlim : D.projection i ≫ globalFunctionsHomEquiv B S hS (D.stage i) s =
        D.projection i ≫ globalFunctionsHomEquiv B S hS (D.stage i) s' := by
      rw [← globalFunctionsHomEquiv_natural, ← globalFunctionsHomEquiv_natural, h]
    obtain ⟨j, m, hm⟩ := exists_stage_eq_of_siteContainsBaseChangeLimits D.isLimit hconv
      (fun i ↦ D.algebraicSpace i.unop) (fun i ↦ D.quasiCompact i.unop) D.transition_affine
      (affineLineSpace B S hS).property (terminalSpace B S hS).property _ hφ _ _
      (hT.hom_ext _ _) (congrArg (·.hom) hlim)
    refine ⟨j.unop, leOfHom m.unop, (globalFunctionsHomEquiv B S hS (D.stage j.unop)).injective ?_⟩
    rw [globalFunctionsHomEquiv_natural, globalFunctionsHomEquiv_natural]
    exact ObjectProperty.hom_ext _ hm

/-- `Γ(X, 𝒪_X) = colim Γ(X_i, 𝒪_{X_i})` for an index set of cardinality below the cofinality of the
bound of the site. -/
theorem isGlobalFunctionsColimit (hI : #I < B.cutoff.ord.cof) : D.IsGlobalFunctionsColimit :=
  D.isGlobalFunctionsColimit_of_siteContainsBaseChangeLimits <|
    have : Nonempty I := ⟨D.base⟩
    IsSiteSmall.siteContainsBaseChangeLimits B S hS D.system (IsSiteSmall.of_lt_cof_op hI)

end DescentSituation

end AlgebraicGeometry.Space
