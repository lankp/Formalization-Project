/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ConormalModuleBaseChangeFlat.lean,
CoherentAdicExactnessLocal.lean, DefiningIdealFiniteTypeOfQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.SitesAndSheaves.WeaklyContractible
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# Modules on an algebraic space

## Main results

* `exactFunctor_modulePullback_of_isFlat`: the pullback of modules along a flat morphism is exact.
* `modules_epi_iff_exists_covering`: a morphism of modules is an epimorphism if and only if the
  sections of the target lift locally.
* `isFiniteTypeOnSite_unit_structureRingSheaf`: the structure sheaf is a module of finite type.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 04JC
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The pullback of modules along a flat morphism of algebraic spaces is exact. -/
theorem exactFunctor_modulePullback_of_isFlat {X X' : AlgebraicSpaces B S hS} (g : X ⟶ X')
    (hg : (smallEtaleRingedToposHom B S hS g).IsFlat) :
    exactFunctor (Modules.{u, u} B S hS X'.1 X'.2) (Modules.{u, u} B S hS X.1 X.2)
      (modulePullback B S hS g) :=
  DCAG.Sheaves.RingedToposModules.pullbackModules_exact_of_isFlatMap
    (smallEtaleRingedToposHom B S hS g) hg

/-- A morphism `φ` of modules on an algebraic space is an epimorphism if and only if each section of
its target on an étale chart lifts on the members of an étale covering of the chart. -/
theorem modules_epi_iff_exists_covering (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) {M N : Modules.{u, u} B S hS F hF} (φ : M ⟶ N) :
    Epi φ ↔ ∀ (U : SmallEtale B S hS F) (s : N.val.obj (op U)),
      ∃ T : Sieve U, T ∈ SmallEtale.topology B S hS F U ∧
        ∀ ⦃V : SmallEtale B S hS F⦄ (g : V ⟶ U), T g →
          ∃ t : M.val.obj (op V), φ.val.app (op V) t = N.val.map g.op s := by
  refine ⟨fun _ U s ↦ DCAG.SheafOfModules.EpiMono.exists_covering_of_epi φ s, fun h ↦
    DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective φ ⟨fun {U} s ↦ ?_⟩⟩
  obtain ⟨T, hT, hlift⟩ := h U s
  exact (SmallEtale.topology B S hS F).superset_covering (fun _ g hg ↦ hlift g hg) hT

/-- The structure sheaf of an algebraic space is a module of finite type. -/
theorem isFiniteTypeOnSite_unit_structureRingSheaf (X : AlgebraicSpaces B S hS) :
    SheafOfModules.IsFiniteTypeOnSite
      (SheafOfModules.unit (structureRingSheaf B S hS X) : Modules.{u, u} B S hS X.1 X.2) :=
  DCAG.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType _ inferInstance

end AlgebraicGeometry.Space
