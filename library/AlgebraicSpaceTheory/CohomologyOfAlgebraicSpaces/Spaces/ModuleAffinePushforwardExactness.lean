/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleAffinePushforwardExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffineBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportMonoEpi
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCofinal

/-!
# The direct image along an affine morphism preserves epimorphisms

## References

* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Properties checked on the affine chart diagrams -/

section ChartDiagram

variable {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y) {M N : Modules.{u, u} B S hS X.1 X.2}
  (φ : M ⟶ N)

/-- A morphism of modules on `X` is an epimorphism if it is surjective on sections over the affine
charts of `X` that lie over affine charts of `Y`. -/
theorem epi_of_surjective_affineChartDiagram
    (h : ∀ d : ChartDiagram B S hS X.1 Y.1 g.hom, IsAffine (chartScheme d.U) →
      IsAffine (chartScheme d.V) → Function.Surjective (φ.val.app (op d.U))) :
    Epi φ := by
  have hcov := generate_affineChartDiagram_mem_topology B S hS g (fun _ ↦ True)
    (fun _ _ ↦ trivial)
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective φ ⟨fun {U} s ↦ ?_⟩
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_ (hcov U)
  rintro W b ⟨Z, l, a, ⟨hZ, d, rfl, hV, -⟩, rfl⟩
  refine (Presheaf.imageSieve _ s).downward_closed ?_ l
  obtain ⟨t, ht⟩ := h d hZ hV (((PresheafOfModules.toPresheaf _).obj N.val).map a.op s)
  exact ⟨t, ht⟩

end ChartDiagram

/-! ### The direct image along an affine morphism -/

section Pushforward

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

variable (hf : IsAffineHom B S hS f.hom) {M N : Modules.{u, u} B S hS X.1 X.2}
include hf

/-- The direct image along an affine morphism takes an epimorphism of quasi-coherent modules to an
epimorphism. -/
theorem epi_modulePushforward_map_of_isAffineHom (hM : M.IsQuasicoherentOnSite)
    (hN : N.IsQuasicoherentOnSite) (φ : M ⟶ N) [Epi φ] :
    Epi ((modulePushforward B S hS f).map φ) := by
  refine epi_of_surjective_affineChartDiagram (𝟙 Y) _ fun d hU _ z ↦ ?_
  obtain ⟨W, b, hb, hWa, _⟩ := exists_affine_chart_isIso_chartLift f hf d.U hU
  have hbij := fun F ↦
    bijective_modulePushforwardCounitApp_of_isIso_chartLift f F ⟨W, d.U, b, hb⟩
  obtain ⟨m, hm⟩ := surjective_val_app_of_epi_of_isQuasicoherentOnSite φ inferInstance hM hN W hWa
    (modulePushforwardCounitApp B S hS f N ⟨W, d.U, b, hb⟩ z)
  obtain ⟨z', rfl⟩ := (hbij M).2 m
  exact ⟨z', (hbij N).1 ((modulePushforwardCounitApp_map B S hS f φ _ z').trans hm)⟩

end Pushforward

end AlgebraicGeometry.Space
