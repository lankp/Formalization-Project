/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FpqcCoveringAtlas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Fpqc coverings and isomorphisms

Fpqc coverings are stable under composition with isomorphisms.

## Main results

* `AlgebraicGeometry.Space.isFpqcCovering_iso_comp`: an fpqc covering stays one if each member
  is preceded by an isomorphism.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If each member of an fpqc covering is preceded by an isomorphism, the family is an fpqc
covering. -/
theorem isFpqcCovering_iso_comp {I : Type v}
    {X Y : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (e : ∀ i, X i ⟶ Y i) [∀ i, IsIso (e i)] (g : ∀ i, Y i ⟶ Z)
    (hg : IsFpqcCovering B S hS g) :
    IsFpqcCovering B S hS fun i ↦ e i ≫ g i := by
  refine ⟨fun i ↦ (holdsOnEveryEtaleChart_iso_comp_iff B S hS _ (e i) (g i)).2 (hg.1 i),
    fun T h ↦ ?_⟩
  obtain ⟨V, hfinite, hcover, hfactor⟩ := hg.2 T h
  refine ⟨V, hfinite, hcover, fun j ↦ ?_⟩
  obtain ⟨i, b, hb⟩ := hfactor j
  exact ⟨i, b ≫ inv (e i), by rwa [Category.assoc, IsIso.inv_hom_id_assoc]⟩

end AlgebraicGeometry.Space

end
