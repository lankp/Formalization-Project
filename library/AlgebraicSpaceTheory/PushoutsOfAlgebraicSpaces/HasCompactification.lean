/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/HasCompactification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Compactifications of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.HasCompactification`: a morphism `X ⟶ Y` is a quasi-compact open
  immersion followed by a proper morphism

## Main results

* `AlgebraicGeometry.Space.HasCompactification.isSeparated`: such a morphism is separated

## References

* [Stacks Project, Section 0F44](https://stacks.math.columbia.edu/tag/0F44)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphism `f : X ⟶ Y` of algebraic spaces *has a compactification* if it is a quasi-compact
open immersion `X ⟶ X'` followed by a proper morphism `X' ⟶ Y` of algebraic spaces. -/
def HasCompactification {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop :=
  ∃ (X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (j : X ⟶ X') (p : X' ⟶ Y),
    IsAlgebraicSpace B S hS X' ∧ IsOpenImmersion B S hS j ∧ IsQuasiCompact B S hS j ∧
      IsProper B S hS p ∧ j ≫ p = f

namespace HasCompactification

variable {B S hS} {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism equal to one with a compactification has a compactification. -/
theorem of_eq {f f' : X ⟶ Y} (h : f = f') (hf : HasCompactification B S hS f) :
    HasCompactification B S hS f' := h ▸ hf

/-- A quasi-compact open immersion followed by a proper morphism has a compactification. -/
theorem of_isOpenImmersion_isProper {X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (j : X ⟶ X')
    (p : X' ⟶ Y) (hX' : IsAlgebraicSpace B S hS X') (hj : IsOpenImmersion B S hS j)
    (hjqc : IsQuasiCompact B S hS j) (hp : IsProper B S hS p) :
    HasCompactification B S hS (j ≫ p) :=
  ⟨X', j, p, hX', hj, hjqc, hp, rfl⟩

/-- A morphism with a compactification is separated. -/
theorem isSeparated {f : X ⟶ Y} (hf : HasCompactification B S hS f) :
    IsSeparated B S hS f := by
  obtain ⟨X', j, p, -, hj, -, hp, rfl⟩ := hf
  exact isSeparated_comp B S hS j p
    (isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS hj)) hp.1

end HasCompactification

end AlgebraicGeometry.Space
