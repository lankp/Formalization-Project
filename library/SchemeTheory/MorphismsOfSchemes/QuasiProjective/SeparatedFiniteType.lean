/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiProjective/SeparatedFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# H-quasi-projective morphisms are separated and of finite type

## Main results

* `AlgebraicGeometry.IsHQuasiProjective.locallyOfFiniteType`,
  `AlgebraicGeometry.IsHQuasiProjective.quasiCompact`,
  `AlgebraicGeometry.IsHQuasiProjective.isSeparated`: an H-quasi-projective morphism is of finite
  type and separated.

## References

* [Stacks Project, Tag 01VX](https://stacks.math.columbia.edu/tag/01VX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {f : X ⟶ S}

namespace IsHQuasiProjective

/-- An H-quasi-projective morphism is a quasi-compact immersion followed by a proper morphism. -/
private theorem exists_immersion_comp_isProper (hf : IsHQuasiProjective f) :
    ∃ (Y : Scheme.{u}) (i : X ⟶ Y) (p : Y ⟶ S),
      IsImmersion i ∧ QuasiCompact i ∧ IsProper p ∧ f = i ≫ p := by
  obtain ⟨n, i, hi, hqc, hif⟩ := hf
  exact ⟨_, i, _, hi, hqc, isProper_projectiveSpaceOver n S, hif.symm⟩

/-- An H-quasi-projective morphism is locally of finite type. -/
@[stacks 01VX "finite_type"]
theorem locallyOfFiniteType (hf : IsHQuasiProjective f) : LocallyOfFiniteType f := by
  obtain ⟨Y, i, p, hi, hqc, hp, rfl⟩ := exists_immersion_comp_isProper hf
  infer_instance

/-- An H-quasi-projective morphism is quasi-compact. -/
@[stacks 01VX "finite_type"]
theorem quasiCompact (hf : IsHQuasiProjective f) : QuasiCompact f := by
  obtain ⟨Y, i, p, hi, hqc, hp, rfl⟩ := exists_immersion_comp_isProper hf
  infer_instance

/-- An H-quasi-projective morphism is separated. -/
@[stacks 01VX "separated"]
theorem isSeparated (hf : IsHQuasiProjective f) : IsSeparated f := by
  obtain ⟨Y, i, p, hi, hqc, hp, rfl⟩ := exists_immersion_comp_isProper hf
  infer_instance

end IsHQuasiProjective

end AlgebraicGeometry
