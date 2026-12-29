/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiProjective/SeparatedFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Blowup.QuasiProjective
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-projective morphisms are separated of finite type

A quasi-projective, H-quasi-projective or locally quasi-projective morphism of schemes is separated
and of finite type. Finite type is spelled as the conjunction of
`AlgebraicGeometry.LocallyOfFiniteType` and `AlgebraicGeometry.QuasiCompact`.

## Main results

* `AlgebraicGeometry.IsHQuasiProjective.locallyOfFiniteType`,
  `AlgebraicGeometry.IsHQuasiProjective.quasiCompact`,
  `AlgebraicGeometry.IsHQuasiProjective.isSeparated`: an H-quasi-projective morphism is locally of
  finite type, quasi-compact and separated.
* `AlgebraicGeometry.IsQuasiProjective.isSeparated`: a quasi-projective morphism is separated.
* `AlgebraicGeometry.IsLocallyQuasiProjective.locallyOfFiniteType`,
  `AlgebraicGeometry.IsLocallyQuasiProjective.quasiCompact` and
  `AlgebraicGeometry.IsLocallyQuasiProjective.isSeparated`: a locally quasi-projective morphism is
  locally of finite type, quasi-compact and separated.

That a quasi-projective morphism is of finite type is part of the definition of
`AlgebraicGeometry.IsQuasiProjective`, and is given by
`AlgebraicGeometry.IsQuasiProjective.locallyOfFiniteType` and
`AlgebraicGeometry.IsQuasiProjective.quasiCompact`.

## References

* [Stacks Project, Tag 01VX](https://stacks.math.columbia.edu/tag/01VX)
* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
* [Stacks Project, Tag 01T1](https://stacks.math.columbia.edu/tag/01T1)
* [Stacks Project, Tag 01VI](https://stacks.math.columbia.edu/tag/01VI)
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

/-- An H-quasi-projective morphism of schemes is locally of finite type. -/
@[stacks 01VX "finite_type"]
theorem locallyOfFiniteType (hf : IsHQuasiProjective f) : LocallyOfFiniteType f := by
  obtain ⟨Y, i, p, hi, hqc, hp, rfl⟩ := exists_immersion_comp_isProper hf
  infer_instance

/-- An H-quasi-projective morphism of schemes is quasi-compact. -/
@[stacks 01VX "finite_type"]
theorem quasiCompact (hf : IsHQuasiProjective f) : QuasiCompact f := by
  obtain ⟨Y, i, p, hi, hqc, hp, rfl⟩ := exists_immersion_comp_isProper hf
  infer_instance

/-- An H-quasi-projective morphism of schemes is separated. -/
@[stacks 01VX "separated"]
theorem isSeparated (hf : IsHQuasiProjective f) : IsSeparated f := by
  obtain ⟨Y, i, p, hi, hqc, hp, rfl⟩ := exists_immersion_comp_isProper hf
  infer_instance

end IsHQuasiProjective

end AlgebraicGeometry

end
