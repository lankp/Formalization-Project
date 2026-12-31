/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenImmersionSurjectiveOnPointsIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# A surjective open immersion of presheaves is an isomorphism

## Main results

* `AlgebraicGeometry.Space.isIso_of_isOpenImmersion_of_surjective_pointsMap`: an open immersion of
  presheaves on the big fppf site of a scheme which is surjective on points is an isomorphism.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03MD](https://stacks.math.columbia.edu/tag/03MD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- An open immersion of presheaves on the big fppf site of `S` which is surjective on points is an
isomorphism. -/
theorem isIso_of_isOpenImmersion_of_surjective_pointsMap (f : X ⟶ Y)
    (hf : IsOpenImmersion B S hS f)
    (hs : Function.Surjective (pointsMap B S hS X f)) :
    IsIso f :=
  isIso_of_presheaf_isOpenImmersion_of_presheafSurjective B S hS f hf
    (presheafSurjective_of_isSurjective B S hS f hf.rep hs)

end AlgebraicGeometry.Space
