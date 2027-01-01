/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparatedVariants.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC

/-!
# Separated morphisms are locally separated and quasi-separated

## Main results

* `AlgebraicGeometry.Space.isImmersion_of_isClosedImmersion`: a closed immersion is an immersion.
* `AlgebraicGeometry.Space.isLocallySeparated_of_isSeparated`,
  `AlgebraicGeometry.Space.isQuasiSeparated_of_isSeparated`: a separated morphism is locally
  separated and quasi-separated ([Stacks, Tag 03KK]).
* `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isAbsolutelySeparated`: **Stacks 03DY,
  (1)**, a separated algebraic space is quasi-separated.

## References

* [Stacks Project, Tag 03DY](https://stacks.math.columbia.edu/tag/03DY)
* [Stacks Project, Tag 03KK](https://stacks.math.columbia.edu/tag/03KK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A closed immersion of schemes is an immersion. -/
theorem isClosedImmersion_le_isImmersion :
    (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) ≤
      (@AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u}) :=
  fun _ _ f (_ : AlgebraicGeometry.IsClosedImmersion f) ↦ inferInstance

/-- A closed immersion of algebraic spaces is an immersion. -/
theorem isImmersion_of_isClosedImmersion
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G} (hf : IsClosedImmersion B S hS f) :
    IsImmersion B S hS f :=
  MorphismProperty.relative_monotone
    (MorphismProperty.monotone_inverseImage _ isClosedImmersion_le_isImmersion) _ hf

/-- **Stacks 03KK, locally separated.** A separated morphism of algebraic spaces is locally
separated. -/
@[stacks 03KK "locally separated"]
theorem isLocallySeparated_of_isSeparated
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G} (hf : IsSeparated B S hS f) :
    IsLocallySeparated B S hS f :=
  isImmersion_of_isClosedImmersion B S hS hf

/-- **Stacks 03KK, quasi-separated.** A separated morphism of algebraic spaces is quasi-separated.
-/
@[stacks 03KK "quasi-separated"]
theorem isQuasiSeparated_of_isSeparated
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G} (hf : IsSeparated B S hS f) :
    IsQuasiSeparated B S hS f :=
  isQuasiCompact_of_isClosedImmersion' B S hS hf

/-- A closed immersion of schemes is quasi-compact. -/
private theorem isClosedImmersion_le_quasiCompact :
    (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) ≤
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u}) :=
  fun _ _ f (_ : AlgebraicGeometry.IsClosedImmersion f) ↦ inferInstance

/-- **Stacks 03DY, (1), quasi-separated.** A separated algebraic space is quasi-separated. -/
@[stacks 03DY "part (1): quasi-separated"]
theorem isAbsolutelyQuasiSeparated_of_isAbsolutelySeparated (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAbsolutelySeparated B S hS F) :
    IsAbsolutelyQuasiSeparated B S hS F :=
  MorphismProperty.relative_monotone
    (MorphismProperty.monotone_inverseImage _ isClosedImmersion_le_quasiCompact) _ hF

end AlgebraicGeometry.Space

end
