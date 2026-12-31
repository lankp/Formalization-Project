/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteLocallyFreeFiniteFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion

/-!
# Flat representable morphisms

A representable morphism of algebraic spaces is flat, or locally of finite presentation, if and only
if its base changes along schemes are.

## References

* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
* [Stacks Project, Tag 0416](https://stacks.math.columbia.edu/tag/0416)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 03ZW](https://stacks.math.columbia.edu/tag/03ZW)
* [Stacks Project, Tag 06G4](https://stacks.math.columbia.edu/tag/06G4)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `P` be étale local on the source and target, stable under base change and fpqc local on the
target. A representable morphism has `P` on every étale chart if and only if its base changes along
schemes have `P`. -/
private theorem holdsOnEveryEtaleChart_iff_presheaf {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.IsLocalAtTarget Scheme.fpqcPrecoverage]
    (hP : IsEtaleLocalOnSourceAndTarget P) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f) :
    HoldsOnEveryEtaleChart B S hS P f ↔
      (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf f :=
  have : P.IsLocalAtTarget Scheme.fppfPrecoverage :=
    MorphismProperty.IsLocalAtTarget.of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
  holdsOnEveryEtaleChart_iff_relative B S hS _ hP hX hY f hf

/-- A representable morphism of algebraic spaces is flat if and only if its base changes along
schemes are flat. -/
@[stacks 03MK "agreement of flatness with the notion for representable morphisms"]
theorem isFlat_iff_presheaf (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f) :
    IsFlat B S hS f ↔
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Flat.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f :=
  holdsOnEveryEtaleChart_iff_presheaf B S hS
    AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget hX hY hf

/-- A representable morphism of algebraic spaces is locally of finite presentation if and only if
its base changes along schemes are. -/
theorem isLocallyOfFinitePresentation_iff_presheaf (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f) :
    IsLocallyOfFinitePresentation B S hS f ↔
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf f :=
  holdsOnEveryEtaleChart_iff_presheaf B S hS
    AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget hX hY hf

end AlgebraicGeometry.Space

end
