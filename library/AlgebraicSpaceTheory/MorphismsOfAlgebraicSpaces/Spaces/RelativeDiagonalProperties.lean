/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeDiagonalProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonal

/-!
# The relative diagonal of a morphism of algebraic spaces

The relative diagonal `F ⟶ F ×[G] F` of a morphism out of an algebraic space is a base change of the
diagonal of `F`.

## Main results

* `AlgebraicGeometry.presheaf_locallyOfFiniteType_pullbackDiagonal`: **Stacks 03HK, (2)**, it is
  locally of finite type.
* `AlgebraicGeometry.presheaf_monomorphisms_pullbackDiagonal`: **Stacks 03HK, (3)**, it is a
  monomorphism.

## References

* [Stacks Project, Tag 03HK](https://stacks.math.columbia.edu/tag/03HK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03HK, (2).** The relative diagonal of a morphism out of an algebraic space is locally
of finite type. -/
@[stacks 03HK "part (2)"]
theorem presheaf_locallyOfFiniteType_pullbackDiagonal (f : F ⟶ G)
    (hF : IsAlgebraicSpace B S hS F) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (pullback.diagonal f) :=
  presheaf_pullbackDiagonal_of_diag B S hS f _
    (presheaf_locallyOfFiniteType_diag B S hS F hF)

/-- **Stacks 03HK, (3).** The represented base changes of the relative diagonal of a morphism out of
an algebraic space are monomorphisms. -/
@[stacks 03HK "part (3)"]
theorem presheaf_monomorphisms_pullbackDiagonal (f : F ⟶ G)
    (hF : IsAlgebraicSpace B S hS F) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (MorphismProperty.monomorphisms Scheme.{u})
      (BigFppfOver.toScheme B S hS))) (pullback.diagonal f) :=
  presheaf_pullbackDiagonal_of_diag B S hS f _
    (presheaf_monomorphisms_diag B S hS F hF)

end AlgebraicGeometry

end
