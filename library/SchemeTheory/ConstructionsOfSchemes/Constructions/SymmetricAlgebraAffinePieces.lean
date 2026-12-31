/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/SymmetricAlgebraAffinePieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjDegreeOneTriv.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeTwistRigidity.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.AffineChartSections
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.GeneratedInDegreeOne
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise

/-!
# The homogeneous pieces of `Sym(E)` over an affine open

The degree-`n` piece of `Sym(E)` is the sheafification of the presheaf
`PresheafOfModules.symPowInt n E.val`.  For `E` quasi-coherent the two have the same sections over
an affine open.

## Main results

* `AlgebraicGeometry.Scheme.Modules.bijective_symmetricAlgebra_sheafifyUnit_of_isAffineOpen`

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open PresheafOfModules

universe v u w

namespace AlgebraicGeometry.Scheme.Modules

universe u'

variable {X : Scheme.{u}} (E : SheafOfModules.{u} X.ringCatSheaf) [E.IsQuasicoherent]
  {V : X.Opens}

/-- For `E` quasi-coherent, the sheafification of the degree-`n` symmetric power of `E` is bijective
on sections over an affine open. -/
theorem bijective_symmetricAlgebra_sheafifyUnit_of_isAffineOpen (hV : IsAffineOpen V) (n : ℤ) :
    Function.Bijective (PresheafOfModules.Hom.app
      (sheafifyUnit (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
        (PresheafOfModules.symPowInt n E.val)) (op V)) :=
  DCAG.SymGraded.bijective_sheafifyUnit_app_of_isAffineOpen E hV n

end AlgebraicGeometry.Scheme.Modules
