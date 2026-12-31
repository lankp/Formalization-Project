/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsFibreProductResidueIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable

/-!
# The point of a scheme given by a field-valued point

A field-valued point of the presheaf represented by an object `A` of the big fppf site is a morphism
from the spectrum of a field to the scheme of `A`.  Its class is the image of this spectrum.

## Main results

* `AlgebraicGeometry.Space.pointsToScheme_class_eq`: the point is the image of any point of the
  spectrum.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The point of a represented presheaf cut out by a field-valued point is the image of the closed
point of the field spectrum under the morphism of schemes that point is. -/
theorem pointsToScheme_class_eq (A : BigFppfOver B S hS)
    (p : FieldValuedPoint B S hS (yoneda.obj A))
    (s : (BigFppfOver.toScheme B S hS).obj p.siteObject) :
    pointsToScheme B S hS A (p.class B S hS (yoneda.obj A)) =
      (BigFppfOver.toScheme B S hS).map p.value s := by
  rw [pointsToScheme_class]
  change (BigFppfOver.toScheme B S hS).map p.value (IsLocalRing.closedPoint p.carrier) = _
  congr 1
  exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Spec (CommRingCat.of p.carrier))))
    _ _

end Space

end AlgebraicGeometry
