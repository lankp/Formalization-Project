/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BoundedBelowPlus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBoundAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsPushforwardAnyModel

/-!
# Further results

Results complementing
`DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelow`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe w u

namespace DCAG.Duality

/-- `D⁺_QCoh(𝒪_Z)`: the full subcategory of the quasi-coherent derived category of a scheme on the
objects with bounded-below cohomology. The exceptional inverse image of [Stacks, Tag 0AA0] is a
functor between these categories. -/
abbrev quasiCoherentDerivedCategoryPlusOfModel (Z : Scheme.{u}) [HasDerivedCategory.{w} Z.Modules] :
    Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun K : quasiCoherentDerivedCategory Z => DerivedCategoryB.IsBoundedBelow K.obj)

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]

end DCAG.Duality

end
