/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingModuleOverField
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.NormalizedStalksOfClosedPoints
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NagataFormalism

/-!
# The dualizing complex and the dualizing sheaf of a scheme over a field

## Main definitions

* `DCAG.FieldKernels.dualizingComplex`: the dualizing complex
  $f^!\mathcal{O}_{\operatorname{Spec}(k)}$.
* `DCAG.FieldKernels.dualizingSheaf`: the dualizing sheaf $\omega_Z$, the cohomology sheaf
  of the dualizing complex in degree $-\dim Z$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

/-- The complex $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ of a separated scheme of finite type over
a field, as an object of the derived category of $\mathcal{O}_Z$-modules. -/
def dualizingComplex : DerivedCategory Z.Modules :=
  (DCAG.DerivedModel.schemeModulesComparison Z).inverse.obj
    ((UpperShriek.nagata.shriek f (isShriekable_of_field f)).obj
      (derivedStructureSheafPlus (Spec (.of k)))).obj.obj

/-- The dualizing sheaf $\omega_Z = \mathcal{H}^{-\dim Z}(f^!\mathcal{O}_{\operatorname{Spec}(k)})$
of a separated scheme of finite type over a field. -/
def dualizingSheaf : Z.Modules :=
  (DerivedCategory.homologyFunctor Z.Modules (-(natDim Z : ℤ))).obj (dualizingComplex f)

end DCAG.FieldKernels
