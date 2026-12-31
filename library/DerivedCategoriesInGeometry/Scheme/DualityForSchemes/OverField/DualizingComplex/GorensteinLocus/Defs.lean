/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.Locus
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.Basic

/-!
# The Gorenstein locus of a scheme over a field

## Main definitions

* `DCAG.FieldKernels.fieldGorensteinLocus`: the open subscheme of the Gorenstein points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

/-! ### The Gorenstein locus -/

section GorensteinLocus

variable [IsLocallyNoetherian Z]

/-- The Gorenstein locus of a separated scheme $Z$ of finite type over a field: the open subscheme
of the points $z$ at which $\mathcal{O}_{Z,z}$ is Gorenstein ([Stacks, Tag 0BFQ]). -/
def fieldGorensteinLocus : Z.Opens :=
  gorensteinLocus (dualizingComplex f) (isDualizingComplex_dualizingComplex f)

end GorensteinLocus

end DCAG.FieldKernels
