/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.FieldToResidue

/-!
# Differential forms at a regular point of a variety

## Main definitions

* `AlgebraicGeometry.Scheme.algebraStalkOfField`: the `k`-algebra structure on a local ring.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

section Field

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))

/-- The local ring of a scheme over a field `k` at a point, as a `k`-algebra.  For an integral
scheme and its generic point, this is the function field. -/
@[instance_reducible]
noncomputable def algebraStalkOfField (z : Z) : Algebra k (Z.presheaf.stalk z) :=
  (fieldToStalk f z).hom.toAlgebra

end Field

end AlgebraicGeometry.Scheme
