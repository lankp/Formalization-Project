/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The cohomology sheaves of an object of the derived category of a scheme

## Main definitions

* `AlgebraicGeometry.cohomologySheaf`: the sheaf $H^m(\omega)$.

## Implementation notes

It is an `abbrev`: a short name for Mathlib's `DerivedCategory.homologyFunctor`.
-/

@[expose] public section

open CategoryTheory

universe w u

namespace AlgebraicGeometry

/-- The cohomology sheaf $H^m(\omega)$. -/
noncomputable abbrev cohomologySheaf {W : Scheme.{u}} [HasDerivedCategory.{w} W.Modules]
    (ω : DerivedCategory W.Modules) (m : ℤ) : W.Modules :=
  (DerivedCategory.homologyFunctor W.Modules m).obj ω

end AlgebraicGeometry
