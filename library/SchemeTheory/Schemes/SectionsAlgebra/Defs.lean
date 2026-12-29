/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The algebra of sections of a scheme over an affine base: definition

For a scheme $X \to \operatorname{Spec}(k)$ over a commutative ring $k$, the rings $\Gamma(U,
\mathcal{O}_X)$ are $k$-algebras.

## Main definitions

* `AlgebraicGeometry.Scheme.sectionsAlgebra`: the structure of $k$-algebra.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [CommRing k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- For a scheme $f \colon X \to \operatorname{Spec}(k)$, the $k$-algebra structure of $\Gamma(U,
\mathcal{O}_X)$.  It is an abbreviation, used as a local instance. -/
noncomputable abbrev sectionsAlgebra (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra

end AlgebraicGeometry.Scheme
