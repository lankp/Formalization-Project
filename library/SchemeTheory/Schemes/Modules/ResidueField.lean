/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The spectrum of the residue field of a point

Let $x$ be a point of a scheme $X$ and $i_x \colon \operatorname{Spec}(\kappa(x)) \to X$ the
canonical morphism.  The preimage under $i_x$ of every open neighborhood of $x$ is everything, so
the global sections of a direct image $(i_x)_*N$ are its stalk at $x$.

## Main results

* `AlgebraicGeometry.Scheme.fromSpecResidueField_preimage_eq_top`: the preimage of an open
  neighborhood of $x$ is $\operatorname{Spec}(\kappa(x))$.

## Tags

residue field, open neighborhood
-/

public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {x : X}

/-- The preimage of an open neighborhood of a point $x$ under the canonical morphism
$\operatorname{Spec}(\kappa(x)) \to X$ is $\operatorname{Spec}(\kappa(x))$. -/
theorem fromSpecResidueField_preimage_eq_top {V : X.Opens} (hV : x ∈ V) :
    X.fromSpecResidueField x ⁻¹ᵁ V = ⊤ :=
  top_le_iff.1 fun z _ ↦ by simpa [Scheme.Hom.mem_preimage] using hV

end AlgebraicGeometry.Scheme
