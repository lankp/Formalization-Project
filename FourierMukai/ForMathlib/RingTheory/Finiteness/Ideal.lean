/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Principal ideals are finitely generated

Mathlib states that `R ∙ x` is a finitely generated submodule (`Submodule.fg_span_singleton`).
This file restates it for the ideal `Ideal.span {f}`, so that the proof has the type
`(Ideal.span {f}).FG` itself.  Instance search, which unfolds only reducible definitions, does not
identify `(R ∙ f).FG` with `(Ideal.span {f}).FG`; statements indexed by a finitely generated ideal,
such as AxiomMath's `Dualizing.derivedPowerTorsionProperty A I hI`, therefore need a proof of the
latter type for their instances to apply.

## Main results

* `Ideal.fg_span_singleton`: the principal ideal `(f)` is finitely generated.
-/

namespace Ideal

variable {R : Type*} [CommSemiring R]

/-- A principal ideal is finitely generated. -/
theorem fg_span_singleton (f : R) : (Ideal.span {f}).FG :=
  Submodule.fg_span_singleton f

end Ideal
