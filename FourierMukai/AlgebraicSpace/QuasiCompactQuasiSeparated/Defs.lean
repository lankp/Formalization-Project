/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs

/-!
# Quasi-compact and quasi-separated morphisms

The property of a morphism of algebraic spaces to be quasi-compact and quasi-separated.

## Main definitions

* `Duality.IsQcqsHom`: the hypotheses of Stacks 0E55 on a morphism `f : X ⟶ Y`: `X` quasi-compact
  and quasi-separated, `Y` quasi-separated, and `f` quasi-compact and quasi-separated (the last two
  follow from the first three, Stacks 073B.

## References

* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace FourierMukai.Duality

/-- The hypotheses of Stacks 0E55 on a morphism `f : X ⟶ Y`: `X` quasi-compact and
quasi-separated, `Y` quasi-separated, and `f` quasi-compact and quasi-separated (the last two
follow from the first three, Stacks 073B; they are recorded so that `Rf_*` on `D_qc` can be
written). -/
structure IsQcqsHom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) : Prop where
  /-- The source is quasi-compact. -/
  srcQc : IsQuasiCompactSpace B S hS X.1
  /-- The source is quasi-separated. -/
  srcQs : IsQuasiSeparatedSpace X
  /-- The target is quasi-separated. -/
  tgtQs : IsQuasiSeparatedSpace Y
  /-- The morphism is quasi-compact. -/
  qc : IsQuasiCompact B S hS f.hom
  /-- The morphism is quasi-separated. -/
  qs : IsQuasiSeparated B S hS f.hom

end FourierMukai.Duality
