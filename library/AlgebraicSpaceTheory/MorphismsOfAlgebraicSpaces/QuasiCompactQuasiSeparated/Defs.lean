/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs

/-!
# Quasi-compact and quasi-separated morphisms

The property of a morphism of algebraic spaces to be quasi-compact and quasi-separated.

## Main definitions

* `Duality.IsQcqsHom`: `X` is quasi-compact and quasi-separated, `Y` is quasi-separated, and
  `f : X ⟶ Y` is quasi-compact and quasi-separated.

## References

* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.Duality

/-- The hypotheses on a morphism `f : X ⟶ Y` under which `Rf_*` on `D_qc` has a right adjoint
([Stacks, Tag 0E55]): `X` quasi-compact and quasi-separated, `Y` quasi-separated, and `f`
quasi-compact and quasi-separated. The last two follow from the first three; they are recorded so
that `Rf_*` on `D_qc` can be written. -/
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

end DCAG.Duality
