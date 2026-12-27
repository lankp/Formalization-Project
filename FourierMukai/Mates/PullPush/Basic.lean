/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Mates.PullPush.Defs

/-!
# Characterizing lemmas for quasi-compact and quasi-separated spaces

Lemmas on the definitions of `FourierMukai/Mates/PullPush/Defs.lean`: the condition that defines
`IsQcqs`.  Other files use them, and not the bodies of the definitions.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Mates

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `X` is quasi-compact and quasi-separated if and only if it has the two properties. -/
theorem isQcqs_iff {X : AlgebraicSpaces B S hS} :
    IsQcqs X ↔ IsQuasiCompactSpace B S hS X.1 ∧ IsQuasiSeparatedSpace X :=
  .rfl

/-- A quasi-compact and quasi-separated space is quasi-compact. -/
theorem IsQcqs.isQuasiCompactSpace {X : AlgebraicSpaces B S hS} (h : IsQcqs X) :
    IsQuasiCompactSpace B S hS X.1 :=
  (isQcqs_iff.1 h).1

/-- A quasi-compact and quasi-separated space is quasi-separated. -/
theorem IsQcqs.isQuasiSeparatedSpace {X : AlgebraicSpaces B S hS} (h : IsQcqs X) :
    IsQuasiSeparatedSpace X :=
  (isQcqs_iff.1 h).2

end FourierMukai.Mates
