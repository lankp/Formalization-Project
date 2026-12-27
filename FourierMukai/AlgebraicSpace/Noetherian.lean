/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.ResidueField.Defs
public import FourierMukai.Statements.Notions
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.InductionPrinciple.QuasiSeparated

/-!
# Noetherian schemes of the site

A Noetherian scheme of the site represents a Noetherian algebraic space.

## Main results

* `FourierMukai.AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian`: the algebraic space represented
  by a Noetherian scheme is Noetherian.
* `FourierMukai.AlgebraicSpace.isNoetherianSpace_residueFieldObject`: the spectrum of a residue
  field is Noetherian.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The algebraic space represented by a Noetherian scheme of the site is Noetherian. -/
theorem isNoetherian_yoneda_of_isNoetherian (T : BigFppfOver B S hS)
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)] :
    Space.IsNoetherian B S hS B.contains_terminal (yoneda.obj T) :=
  ⟨isQuasiCompactSpace_yoneda_obj B S hS inferInstance,
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS B.contains_terminal T).2
      inferInstance,
    hasEtaleLocalProperty_of_representable B S hS _ _ T (Iso.refl _) inferInstance⟩

/-- The spectrum of the residue field of a point of a scheme is a Noetherian algebraic space. -/
theorem isNoetherianSpace_residueFieldObject {P : BigFppfOver B S hS}
    (x : (BigFppfOver.toScheme B S hS).obj P) :
    IsNoetherianSpace (Space.yonedaSpace B S hS (residueFieldObject P x)) :=
  have : IsNoetherian ((BigFppfOver.toScheme B S hS).obj (residueFieldObject P x)) :=
    inferInstanceAs (IsNoetherian (Spec (((BigFppfOver.toScheme B S hS).obj P).residueField x)))
  isNoetherian_yoneda_of_isNoetherian _

end FourierMukai.AlgebraicSpace
