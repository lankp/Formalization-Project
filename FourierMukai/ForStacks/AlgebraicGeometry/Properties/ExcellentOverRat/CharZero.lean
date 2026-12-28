/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Properties.ExcellentOverRat.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Data.Rat.Cast.CharZero

/-!
# The characteristic of the local rings of a scheme over the rational numbers

## Main results

* `AlgebraicGeometry.IsExcellentOverRat.charZero_stalk` and
  `AlgebraicGeometry.IsExcellentOverRat.charZero_residueField`: it is zero.
-/

public section

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}}

/-- A nonzero ring which receives a map from functions on a scheme over `ℚ` has characteristic
zero. -/
theorem IsExcellentOverRat.charZero_of_ringHom (hW : IsExcellentOverRat W) {R : Type*} [CommRing R]
    [Nontrivial R] {U : W.Opens} (φ : Γ(W, U) →+* R) : CharZero R := by
  obtain ⟨p⟩ := hW.over_rat
  let f : ℚ →+* R := ((φ.comp ((W.presheaf.map (CategoryTheory.homOfLE le_top).op).hom.comp
    p.appTop.hom)).comp (Scheme.ΓSpecIso _).inv.hom).comp
      (ULift.ringEquiv.{0, u} (R := ℚ)).symm.toRingHom
  exact f.charZero_iff f.injective |>.1 inferInstance

/-- The local rings of a scheme over `ℚ` have characteristic zero. -/
theorem IsExcellentOverRat.charZero_stalk (hW : IsExcellentOverRat W) (x : W) :
    CharZero (W.presheaf.stalk x) :=
  hW.charZero_of_ringHom (W.presheaf.germ ⊤ x trivial).hom

/-- The residue fields of a scheme over `ℚ` have characteristic zero. -/
theorem IsExcellentOverRat.charZero_residueField (hW : IsExcellentOverRat W) (x : W) :
    CharZero (IsLocalRing.ResidueField (W.presheaf.stalk x)) :=
  hW.charZero_of_ringHom ((IsLocalRing.residue _).comp (W.presheaf.germ ⊤ x trivial).hom)

end AlgebraicGeometry
