/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# The local rings of an affine open subscheme

## Main results

* `AlgebraicGeometry.IsOpenImmersion.nonempty_stalk_ringEquiv`: for an open immersion
  `Spec A ⟶ X`, the local rings of `X` at the points of the image are the localizations of `A` at
  its prime ideals.

## Tags

open immersion, stalk, localization
-/

public section

universe u

open CategoryTheory

/-- **The local rings of an affine open subscheme.**  For an open immersion `j : Spec A ⟶ X` and a
prime ideal `q` of `A`, the local ring of `X` at `j(q)` is the localization of `A` at `q`. -/
theorem AlgebraicGeometry.IsOpenImmersion.nonempty_stalk_ringEquiv {X : Scheme.{u}}
    {A : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j] (q : PrimeSpectrum A) :
    Nonempty (X.presheaf.stalk (j q) ≃+* Localization.AtPrime q.asIdeal) :=
  have : IsIso (j.stalkMap q) := LocallyRingedSpace.IsOpenImmersion.stalk_iso j.toLRSHom q
  ⟨(asIso (j.stalkMap q)).commRingCatIsoToRingEquiv.trans
    (StructureSheaf.stalkIso A q).toRingEquiv.symm⟩
