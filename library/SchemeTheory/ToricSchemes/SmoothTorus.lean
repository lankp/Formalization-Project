/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Fans.Basic
public import SchemeTheory.ToricSchemes.Variety.Basic
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.Smooth
import SchemeTheory.Varieties.Smooth.RegularStalk

/-!
# Split tori are smooth

## Main results

* `DCAG.Toric.smooth_of_isSplitTorus`: a split torus over a field is smooth.
* `DCAG.Toric.isRegularLocalRing_stalk_of_mem_opensRange`: a toric variety is regular at the
  points of the torus.

## Tags

torus, toric variety, smooth, regular
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k]

/-- A split torus over a field is smooth. -/
theorem smooth_of_isSplitTorus (T : Over (Spec (.of k))) [GrpObj T] [IsSplitTorus k T] :
    Smooth T.hom := by
  obtain ⟨M, _, _, _, e, _⟩ := IsSplitTorus.exists_iso (k := k) (T := T)
  have := AddMonoidAlgebra.smooth k M
  have : Smooth (splitTorus k M).hom :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 ((RingHom.smooth_algebraMap ..).2 this)
  rw [← Over.w e.hom]
  infer_instance

/-- A normal toric variety is regular at the points of its torus. -/
theorem isRegularLocalRing_stalk_of_mem_opensRange {T Z : Over (Spec (.of k))}
    [GrpObj T] [IsSplitTorus k T] [ModObj T Z] (i : T ⟶ Z) [h : IsToricVariety i] {z : Z.left}
    (hz : z ∈ i.left.opensRange) : IsRegularLocalRing (Z.left.presheaf.stalk z) := by
  have := smooth_of_isSplitTorus T
  have : IsOpenImmersion i.left := h.toIsOpenImmersion
  obtain ⟨t, rfl⟩ := hz
  have := isRegularLocalRing_stalk_of_smooth_over_field T.hom t
  exact .of_ringEquiv (asIso (i.left.stalkMap t)).commRingCatIsoToRingEquiv.symm

end DCAG.Toric
