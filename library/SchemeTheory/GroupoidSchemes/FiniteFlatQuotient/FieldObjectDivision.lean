/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatQuotient/FieldObjectDivision.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The global sections of a scheme isomorphic to the spectrum of a field

If a scheme `X` is isomorphic to `Spec k` for a field `k`, then its ring of global sections is
isomorphic to `k`, and so is a field.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry


/-! ### Global functions on a scheme isomorphic to the spectrum of a field -/

/-- The ring of global functions on a scheme presented with an isomorphism onto the spectrum of
a field is that field. -/
def sectionsRingEquivOfIsoSpecField {X : Scheme.{u}} (k : Type u) [Field k]
    (e : X ≅ Spec (.of k)) : Γ(X, ⊤) ≃+* k :=
  (Scheme.Γ.mapIso e.symm.op).commRingCatIsoToRingEquiv.trans
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv

/-- The global functions on a scheme isomorphic to the spectrum of a field are a field. -/
theorem isField_sections_of_isoSpecField {X : Scheme.{u}} (k : Type u) [Field k]
    (e : X ≅ Spec (.of k)) : IsField Γ(X, ⊤) :=
  MulEquiv.isField (Field.toIsField k) (sectionsRingEquivOfIsoSpecField k e).toMulEquiv

end AlgebraicGeometry

end
