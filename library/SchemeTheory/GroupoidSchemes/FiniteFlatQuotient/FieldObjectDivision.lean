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
# Dividing a groupoid scheme whose object scheme is the spectrum of a field

Let `(U, R, s, t, c)` be a groupoid scheme over `S` whose scheme of objects is the spectrum of a
field `k`, and let `(U, P, s|_P, t|_P, c|_P)` be a subgroupoid on the same object scheme whose
pre-relation is a monomorphism and whose source and target maps are merely *finite*. Then the
hypotheses of **Stacks 04S4** are met, so the groupoid can be divided by `P`; and the quotient
`Ū` is the spectrum of a field.

Both improvements over the general statement come from the object scheme being the spectrum of a
field. Finite local freeness of `s|_P` and `t|_P` is automatic: a module over a field is flat,
and a field is Noetherian, so a finite morphism to the spectrum of a field is flat and locally
of finite presentation, which is **Stacks 02KB**. And the quotient morphism `U ⟶ Ū` is finite
locally free and surjective, hence faithfully flat, so `Γ(Ū)` is a subring of `Γ(U) = k` over
which `k` is integral — and such a subring is a field.

This is the step of the proof of **Stacks 06N0** (a DM, locally Noetherian, reduced algebraic
stack with a one-point space has a surjective étale cover by the spectrum of a field) which
produces the field: the groupoid there is the one of a flat presentation `Spec k ⟶ 𝒵`, the
subgroupoid `P` is the open-and-closed piece of `R` through the identity, and the field of the
conclusion is the field `k₀` of invariants, so that `Ū = Spec k₀`.

## References

* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
* [Stacks Project, Tag 03BJ](https://stacks.math.columbia.edu/tag/03BJ)
* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 04S4](https://stacks.math.columbia.edu/tag/04S4)
* [Stacks Project, Tag 06N0](https://stacks.math.columbia.edu/tag/06N0)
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
