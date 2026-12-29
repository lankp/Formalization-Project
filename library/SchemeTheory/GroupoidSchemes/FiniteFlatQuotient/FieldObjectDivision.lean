/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatQuotient/FieldObjectDivision.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Field.Equiv
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.IntegralInvariants
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import SchemeTheory.Descent.LocalOnSourceTopologies.CanonicalDatum
public import SchemeTheory.MoreOnMorphisms.Descent.SeparatedQuasiFiniteSchemeDescent
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.FiniteFlatQuotient.SubgroupoidDivision
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import SchemeTheory.GroupoidSchemes.Stabilizer.Evaluation
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Comp
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleFieldAtlas
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover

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

## Implementation notes

That the object scheme is the spectrum of a field is expressed by an isomorphism
`G.objects.left ≅ Spec k`, as elsewhere for groupoid schemes on a field, rather than by an
equality; the subgroupoid's object scheme is then the spectrum of a field through the equality
of object schemes the subgroupoid carries.

The field-ness of the quotient is stated for the global functions of the quotient scheme rather
than as an isomorphism onto the spectrum of a named field. That is the shape in which it is
produced: `AlgebraicGeometry.GroupoidScheme.Division` records the quotient as an affine scheme,
not as the spectrum of the invariant ring, and the global functions of an affine scheme together
with `AlgebraicGeometry.Scheme.isoSpec` recover the spectrum presentation. The clause about the
invariant ring is stated separately, since that is the ring the source's proof names.

Injectivity of `Γ(Ū) ⟶ Γ(U)` is not available from surjectivity of `U ⟶ Ū` alone — a surjection
of affine schemes can have a non-reduced target — and comes from faithful flatness, which is
flatness together with surjectivity on spectra. That step is not redone here: it is
`AlgebraicGeometry.Space.exists_algebra_isField_of_isFinite_flat_surjective`, and
`AlgebraicGeometry.isField_sections_of_isFiniteLocallyFree_of_surjective` only moves it from
morphisms of spectra of rings to morphisms of affine schemes. For the invariant ring the
injectivity is instead free: the map is the inclusion of a subring.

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

open DCAG.Groupoids DCAG.Morphisms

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
