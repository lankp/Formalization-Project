/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/SingularLocus/JTwoCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.SchemeJTwoLocal.JTwoTFAE
public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwo
public import Preliminaries.MoreOnAlgebra.SingularLocus

/-!
# Local criteria for a scheme to be J-2

For a locally Noetherian scheme the J-2 condition is local: it can be tested on the members of
an arbitrary open covering, on the ring of sections of every affine open, or on the rings of
sections of the members of a single affine open covering. The condition is moreover inherited
by every scheme locally of finite type over the given one, and on an affine scheme it is the
ring-theoretic J-2 condition of its ring of sections.

## Main results

* `AlgebraicGeometry.Scheme.isJ2_of_locallyOfFiniteType`: a scheme locally of finite type over
  a J-2 scheme is J-2.
* `AlgebraicGeometry.Scheme.isJ2_tfae`: the four equivalent local characterizations.
* `AlgebraicGeometry.Scheme.isJ2_Spec_iff`: on the spectrum of a Noetherian ring the
  scheme-theoretic and the ring-theoretic J-2 conditions agree.

## Implementation notes

An open covering is an indexed family of opens whose supremum is `⊤`. Passing from an arbitrary
open covering to an affine one refines each member by the affine opens it contains, which is the
only place the basis of affine opens is used.

Local Noetherianity of a scheme locally of finite type over a locally Noetherian base is
automatic, by `AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian`. Since
`AlgebraicGeometry.Scheme.IsJ2` takes local Noetherianity as an instance argument, the statements
below request it as an instance argument too rather than carrying a `letI` in their types; being
a `Prop`, which proof is supplied makes no difference to the resulting statement.

The ring-theoretic condition is stated for the section ring `Γ(X, U)` of an affine open, which on
a spectrum differs from the original ring by `AlgebraicGeometry.Scheme.ΓSpecIso`. Transporting
the condition along a ring isomorphism is immediate from its definition, an isomorphism being of
finite type.

## References

* [Stacks Project, Tag 07R4](https://stacks.math.columbia.edu/tag/07R4)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- The ring-theoretic J-2 condition transports along a ring isomorphism: an isomorphism is of
finite type, so the two rings have the same finite type algebras. -/
private lemma isJ2_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : _root_.IsJ2 A) : _root_.IsJ2 B := by
  let : Algebra A B := e.toRingHom.toAlgebra
  have : Algebra.FiniteType A B :=
    Algebra.FiniteType.equiv inferInstance (AlgEquiv.ofRingEquiv (R := A) (f := e) fun _ => rfl)
  intro C _ _ _
  let : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType A C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact h C

/-- **Stacks Project, Tag 07R4.** On the spectrum of a Noetherian ring the scheme-theoretic J-2
condition is the ring-theoretic one. -/
@[stacks 07R4 "the affine case"]
public theorem isJ2_Spec_iff (R : Type u) [CommRing R] [IsNoetherianRing R] :
    IsJ2 (Spec (.of R)) ↔ _root_.IsJ2 R := by
  constructor
  · intro h
    have h3 : ∀ U : (Spec (.of R)).affineOpens, _root_.IsJ2 Γ(Spec (.of R), (U : _)) :=
      ((isJ2_tfae (Spec (.of R))).out 1 3).mp h
    exact isJ2_of_ringEquiv (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
      (h3 ⟨⊤, isAffineOpen_top _⟩)
  · intro h
    have h4 : ∃ (I : Type u) (U : I → (Spec (.of R)).affineOpens),
        (⨆ i, (U i : (Spec (.of R)).Opens)) = ⊤ ∧
          ∀ i, _root_.IsJ2 Γ(Spec (.of R), (U i : _)) :=
      ⟨PUnit.{u + 1}, fun _ => ⟨⊤, isAffineOpen_top _⟩, by simp,
        fun _ => isJ2_of_ringEquiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv h⟩
    exact ((isJ2_tfae (Spec (.of R))).out 4 1).mp h4

end AlgebraicGeometry.Scheme
