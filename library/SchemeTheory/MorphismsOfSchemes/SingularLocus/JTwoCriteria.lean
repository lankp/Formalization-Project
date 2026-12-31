/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/SingularLocus/JTwoCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwoLocal
public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwo
public import Preliminaries.MoreOnAlgebra.SingularLocus

/-!
# J-2 schemes and J-2 rings

## Main results

* `AlgebraicGeometry.Scheme.isJ2_Spec_iff`: for a Noetherian ring `R` the scheme `Spec R` is J-2 if
  and only if `R` is J-2.

## References

* [Stacks Project, Tag 07R4](https://stacks.math.columbia.edu/tag/07R4)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- A ring isomorphic to a J-2 ring is J-2. -/
private lemma isJ2_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : _root_.IsJ2 A) : _root_.IsJ2 B := by
  let : Algebra A B := e.toRingHom.toAlgebra
  have : Algebra.FiniteType A B :=
    Algebra.FiniteType.equiv inferInstance (AlgEquiv.ofRingEquiv (R := A) (f := e) fun _ ↦ rfl)
  intro C _ _ _
  let : Algebra A C := ((algebraMap B C).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType A C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact h C

/-- For a Noetherian ring `R` the scheme `Spec R` is J-2 if and only if `R` is J-2. -/
@[stacks 07R4 "the affine case"]
theorem isJ2_Spec_iff (R : Type u) [CommRing R] [IsNoetherianRing R] :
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
      ⟨PUnit.{u + 1}, fun _ ↦ ⟨⊤, isAffineOpen_top _⟩, by simp,
        fun _ ↦ isJ2_of_ringEquiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv h⟩
    exact ((isJ2_tfae (Spec (.of R))).out 4 1).mp h4

end AlgebraicGeometry.Scheme
