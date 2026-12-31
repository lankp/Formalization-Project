/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/Excellent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.MoreOnAlgebra.Excellent.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# Excellent schemes

## Main definitions

* `AlgebraicGeometry.IsQuasiExcellentScheme`, `AlgebraicGeometry.IsExcellentScheme`: schemes with
  affine neighbourhoods whose rings are quasi-excellent, or excellent.

## Main results

* `AlgebraicGeometry.isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType`: both
  properties pass to schemes locally of finite type.
* `AlgebraicGeometry.isExcellentScheme_of_locallyOfFiniteType_over_field`: a scheme locally of
  finite type over a field is excellent.

## References

* [Stacks Project, Tag 0HA7](https://stacks.math.columbia.edu/tag/0HA7)
* [Stacks Project, Tag 0HAC](https://stacks.math.columbia.edu/tag/0HAC)
* [Stacks Project, Tag 0HAD](https://stacks.math.columbia.edu/tag/0HAD)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A scheme is quasi-excellent if every point has an affine open neighbourhood whose ring of
functions is quasi-excellent ([Stacks, Tag 0HA7]). -/
@[stacks 0HA7 "quasi-excellent"]
def IsQuasiExcellentScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ IsQuasiExcellent Γ(X, U.1)

/-- A scheme is excellent if every point has an affine open neighbourhood whose ring of functions is
excellent ([Stacks, Tag 0HA7]). -/
@[stacks 0HA7 "excellent"]
def IsExcellentScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ IsExcellent Γ(X, U.1)

/-- Let `P` be a property of rings that passes to algebras of finite type, and `X ⟶ S` locally of
finite type. If every point of `S` has an affine open neighbourhood with `P`, then so has every
point of `X`. -/
private theorem exists_affineOpen_of_locallyOfFiniteType
    (P : ∀ (R : Type u) [CommRing R], Prop)
    (hP : ∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S],
      P R → P S)
    {X S : Scheme.{u}} (f : X ⟶ S) [hf : LocallyOfFiniteType f]
    (hS : ∀ s : S, ∃ U : S.affineOpens, s ∈ U.1 ∧ P Γ(S, U.1)) :
    ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧ P Γ(X, V.1) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hS (f.base x)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ f ⁻¹ᵁ (U.1 : S.Opens) from hxU) (f ⁻¹ᵁ (U.1 : S.Opens)).isOpen
  let _ : Algebra Γ(S, U.1) Γ(X, V) := (f.appLE U.1 V hVU).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, U.1) Γ(X, V) :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f hf U ⟨V, hV⟩ hVU
  exact ⟨⟨V, hV⟩, hxV, hP _ _ hU⟩

/-- A scheme locally of finite type over a quasi-excellent scheme is quasi-excellent, and over an
excellent scheme it is excellent ([Stacks, Tag 0HAC]). -/
@[stacks 0HAC]
theorem isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType {X S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFiniteType f] :
    (IsQuasiExcellentScheme S → IsQuasiExcellentScheme X) ∧
      (IsExcellentScheme S → IsExcellentScheme X) := by
  have : ∀ (R T : Type u) [CommRing R] [CommRing T] [Algebra R T] [Algebra.FiniteType R T],
      Algebra.EssFiniteType R T := fun R T _ _ _ _ ↦ Algebra.EssFiniteType.of_finiteType R T
  exact ⟨exists_affineOpen_of_locallyOfFiniteType (fun R _ ↦ IsQuasiExcellent R)
      (fun _ _ _ _ _ _ ↦ isQuasiExcellent_and_isExcellent_of_essFiniteType.1) f,
    exists_affineOpen_of_locallyOfFiniteType (fun R _ ↦ IsExcellent R)
      (fun _ _ _ _ _ _ ↦ isQuasiExcellent_and_isExcellent_of_essFiniteType.2) f⟩

/-- The spectrum of an excellent ring is an excellent scheme. -/
theorem isExcellentScheme_spec (A : Type u) [CommRing A] (hA : IsExcellent A) :
    IsExcellentScheme (Spec (.of A)) := by
  intro x
  refine ⟨⟨⊤, isAffineOpen_top (Spec (.of A))⟩, by simp, ?_⟩
  let φ : A →+* Γ(Spec (.of A), ⊤) := (Scheme.ΓSpecIso (.of A)).inv.hom
  let _ : Algebra A Γ(Spec (.of A), ⊤) := φ.toAlgebra
  have : Algebra.FiniteType A Γ(Spec (.of A), ⊤) :=
    RingHom.FiniteType.of_surjective φ
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.surjective
  exact (isQuasiExcellent_and_isExcellent_of_essFiniteType
    (R := A) (S := Γ(Spec (.of A), ⊤))).2 hA

/-- A scheme locally of finite type over an excellent ring is excellent. -/
theorem isExcellentScheme_of_locallyOfFiniteType_over_spec (A : Type u) [CommRing A]
    (hA : IsExcellent A) {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType f] :
    IsExcellentScheme X :=
  (isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType f).2
    (isExcellentScheme_spec A hA)

/-- A scheme locally of finite type over a field is excellent ([Stacks, Tag 0HAD]). -/
@[stacks 0HAD "clause (1): over a field"]
theorem isExcellentScheme_of_locallyOfFiniteType_over_field (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    IsExcellentScheme X :=
  isExcellentScheme_of_locallyOfFiniteType_over_spec k
    ((isExcellent_of_standard_classes_and_finiteType.{u, u}).1 k) f

end AlgebraicGeometry
