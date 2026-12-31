/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormalFibres/RingMapProperty/QuasiFiniteFormalFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Field.ULift
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.BaseFieldExtension

/-!
# Properties of ring maps, and rings whose formal fibres have one

A property of ring maps is a predicate that respects isomorphisms of the source and of the target.
For such a property `P`, a Noetherian ring is a `P`-ring if `P` holds for all formal fibres of its
local rings.

## Main definitions

* `RingMapProperty`: a property of homomorphisms of commutative rings.
* `RingMapProperty.Holds`: the property for a map of rings in arbitrary universes.
* `RingMapProperty.geometricallyRegular`: geometric regularity as such a property.
* `FormalFibersHave`, `IsPRing`: the formal fibres of a local ring have `P`; `P`-rings.
* `FormalFibersHaveAt`, `IsPRingAt`: the same for a property in a larger universe.

## Main results

* `RingMapProperty.holds_congr`: `P` holds for a map if and only if it holds for an isomorphic one.
* `RingMapProperty.geometricallyRegular_holds_iff`: geometric regularity does not depend on the
  universe.
* `isPRingAt_iff_isPRing`: the two forms of a `P`-ring agree in one universe.
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w x a b c d

/-- An isomorphism-invariant property of homomorphisms of commutative rings, with independent
universes for the source and target. -/
structure RingMapProperty where
  /-- The predicate on ring homomorphisms. -/
  property : ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B], (A →+* B) → Prop
  /-- The predicate is invariant under isomorphisms of the target and of the source. -/
  respectsIso :
    (∀ {A : Type u} {B C : Type v} [CommRing A] [CommRing B] [CommRing C]
      (f : A →+* B) (e : B ≃+* C), property f → property (e.toRingHom.comp f)) ∧
    (∀ {A B : Type u} {C : Type v} [CommRing A] [CommRing B] [CommRing C]
      (f : B →+* C) (e : A ≃+* B), property f → property (f.comp e.toRingHom))

namespace RingMapProperty

/-- A `RingMapProperty` coerces to its underlying predicate on ring homomorphisms. -/
instance : CoeFun (RingMapProperty.{u, v}) fun _ ↦
    ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B], (A →+* B) → Prop :=
  ⟨RingMapProperty.property⟩

/-- The property `P` for a map whose rings lie in smaller universes: `P` holds for the map of the
rings lifted to the universes of `P`. -/
def Holds (P : RingMapProperty.{max u v w, max u v w x})
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  P (RingHom.ulift.{max u v w, max u v w x} f)

private lemma Holds.of_equiv
    {P : RingMapProperty.{max a b c d w, max a b c d w x}}
    {A : Type a} {B : Type b} {C : Type c} {D : Type d}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {f : A →+* B} {g : C →+* D} (e : A ≃+* C) (E : B ≃+* D)
    (h : ∀ z, E (f z) = g (e z)) (hf : P.Holds.{a, b, max c d w, x} f) :
    P.Holds.{c, d, max a b w, x} g := by
  have hh := P.respectsIso.2 _ ((ULift.ringEquiv.trans (e.symm.trans ULift.ringEquiv.symm) :
      ULift.{max a b c d w} C ≃+* ULift.{max a b c d w} A))
    (P.respectsIso.1 _ (ULift.ringEquiv.trans (E.trans ULift.ringEquiv.symm) :
      ULift.{max a b c d w x} B ≃+* ULift.{max a b c d w x} D) hf)
  refine (congrArg (fun g : ULift.{max a b c d w} C →+* ULift.{max a b c d w x} D ↦ P g)
    (RingHom.ext fun z ↦ ULift.ext ?_)).mp hh
  exact (h (e.symm z.down)).trans (congrArg g (e.apply_symm_apply _))

/-- A property holds for a ring map if and only if it holds for an isomorphic one, whose rings may
lie in other universes. -/
lemma holds_congr
    (P : RingMapProperty.{max a b c d w, max a b c d w x})
    {A : Type a} {B : Type b} {C : Type c} {D : Type d}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {f : A →+* B} {g : C →+* D} (e : A ≃+* C) (E : B ≃+* D) (h : ∀ z, E (f z) = g (e z)) :
    P.Holds.{a, b, max c d w, x} f ↔ P.Holds.{c, d, max a b w, x} g :=
  ⟨.of_equiv.{w, x, a, b, c, d} e E h, .of_equiv.{w, x, c, d, a, b} e.symm E.symm fun z ↦ by
    rw [RingEquiv.symm_apply_eq, h, RingEquiv.apply_symm_apply]⟩

/-- For a map whose rings lie in the universes of the property, `Holds` is the property. -/
lemma holds_iff (P : RingMapProperty.{u, u}) {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) : P.Holds.{u, u, 0, 0} f ↔ P f :=
  ⟨fun h ↦ P.respectsIso.2 _ ULift.ringEquiv.symm (P.respectsIso.1 _ ULift.ringEquiv h),
    fun h ↦ P.respectsIso.1 _ (ULift.ringEquiv.symm : B ≃+* ULift.{u} B)
      (P.respectsIso.2 f ULift.ringEquiv h)⟩

/-- The property holds for the inclusion of the right factor of `A ⊗[R] B` if and only if it holds
for the structure map of `B ⊗[R] A` over `B`. -/
lemma holds_includeRight_iff
    (P : RingMapProperty.{max b c w, max b c w x})
    (R : Type a) (A : Type b) (B : Type c) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :
    P.Holds.{c, max b c, w, x}
        (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)).toRingHom ↔
      P.Holds.{c, max b c, w, x} (algebraMap B (B ⊗[R] A)) :=
  P.holds_congr.{w, x, c, max b c, c, max b c} (RingEquiv.refl _)
    (Algebra.TensorProduct.comm R A B).toRingEquiv fun _ ↦ rfl

end RingMapProperty

/-! ### Geometric regularity -/

private lemma isGeometricallyRegular_of_ringEquiv
    {k : Type a} {A : Type b} {l : Type c} {B : Type d} [Field k] [Field l] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra l B] (e : k ≃+* l) (f : A ≃+* B)
    (h : ∀ z, f (algebraMap k A z) = algebraMap l B (e z))
    (_ : Algebra.IsGeometricallyRegular k A) : Algebra.IsGeometricallyRegular l B := by
  refine ⟨fun K _ _ _ ↦ ?_⟩
  let : Algebra k K := ((algebraMap l K).comp e.toRingHom).toAlgebra
  let : Algebra l k := e.symm.toRingHom.toAlgebra
  have : IsScalarTower l k K := .of_algebraMap_eq fun z ↦
    congrArg (algebraMap l K) (e.apply_symm_apply z).symm
  have : Algebra.EssFiniteType k K := .of_comp l k K
  have := Algebra.isRegularRing_tensorProduct_of_isGeometricallyRegular k A K
  obtain ⟨E, -⟩ := DCAG.FormalFibres.exists_tensorProduct_ringEquiv e (RingEquiv.refl K) f
    (fun _ ↦ rfl) h
  exact IsRegularRing.of_ringEquiv E

namespace RingMapProperty

/-- Geometric regularity as a property of ring maps: a map `f : R → A` has it if `A` is
geometrically regular over `k` for every field `k` isomorphic to `R`. -/
def geometricallyRegular : RingMapProperty.{u, v} where
  property := fun {R A} _ _ f ↦
    ∀ (k : Type u) [Field k] (e : k ≃+* R),
      @Algebra.IsGeometricallyRegular k A _ _ (f.comp e.toRingHom).toAlgebra
  respectsIso := by
    refine ⟨fun f e h k _ ek ↦ ?_, fun _ e h k _ ek ↦ h k (ek.trans e)⟩
    let := (f.comp ek.toRingHom).toAlgebra
    let := ((e.toRingHom.comp f).comp ek.toRingHom).toAlgebra
    exact isGeometricallyRegular_of_ringEquiv (RingEquiv.refl k) e (fun _ ↦ rfl) (h k ek)

/-- A map out of a field has the property `geometricallyRegular` if and only if its target is
geometrically regular over the field. -/
theorem geometricallyRegular_iff
    {k : Type u} {A : Type v} [Field k] [CommRing A] (f : k →+* A) :
    RingMapProperty.geometricallyRegular f ↔
      @Algebra.IsGeometricallyRegular k A _ _ f.toAlgebra :=
  ⟨fun h ↦ h k (RingEquiv.refl k), fun h _ _ e ↦
    let := f.toAlgebra
    let := (f.comp e.toRingHom).toAlgebra
    isGeometricallyRegular_of_ringEquiv e.symm (RingEquiv.refl A)
      (fun z ↦ congrArg f (e.apply_symm_apply z).symm) h⟩

/-- Geometric regularity does not depend on the universe in which it is tested. -/
theorem geometricallyRegular_holds_iff
    {k : Type u} {A : Type v} [Field k] [CommRing A] (f : k →+* A) :
    RingMapProperty.geometricallyRegular.Holds.{u, v, w, x} f ↔
      @Algebra.IsGeometricallyRegular k A _ _ f.toAlgebra := by
  rw [RingMapProperty.Holds, RingMapProperty.geometricallyRegular_iff]
  let := f.toAlgebra
  let := (RingHom.ulift.{max u v w, max u v w x} f).toAlgebra
  exact ⟨isGeometricallyRegular_of_ringEquiv ULift.ringEquiv ULift.ringEquiv fun _ ↦ rfl,
    isGeometricallyRegular_of_ringEquiv ULift.ringEquiv.symm ULift.ringEquiv.symm fun _ ↦ rfl⟩

end RingMapProperty

/-! ### Rings whose formal fibres have a property -/

/-- The formal fibres of the local ring `A` have the property `P`, which may live in a larger
universe. -/
def FormalFibersHaveAt (P : RingMapProperty.{max u w, max u w x}) (A : Type u)
    [CommRing A] [IsLocalRing A] : Prop :=
  ∀ q : PrimeSpectrum A,
    P.Holds (Algebra.TensorProduct.includeRight (R := A)
      (A := AdicCompletion (maximalIdeal A) A) (B := q.asIdeal.ResidueField)).toRingHom

/-- `R` is a `P`-ring, for a property `P` that may live in a larger universe. -/
def IsPRingAt (P : RingMapProperty.{max u w, max u w x}) (R : Type u)
    [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ p : PrimeSpectrum R, FormalFibersHaveAt P (Localization.AtPrime p.asIdeal)

/-- Every fibre of the completion map of the local ring `A` has the property `P`. -/
def FormalFibersHave (P : RingMapProperty.{u, u}) (A : Type u)
    [CommRing A] [IsLocalRing A] : Prop :=
  ∀ q : PrimeSpectrum A,
    P (Algebra.TensorProduct.includeRight (R := A)
      (A := AdicCompletion (maximalIdeal A) A) (B := q.asIdeal.ResidueField)).toRingHom

/-- The formal fibres of `A` have `P` if and only if `P` holds for each of them. -/
@[simp]
theorem formalFibersHave_iff (P : RingMapProperty.{u, u}) (A : Type u)
    [CommRing A] [IsLocalRing A] :
    FormalFibersHave P A ↔ ∀ q : PrimeSpectrum A,
      P (Algebra.TensorProduct.includeRight (R := A)
        (A := AdicCompletion (maximalIdeal A) A) (B := q.asIdeal.ResidueField)).toRingHom :=
  Iff.rfl

/-- A `P`-ring is a Noetherian ring such that the formal fibres of its local rings have `P`. -/
def IsPRing (P : RingMapProperty.{u, u}) (R : Type u) [CommRing R] : Prop :=
  IsNoetherianRing R ∧
    ∀ p : PrimeSpectrum R, FormalFibersHave P (Localization.AtPrime p.asIdeal)

/-- `R` is a `P`-ring if and only if it is Noetherian and the formal fibres of its local rings
have `P`. -/
@[simp]
theorem isPRing_iff (P : RingMapProperty.{u, u}) (R : Type u) [CommRing R] :
    IsPRing P R ↔ IsNoetherianRing R ∧
      ∀ p : PrimeSpectrum R, FormalFibersHave P (Localization.AtPrime p.asIdeal) :=
  Iff.rfl

/-- For a property in the universe of the ring the two forms of a `P`-ring agree. -/
theorem isPRingAt_iff_isPRing (P : RingMapProperty.{u, u}) (R : Type u) [CommRing R] :
    IsPRingAt.{u, 0, 0} P R ↔ IsPRing P R :=
  and_congr_right' <| forall_congr' fun _ ↦ forall_congr' fun _ ↦ P.holds_iff _
