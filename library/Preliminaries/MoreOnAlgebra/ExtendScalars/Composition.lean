/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/ExtendScalars/AlongARingIsomorphism.lean
StacksFrontier/Homology/ExtendScalars/CompositionAcrossUniverses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Composites of extension and restriction of scalars

Extension of scalars along `ρ : R →+* A` and then along `η : A →+* T` is extension along `η ∘ ρ`,
for rings in different universes. Along an isomorphism `e` of rings, extension of scalars is
restriction along `e⁻¹`; so the composite of a restriction and an extension of scalars does not
change when both ring maps are composed with `e`.

## Main definitions

* `ModuleCat.extendScalarsCompObjIso`: extension of scalars in two steps. Mathlib's
  `ModuleCat.extendScalarsComp` is the natural isomorphism for rings in one universe.
* `ModuleCat.extendScalarsIsoRestrictScalarsSymm`: extension of scalars along `e` is restriction
  along `e⁻¹`.
* `ModuleCat.restrictExtendScalarsCompIso`: `restrictScalars (ρ ∘ α) ⋙ extendScalars (ψ ∘ α) ≅
  restrictScalars ρ ⋙ extendScalars ψ`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u u₁ u₂ u₃ w

namespace ModuleCat

section

variable {R : Type u₁} {A : Type u₂} {T : Type (max u₂ u₃)}
  [CommRing R] [CommRing A] [CommRing T]

/-- Extension of scalars along `ρ : R →+* A` and then along `η : A →+* T` is extension of scalars
along `η ∘ ρ`. -/
def extendScalarsCompObjIso (ρ : R →+* A) (η : A →+* T) (M : ModuleCat.{w} R) :
    (extendScalars η).obj ((extendScalars ρ).obj M) ≅ (extendScalars (η.comp ρ)).obj M := by
  letI : Algebra R A := ρ.toAlgebra
  letI : Algebra A T := η.toAlgebra
  letI : Algebra R T := (η.comp ρ).toAlgebra
  have : IsScalarTower R A T := ⟨fun r a t ↦ by
    change η (ρ r * a) * t = η (ρ r) * (η a * t)
    rw [map_mul, mul_assoc]⟩
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R A T T M).toModuleIso

end

/-- `A` as an `R`-module along `φ`. An abbreviation, so that the instances of `restrictScalars`
apply. -/
abbrev _root_.CochainComplex.DerivedExtensionScalars.baseModule {R A : Type u} [CommRing R]
    [CommRing A] (φ : R →+* A) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars φ).obj (ModuleCat.of A A)

/-- Extension of scalars along `φ : R →+* A`, followed by restriction of scalars, is the tensor
product with `A` over `R`. -/
def extendRestrictIsoTensorLeft {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A) :
    extendScalars.{u, u, u} φ ⋙ restrictScalars φ ≅
      MonoidalCategory.tensorLeft (CochainComplex.DerivedExtensionScalars.baseModule φ) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

universe v

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Extension of scalars along an isomorphism of rings is restriction of scalars along its inverse,
for modules in a universe above that of the rings. -/
def extendScalarsIsoRestrictScalarsSymmLarge (e : R ≃+* S) :
    extendScalars.{u, u, max u v} e.toRingHom ≅ restrictScalars.{max u v} e.symm.toRingHom :=
  Adjunction.leftAdjointUniq (extendRestrictScalarsAdj.{v, u, u} e.toRingHom)
    (restrictScalarsEquivalenceOfRingEquiv e).symm.toAdjunction

/-- Extension of scalars along an isomorphism of rings is restriction of scalars along its inverse.
-/
def extendScalarsIsoRestrictScalarsSymm (e : R ≃+* S) :
    extendScalars.{u, u, u} e.toRingHom ≅ restrictScalars.{u} e.symm.toRingHom :=
  extendScalarsIsoRestrictScalarsSymmLarge.{u, u} e

/-- Restriction of scalars along an isomorphism of rings, followed by extension of scalars along it,
is the identity functor. -/
def restrictExtendScalarsSelfIso (e : R ≃+* S) :
    restrictScalars.{u} e.toRingHom ⋙ extendScalars.{u, u, u} e.toRingHom ≅
      𝟭 (ModuleCat.{u} S) :=
  Functor.isoWhiskerLeft _ (extendScalarsIsoRestrictScalarsSymm e) ≪≫
    (restrictScalarsEquivalenceOfRingEquiv.{u, u, u} e).unitIso.symm

variable {T A : Type u} [Ring T] [CommRing A]

/-- The composite of a restriction and an extension of scalars does not change when both ring maps
are composed with an isomorphism `α`. -/
def restrictExtendScalarsCompIso (ρ : S →+* T) (ψ : S →+* A) (α : R ≃+* S) :
    restrictScalars.{u} (ρ.comp α.toRingHom) ⋙ extendScalars.{u, u, u} (ψ.comp α.toRingHom) ≅
      restrictScalars.{u} ρ ⋙ extendScalars.{u, u, u} ψ :=
  Functor.isoWhiskerRight (restrictScalarsComp.{u} α.toRingHom ρ)
      (extendScalars.{u, u, u} (ψ.comp α.toRingHom)) ≪≫
    Functor.isoWhiskerLeft (restrictScalars.{u} ρ ⋙ restrictScalars.{u} α.toRingHom)
      (extendScalarsComp α.toRingHom ψ) ≪≫
    Functor.isoWhiskerLeft (restrictScalars.{u} ρ)
      (Functor.isoWhiskerRight (restrictExtendScalarsSelfIso α) (extendScalars.{u, u, u} ψ))

section Large

variable {R : Type u₁} {A : Type u₂} {B : Type u₃} [CommRing R] [CommRing A] [CommRing B]

/-- Extension of scalars along `f` and then along `g` is extension of scalars along `g ∘ f`, for
rings in independent universes. It is conjugate to `restrictScalarsComp`. -/
def extendScalarsCompLarge (f : R →+* A) (g : A →+* B) :
    extendScalars.{u₁, u₃, max v u₁ u₂ u₃} (g.comp f) ≅
      extendScalars.{u₁, u₂, max v u₁ u₂ u₃} f ⋙
        extendScalars.{u₂, u₃, max v u₁ u₂ u₃} g :=
  (conjugateIsoEquiv
    ((extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₁, u₂} f).comp
      (extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₂, u₃} g))
    (extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₁, u₃} (g.comp f))).symm
      (restrictScalarsComp f g).symm

/-- The isomorphism `extendScalarsCompLarge` is compatible with the units: the unit of the composite
adjunction is that of `g ∘ f`. On elements, `m` goes to `1 ⊗ (1 ⊗ m)`. -/
theorem unit_extendScalarsCompLarge (f : R →+* A) (g : A →+* B)
    (M : ModuleCat.{max v u₁ u₂ u₃} R) :
    (extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₁, u₃} (g.comp f)).unit.app M ≫
        (restrictScalars.{max v u₁ u₂ u₃} (g.comp f)).map
          ((extendScalarsCompLarge.{u₁, u₂, u₃, v} f g).hom.app M) =
      ((extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₁, u₂} f).comp
          (extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₂, u₃} g)).unit.app M ≫
        (restrictScalarsComp.{max v u₁ u₂ u₃} f g).inv.app
          ((extendScalars.{u₂, u₃, max v u₁ u₂ u₃} g).obj
            ((extendScalars.{u₁, u₂, max v u₁ u₂ u₃} f).obj M)) :=
  (unit_conjugateEquiv_symm
    ((extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₁, u₂} f).comp
      (extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₂, u₃} g))
    (extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₁, u₃} (g.comp f))
    (restrictScalarsComp.{max v u₁ u₂ u₃} f g).symm.hom M).symm

/-- The statement of `unit_extendScalarsCompLarge` with the unit of the composite adjunction written
as the two units. -/
theorem unit_extendScalarsCompLarge' (f : R →+* A) (g : A →+* B)
    (M : ModuleCat.{max v u₁ u₂ u₃} R) :
    (extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₁, u₂} f).unit.app M ≫
        (restrictScalars.{max v u₁ u₂ u₃} f).map
            ((extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₂, u₃} g).unit.app
              ((extendScalars.{u₁, u₂, max v u₁ u₂ u₃} f).obj M)) ≫
          (restrictScalarsComp.{max v u₁ u₂ u₃} f g).inv.app
            ((extendScalars.{u₂, u₃, max v u₁ u₂ u₃} g).obj
              ((extendScalars.{u₁, u₂, max v u₁ u₂ u₃} f).obj M)) =
      (extendRestrictScalarsAdj.{max v u₁ u₂ u₃, u₁, u₃} (g.comp f)).unit.app M ≫
        (restrictScalars.{max v u₁ u₂ u₃} (g.comp f)).map
          ((extendScalarsCompLarge.{u₁, u₂, u₃, v} f g).hom.app M) := by
  refine Eq.trans ?_ (unit_extendScalarsCompLarge.{u₁, u₂, u₃, v} f g M).symm
  rw [← Category.assoc]
  exact congrArg
    (fun (z : M ⟶ _) ↦ z ≫ (restrictScalarsComp.{max v u₁ u₂ u₃} f g).inv.app
      ((extendScalars.{u₂, u₃, max v u₁ u₂ u₃} g).obj
        ((extendScalars.{u₁, u₂, max v u₁ u₂ u₃} f).obj M)))
    (Adjunction.comp_unit_app _ _ M).symm

end Large

end ModuleCat
