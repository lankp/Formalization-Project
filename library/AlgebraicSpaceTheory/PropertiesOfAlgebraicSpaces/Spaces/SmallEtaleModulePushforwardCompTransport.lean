/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePushforwardCompTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardAssoc

/-!
# The direct image of modules along a composition

## Main definitions

* `CategoryTheory.Functor.compIsoCongr`: an isomorphism `p ⋙ q ≅ pq`, transported along equalities
  of functors.

## Main results

* `CategoryTheory.Functor.compIsoCongr_eq`: the definition of `compIsoCongr`.
* `AlgebraicGeometry.Space.modulePushforwardCompIso_eq_compIsoCongr`: the isomorphism
  `modulePushforwardCompIso` is that for the morphisms of ringed topoi, transported along
  equalities.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace CategoryTheory.Functor

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {A₀ : Type u₀} {A₁ : Type u₁} {A₂ : Type u₂} {A₃ : Type u₃}
  [Category.{v₀} A₀] [Category.{v₁} A₁] [Category.{v₂} A₂] [Category.{v₃} A₃]

/-- An isomorphism `p ⋙ q ≅ pq`, transported along equalities of functors. -/
def compIsoCongr {p p' : A₀ ⥤ A₁} {q q' : A₁ ⥤ A₂} {pq pq' : A₀ ⥤ A₂} (hp : p = p')
    (hq : q = q') (hpq : pq = pq') (P : p ⋙ q ≅ pq) : p' ⋙ q' ≅ pq' :=
  eqToIso (congrArg₂ (fun (a : A₀ ⥤ A₁) (b : A₁ ⥤ A₂) ↦ a ⋙ b) hp.symm hq.symm) ≪≫ P ≪≫
    eqToIso hpq

/-- The definition of `compIsoCongr`. -/
theorem compIsoCongr_eq {p p' : A₀ ⥤ A₁} {q q' : A₁ ⥤ A₂} {pq pq' : A₀ ⥤ A₂} (hp : p = p')
    (hq : q = q') (hpq : pq = pq') (P : p ⋙ q ≅ pq) :
    compIsoCongr hp hq hpq P =
      eqToIso (congrArg₂ (fun (a : A₀ ⥤ A₁) (b : A₁ ⥤ A₂) ↦ a ⋙ b) hp.symm hq.symm) ≪≫ P ≪≫
        eqToIso hpq :=
  rfl

end CategoryTheory.Functor

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphism `modulePushforwardCompIso` is that for the morphisms of ringed topoi,
transported along equalities. -/
theorem modulePushforwardCompIso_eq_compIsoCongr (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePushforwardCompIso B S hS f g =
      Functor.compIsoCongr (pushforwardModules_eq_modulePushforward B S hS f)
        (pushforwardModules_eq_modulePushforward B S hS g)
        (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))
        (pushforwardModulesCompAt B S hS f g) :=
  congrArg (fun t ↦ eqToIso (modulePushforward_comp_eq B S hS f g) ≪≫ t)
    (Iso.trans_assoc
      (RingedToposHom.pushforwardModulesCompIso (smallEtaleRingedToposHom B S hS f)
        (smallEtaleRingedToposHom B S hS g)).symm
      (pushforwardModulesCompTransport B S hS f g)
      (eqToIso (pushforwardModules_eq_modulePushforward B S hS (f ≫ g)))).symm

end AlgebraicGeometry.Space

end
