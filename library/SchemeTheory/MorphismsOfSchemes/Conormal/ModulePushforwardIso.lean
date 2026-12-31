/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Conormal/IsoSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import SchemeTheory.MorphismsOfSchemes.ConormalOpenFactorizations.Basic
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf

/-!
# Modules under an isomorphism of ringed spaces

## Main definitions

* `RingedSpaceModuleAdjunction.modulePushforwardEquivalenceOfIso`: the direct image along an
  isomorphism is an equivalence.
* `RingedSpaceModuleAdjunction.modulePullbackIsoPushforwardInv`: the isomorphism `b^* ≅ (b⁻¹)_*`.

## Main results

* `RingedSpaceModuleAdjunction.isIso_structureSheafModuleHom_of_iso`: for an isomorphism `b : X ≅ Y`
  the map `𝒪_Y ⟶ b_* 𝒪_X` is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open AlgebraicGeometry AlgebraicGeometry.RingedSpace

universe u

namespace RingedSpaceModuleAdjunction

variable {X Y : RingedSpace.{u, u}}

/-- The direct image of modules preserves zero morphisms. -/
instance modulePushforward_preservesZeroMorphisms (f : X ⟶ Y) :
    (modulePushforward f).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- The direct image along an isomorphism `b` of ringed spaces is an equivalence, with inverse the
direct image along `b⁻¹`. -/
def modulePushforwardEquivalenceOfIso (b : X ≅ Y) :
    SheafOfModules.{u} (structureSheafRing X) ≌ SheafOfModules.{u} (structureSheafRing Y) :=
  .mk (modulePushforward b.hom) (modulePushforward b.inv)
    ((modulePushforwardId X).symm ≪≫ eqToIso (congrArg modulePushforward b.hom_inv_id.symm) ≪≫
      (modulePushforwardComp b.hom b.inv).symm)
    (modulePushforwardComp b.inv b.hom ≪≫
      eqToIso (congrArg modulePushforward b.inv_hom_id) ≪≫ modulePushforwardId Y)

/-- The functor of `modulePushforwardEquivalenceOfIso b` is the direct image along `b`. -/
@[simp]
theorem modulePushforwardEquivalenceOfIso_functor (b : X ≅ Y) :
    (modulePushforwardEquivalenceOfIso b).functor = modulePushforward b.hom :=
  rfl

/-- The inverse of `modulePushforwardEquivalenceOfIso b` is the direct image along `b⁻¹`. -/
@[simp]
theorem modulePushforwardEquivalenceOfIso_inverse (b : X ≅ Y) :
    (modulePushforwardEquivalenceOfIso b).inverse = modulePushforward b.inv :=
  rfl

/-- The direct image along an isomorphism of ringed spaces is an equivalence. -/
instance isEquivalence_modulePushforward_hom (b : X ≅ Y) :
    (modulePushforward b.hom).IsEquivalence :=
  (modulePushforwardEquivalenceOfIso b).isEquivalence_functor

/-- The direct image along the inverse of an isomorphism of ringed spaces is an equivalence. -/
instance isEquivalence_modulePushforward_inv (b : X ≅ Y) :
    (modulePushforward b.inv).IsEquivalence :=
  (modulePushforwardEquivalenceOfIso b).isEquivalence_inverse

/-- For an isomorphism `b` of ringed spaces, the isomorphism `b^* ≅ (b⁻¹)_*`. -/
def modulePullbackIsoPushforwardInv (b : X ≅ Y) :
    modulePullback b.hom ≅ modulePushforward b.inv :=
  (modulePullbackPushforwardAdjunction b.hom).leftAdjointUniq
    (modulePushforwardEquivalenceOfIso b).symm.toAdjunction

/-- The pullback along an isomorphism of ringed spaces is an equivalence. -/
instance isEquivalence_modulePullback_of_iso (b : X ≅ Y) :
    (modulePullback b.hom).IsEquivalence :=
  Functor.isEquivalence_of_iso (modulePullbackIsoPushforwardInv b).symm

/-- The pullback along an isomorphism of ringed spaces preserves zero morphisms. -/
instance modulePullback_preservesZeroMorphisms_of_iso (b : X ≅ Y) :
    (modulePullback b.hom).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso (modulePullbackIsoPushforwardInv b).symm

/-- The map `𝒪_Y ⟶ f_* 𝒪_X` is the unit `𝒪_Y ⟶ f_* f^* 𝒪_Y` followed by the direct image of `f^* 𝒪_Y
⟶ 𝒪_X`. -/
theorem structureSheafModuleHom_eq_unit_comp (f : X ⟶ Y) :
    structureSheafModuleHom f =
      (modulePullbackPushforwardAdjunction f).unit.app
          (SheafOfModules.unit (structureSheafRing Y)) ≫
        (modulePushforward f).map (modulePullbackUnitToUnit f) :=
  (homEquiv_modulePullbackUnitToUnit f).symm.trans (Adjunction.homEquiv_unit ..)

/-- For an isomorphism `b : X ≅ Y` the map `𝒪_Y ⟶ b_* 𝒪_X` is an isomorphism. -/
instance isIso_structureSheafModuleHom_of_iso (b : X ≅ Y) :
    IsIso (structureSheafModuleHom b.hom) := by
  rw [structureSheafModuleHom_eq_unit_comp]
  infer_instance

end RingedSpaceModuleAdjunction
