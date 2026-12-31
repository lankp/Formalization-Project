/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModulePullbackPseudofunctor/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp

/-!
# Pushforward and pullback of sheaves of modules along an isomorphism

Let `a : Z ⟶ W` be a morphism and `b : W ⟶ X` an isomorphism of ringed spaces.

## Main definitions

* `DCAG.RingedSpace.modulePushforwardEquivalence`, `DCAG.RingedSpace.modulePullbackEquivalence`:
  `b_*` and `b^*` are equivalences.
* `DCAG.RingedSpace.pullbackPushforwardObjIso`: `b^*(b_* N) ≅ N`.
* `DCAG.ClosedImmersion.idealSheafPushforwardIso`: `ℐ_{a ≫ b} ≅ b_* ℐ_a` for the ideal sheaves.
* `DCAG.ClosedImmersion.pullbackIdealSheafIso`: `(a ≫ b)^* ℐ_{a ≫ b} ≅ a^* ℐ_a`.

## References

* [Stacks Project, Tag 0096](https://stacks.math.columbia.edu/tag/0096)
* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open TopologicalSpace

universe u

namespace DCAG.RingedSpace

variable {Z W X : RingedSpace.{u, u}} (a : Z ⟶ W) (b : W ⟶ X)

/-- The pushforward `b_*` along an isomorphism of ringed spaces is an equivalence. -/
noncomputable def modulePushforwardEquivalence [IsIso b] :
    SheafOfModules.{u} (structureSheafRing W) ≌ SheafOfModules.{u} (structureSheafRing X) :=
  CategoryTheory.Equivalence.mk (modulePushforward b) (modulePushforward (inv b))
    (modulePushforwardComp b (inv b) ≪≫ eqToIso (congrArg modulePushforward (IsIso.hom_inv_id b)) ≪≫
      modulePushforwardId W).symm
    (modulePushforwardComp (inv b) b ≪≫ eqToIso (congrArg modulePushforward (IsIso.inv_hom_id b)) ≪≫
      modulePushforwardId X)

/-- The pushforward `b_*` along an isomorphism of ringed spaces is an equivalence. -/
instance isEquivalence_modulePushforward [IsIso b] : (modulePushforward b).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (show (modulePushforwardEquivalence b).functor ≅ modulePushforward b from Iso.refl _)

/-- The pullback `b^*` along an isomorphism of ringed spaces is an equivalence. -/
noncomputable def modulePullbackEquivalence [IsIso b] :
    SheafOfModules.{u} (structureSheafRing X) ≌ SheafOfModules.{u} (structureSheafRing W) :=
  CategoryTheory.Equivalence.mk (modulePullback b) (modulePullback (inv b))
    ((modulePullbackId X).symm ≪≫ modulePullbackCongr (IsIso.inv_hom_id b).symm ≪≫
      modulePullbackComp (inv b) b)
    ((modulePullbackComp b (inv b)).symm ≪≫ modulePullbackCongr (IsIso.hom_inv_id b) ≪≫
      modulePullbackId W)

/-- The pullback `b^*` along an isomorphism of ringed spaces is an equivalence. -/
instance isEquivalence_modulePullback [IsIso b] : (modulePullback b).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (show (modulePullbackEquivalence b).functor ≅ modulePullback b from Iso.refl _)

/-- The isomorphism `b^*(b_* N) ≅ N` for an isomorphism of ringed spaces `b`. -/
noncomputable def pullbackPushforwardObjIso [IsIso b]
    (N : SheafOfModules.{u} (structureSheafRing W)) :
    (modulePullback b).obj ((modulePushforward b).obj N) ≅ N :=
  asIso ((modulePullbackPushforwardAdjunction b).counit.app N)

/-- For an isomorphism of ringed spaces `b : W ⟶ X`, the morphism `𝒪_X ⟶ b_* 𝒪_W` is an isomorphism.
-/
instance isIso_unitToPushforwardObjUnit [IsIso b] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom b)) := by
  let _ : (SheafOfModules.pushforward (structureSheafHom b)).IsRightAdjoint :=
    modulePushforward_isRightAdjoint b
  let _ : (Opens.map b.hom.base).Final := CategoryTheory.final_of_representablyFlat _
  let _ : (SheafOfModules.pullback (structureSheafHom b)).IsEquivalence :=
    isEquivalence_modulePullback b
  rw [← SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (structureSheafHom b), Adjunction.homEquiv_unit]
  infer_instance

end DCAG.RingedSpace

namespace AlgebraicGeometry.Scheme.Hom

/-- An isomorphism of schemes is an isomorphism of ringed spaces. -/
instance isIso_toShHom {P Q : Scheme.{u}} (f : P ⟶ Q) [IsIso f] : IsIso f.toLRSHom.toShHom :=
  ⟨(inv f).toLRSHom.toShHom, by
    rw [show f.toLRSHom.toShHom ≫ (inv f).toLRSHom.toShHom =
      (f ≫ inv f).toLRSHom.toShHom from rfl, IsIso.hom_inv_id]; rfl, by
    rw [show (inv f).toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      (inv f ≫ f).toLRSHom.toShHom from rfl, IsIso.inv_hom_id]; rfl⟩

end AlgebraicGeometry.Scheme.Hom

namespace DCAG.ClosedImmersion

open DCAG.RingedSpace

variable {Z W X : RingedSpace.{u, u}} (a : Z ⟶ W) (b : W ⟶ X)

/-- The isomorphism `ℐ_{a ≫ b} ≅ b_* ℐ_a` of ideal sheaves for an isomorphism of ringed spaces `b`.
-/
noncomputable def idealSheafPushforwardIso [IsIso b] :
    idealSheaf (a ≫ b) ≅ (modulePushforward b).obj (idealSheaf a) :=
  letI : (modulePushforward b).IsEquivalence := isEquivalence_modulePushforward b
  kernelIsIsoComp (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom b))
      ((modulePushforward b).map
        (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom a))) ≪≫
    (PreservesKernel.iso (modulePushforward b)
      (SheafOfModules.unitToPushforwardObjUnit (structureSheafHom a))).symm

/-- The isomorphism `(a ≫ b)^* ℐ_{a ≫ b} ≅ a^* ℐ_a` for an isomorphism of ringed spaces `b`. -/
noncomputable def pullbackIdealSheafIsoComp [IsIso b] :
    (modulePullback (a ≫ b)).obj (idealSheaf (a ≫ b)) ≅
      (modulePullback a).obj (idealSheaf a) :=
  (modulePullback (a ≫ b)).mapIso (idealSheafPushforwardIso a b) ≪≫
    (modulePullbackComp a b).app ((modulePushforward b).obj (idealSheaf a)) ≪≫
    (modulePullback a).mapIso (pullbackPushforwardObjIso b (idealSheaf a))

/-- The isomorphism `c^* ℐ_c ≅ a^* ℐ_a` for `c = a ≫ b` with an isomorphism of ringed spaces `b`. -/
noncomputable def pullbackIdealSheafIso [IsIso b] (c : Z ⟶ X) (hc : a ≫ b = c) :
    (modulePullback c).obj (idealSheaf c) ≅ (modulePullback a).obj (idealSheaf a) := by
  subst hc
  exact pullbackIdealSheafIsoComp a b

end DCAG.ClosedImmersion
