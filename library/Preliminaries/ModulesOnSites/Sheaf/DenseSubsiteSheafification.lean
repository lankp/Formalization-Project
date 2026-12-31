/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteTensor
public import Preliminaries.Tags.StacksAttribute

/-!
# Sheafification of modules commutes with restriction to a dense subsite

## References

* [Stacks Project, Tag 03DG](https://stacks.math.columbia.edu/tag/03DG)
-/

@[expose] public section

open CategoryTheory Limits

universe w t v₁ u₁ v₂ u₂

namespace DCAG.SheafOfModules.PushforwardSheafification

section Bridge

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {Rs : Sheaf J RingCat.{t}} (α : R₀ ⟶ Rs.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The bijection of the adjunction of sheafification is `sheafificationHomEquiv`. -/
theorem sheafificationAdjunction_homEquiv_eq (P : PresheafOfModules.{w} R₀)
    (T : SheafOfModules.{w} Rs) :
    (PresheafOfModules.sheafificationAdjunction.{w} α).homEquiv P T =
      PresheafOfModules.sheafificationHomEquiv α :=
  Equiv.ext fun f ↦ PresheafOfModules.sheafificationAdjunction_homEquiv_apply α f

end Bridge

section Naturality

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D} (G : C ⥤ D)
  [G.IsContinuous J K] (R : Sheaf K RingCat.{t})
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [G.IsCocontinuous J K]

omit [G.IsCocontinuous J K] in
/-- The restriction of the unit of sheafification is natural. -/
theorem pushforwardUnit_naturality {P Q : PresheafOfModules.{w} R.obj} (f : P ⟶ Q) :
    (presheafPushforwardFunctor.{w} J G R).map f ≫ pushforwardUnit.{w} J G R Q =
      pushforwardUnit.{w} J G R P ≫
        (_root_.SheafOfModules.forget (pushforwardRingSheaf J G R) ⋙
            PresheafOfModules.restrictScalars (𝟙 (pushforwardRingSheaf J G R).obj)).map
          ((sheafPushforwardFunctor.{w} J G R).map
            ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).map f)) :=
  ((presheafPushforwardFunctor.{w} J G R).map_comp _ _).symm.trans
    ((congrArg (presheafPushforwardFunctor.{w} J G R).map
        ((PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R.obj)).unit.naturality f)).trans
      ((presheafPushforwardFunctor.{w} J G R).map_comp _ _))

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [G.IsCocontinuous J K] in
/-- `pushforwardSheafifyHom` in terms of the adjunction. -/
theorem pushforwardSheafifyHom_eq (P : PresheafOfModules.{w} R.obj) :
    pushforwardSheafifyHom.{w} J G R P =
      ((PresheafOfModules.sheafificationAdjunction.{w}
          (𝟙 (pushforwardRingSheaf J G R).obj)).homEquiv
        ((presheafPushforwardFunctor.{w} J G R).obj P)
        ((sheafPushforwardFunctor.{w} J G R).obj
          ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P))).symm
      (pushforwardUnit.{w} J G R P) := by
  exact congrArg (fun e ↦ (Equiv.symm e) (pushforwardUnit.{w} J G R P))
    (sheafificationAdjunction_homEquiv_eq ..).symm

omit [G.IsCocontinuous J K] in
/-- `pushforwardSheafifyHom` is natural. -/
theorem pushforwardSheafifyHom_naturality {P Q : PresheafOfModules.{w} R.obj} (f : P ⟶ Q) :
    (PresheafOfModules.sheafification.{w} (𝟙 (pushforwardRingSheaf J G R).obj)).map
        ((presheafPushforwardFunctor.{w} J G R).map f) ≫ pushforwardSheafifyHom.{w} J G R Q =
      pushforwardSheafifyHom.{w} J G R P ≫ (sheafPushforwardFunctor.{w} J G R).map
        ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).map f) := by
  rw [pushforwardSheafifyHom_eq, pushforwardSheafifyHom_eq]
  exact ((PresheafOfModules.sheafificationAdjunction.{w}
        (𝟙 (pushforwardRingSheaf J G R).obj)).homEquiv_naturality_left_symm
      (Y := (sheafPushforwardFunctor.{w} J G R).obj
        ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj Q))
      ((presheafPushforwardFunctor.{w} J G R).map f)
      (pushforwardUnit.{w} J G R Q)).symm.trans
    ((congrArg ((PresheafOfModules.sheafificationAdjunction.{w}
            (𝟙 (pushforwardRingSheaf J G R).obj)).homEquiv
          ((presheafPushforwardFunctor.{w} J G R).obj P)
          ((sheafPushforwardFunctor.{w} J G R).obj
            ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj Q))).symm
        (pushforwardUnit_naturality.{w} J G R f)).trans
      ((PresheafOfModules.sheafificationAdjunction.{w}
          (𝟙 (pushforwardRingSheaf J G R).obj)).homEquiv_naturality_right_symm
        (X := (presheafPushforwardFunctor.{w} J G R).obj P)
        (Y := (sheafPushforwardFunctor.{w} J G R).obj
          ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P))
        (Y' := (sheafPushforwardFunctor.{w} J G R).obj
          ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj Q))
        (pushforwardUnit.{w} J G R P)
        ((sheafPushforwardFunctor.{w} J G R).map
          ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).map f))))

/-- Sheafification of presheaves of modules commutes with restriction along a continuous and
cocontinuous functor. -/
noncomputable def pushforwardSheafifyNatIso :
    presheafPushforwardFunctor.{w} J G R ⋙
        PresheafOfModules.sheafification.{w} (𝟙 (pushforwardRingSheaf J G R).obj) ≅
      PresheafOfModules.sheafification.{w} (𝟙 R.obj) ⋙ sheafPushforwardFunctor.{w} J G R :=
  NatIso.ofComponents (fun P ↦ pushforwardSheafifyIso.{w} J G R P)
    (fun f ↦ pushforwardSheafifyHom_naturality.{w} J G R f)

end Naturality

end DCAG.SheafOfModules.PushforwardSheafification

namespace DCAG.DenseSubsiteModules

open DCAG.SheafOfModules.PushforwardSheafification

section DenseSubsite

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (J : GrothendieckTopology C) (K : GrothendieckTopology C')
  (v : C ⥤ C') [v.IsDenseSubsite J K]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The restriction of a sheaf of commutative rings to a dense subsite. -/
noncomputable abbrev commRingRestriction (O : Sheaf K CommRingCat.{w}) :
    Sheaf J CommRingCat.{w} :=
  (v.sheafPushforwardContinuous CommRingCat.{w} J K).obj O

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The restriction of presheaves of modules to a dense subsite. -/
noncomputable def presheafCommRingRestrict (O : Sheaf K CommRingCat.{w}) :
    PresheafOfModules.{w} (DCAG.commRingSheafToRingSheaf O).obj ⥤
      PresheafOfModules.{w} (DCAG.commRingSheafToRingSheaf (commRingRestriction J K v O)).obj :=
  presheafRestrict v O.obj

/-- Sheafification of presheaves of modules commutes with restriction to a dense subsite. -/
noncomputable def commRingRestrictionSheafification (O : Sheaf K CommRingCat.{w}) :
    presheafCommRingRestrict J K v O ⋙
        PresheafOfModules.sheafification.{w}
          (R := DCAG.commRingSheafToRingSheaf (commRingRestriction J K v O))
          (𝟙 (DCAG.commRingSheafToRingSheaf (commRingRestriction J K v O)).obj) ≅
      PresheafOfModules.sheafification.{w} (R := DCAG.commRingSheafToRingSheaf O)
          (𝟙 (DCAG.commRingSheafToRingSheaf O).obj) ⋙
        moduleRestriction.{w} J K v (DCAG.commRingSheafToRingSheaf O) :=
  pushforwardSheafifyNatIso.{w} J v (DCAG.commRingSheafToRingSheaf O)

end DenseSubsite

end DCAG.DenseSubsiteModules
