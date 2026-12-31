/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ChangeOfRingsLocalIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison

/-!
# Extension of scalars, sheafification and tensor products

Let `θ : A₁ ⟶ A₂` be a morphism of sheaves of commutative rings on a site.

## Main definitions

* `DCAG.Sheaves.RingedToposModules.extendScalarsSheafifyIso`: extension of scalars commutes with
  sheafification.
* `DCAG.Sheaves.RingedToposModules.extendScalarsTensorIso`: extension of scalars commutes with
  tensor products.

## Main results

* `DCAG.PresheafOfModules.ChangeOfRings.localIso_changeOfRings_map`: extension of scalars of
  presheaves of modules preserves locally bijective morphisms.

## References

* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory DCAG.Sheaves.RingedToposModules

universe w v u

/-! ## Local isomorphisms and change of rings -/

namespace DCAG.PresheafOfModules.ChangeOfRings

section LocalIso

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A morphism of presheaves of modules is locally bijective if and only if its sheafification is an
isomorphism. -/
theorem localIso_iff_isIso_sheafification {A : Cᵒᵖ ⥤ CommRingCat.{w}}
    (h : Presheaf.IsSheaf J (ringPresheaf A))
    {P Q : PresheafOfModules.{w} (ringPresheaf A)} (g : P ⟶ Q) :
    J.W ((PresheafOfModules.toPresheaf (ringPresheaf A)).map g) ↔
      IsIso ((PresheafOfModules.sheafification (R := commRingSheaf J A h) (𝟙 _)).map g) := by
  have e := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
    (J := J) (𝟙 (commRingSheaf J A h).obj)
  have key : (J.W.inverseImage (PresheafOfModules.toPresheaf (commRingSheaf J A h).obj)) g ↔
      ((MorphismProperty.isomorphisms (SheafOfModules.{w} (commRingSheaf J A h))).inverseImage
        (PresheafOfModules.sheafification (R := commRingSheaf J A h) (𝟙 _))) g := by rw [e]
  exact key

/-- The unit of the sheafification of presheaves of modules is a local isomorphism: on
underlying presheaves of abelian groups it is the sheafification unit. -/
theorem localIso_sheafificationUnit {A : Cᵒᵖ ⥤ CommRingCat.{w}}
    (h : Presheaf.IsSheaf J (ringPresheaf A)) (P : PresheafOfModules.{w} (ringPresheaf A)) :
    J.W ((PresheafOfModules.toPresheaf (ringPresheaf A)).map
      ((PresheafOfModules.sheafificationAdjunction
        (R := commRingSheaf J A h) (𝟙 _)).unit.app P)) := by
  rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
  exact J.W_toSheafify _

/-- Extension of scalars followed by sheafification is left adjoint to restriction of scalars of the
underlying presheaf of modules. -/
def sheafifyChangeOfRingsAdjunction {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
    (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂)) :
    changeOfRings θ ⋙
        PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _) ⊣
      (SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
          PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)) ⋙
        restrictScalars θ :=
  (changeOfRingsAdjunction θ).comp
    (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂) (𝟙 _))

/-- Extension of scalars of presheaves of modules preserves locally bijective morphisms. -/
theorem localIso_changeOfRings_map {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
    (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))
    {P Q : PresheafOfModules.{w} (ringPresheaf A₁)} (u : P ⟶ Q)
    (hu : J.W ((PresheafOfModules.toPresheaf (ringPresheaf A₁)).map u)) :
    J.W ((PresheafOfModules.toPresheaf (ringPresheaf A₂)).map ((changeOfRings θ).map u)) := by
  have := hu.isLocallyInjective
  have := hu.isLocallySurjective
  have key : IsIso ((changeOfRings θ ⋙
      PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map u) := by
    let adj := sheafifyChangeOfRingsAdjunction θ h₂
    refine isIso_of_coyoneda_map_bijective _ fun T ↦ ?_
    have hsheaf : Presheaf.IsSheaf J
        (((SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
          PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)) ⋙
            restrictScalars θ).obj T).presheaf := T.isSheaf
    let ψ := PresheafOfModules.homEquivOfIsLocallyBijective (f := u) hsheaf
    have hcomp : (fun (x : _ ⟶ T) ↦ (changeOfRings θ ⋙
        PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map u ≫ x) =
          (adj.homEquiv P T).symm ∘ ψ ∘ (adj.homEquiv Q T) := by
      funext x
      exact ((Equiv.symm_apply_eq _).2 (adj.homEquiv_naturality_left u x).symm).symm
    rw [hcomp]
    exact (adj.homEquiv P T).symm.bijective.comp
      (ψ.bijective.comp (adj.homEquiv Q T).bijective)
  rw [localIso_iff_isIso_sheafification h₂]
  exact key

variable {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))

/-- The change-of-rings image of the sheafification unit of a presheaf of `A₁`-modules, read as a
morphism into the change of rings of the underlying presheaf of modules of the associated sheaf. -/
def changeOfRingsUnit (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    (changeOfRings θ).obj P ⟶ (changeOfRings θ).obj
      ((PresheafOfModules.sheafification (R := commRingSheaf J A₁ h₁) (𝟙 _)).obj P).val :=
  (changeOfRings θ).map
    ((PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₁ h₁) (𝟙 _)).unit.app P)

/-- Sheafification of presheaves of `A₂`-modules inverts the change-of-rings image of a
sheafification unit. -/
theorem isIso_sheafification_map_changeOfRingsUnit
    (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    IsIso ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map
      (changeOfRingsUnit θ h₁ P)) := by
  rw [← localIso_iff_isIso_sheafification h₂]
  exact localIso_changeOfRings_map θ h₂ _ (localIso_sheafificationUnit h₁ P)

end LocalIso

end DCAG.PresheafOfModules.ChangeOfRings

/-! ## Base change of a tensor product of sheaves of modules -/

namespace DCAG.Sheaves.RingedToposModules

open DCAG.PresheafOfModules.ChangeOfRings

section ExtendScalars

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))

/-- Extension of scalars commutes with sheafification: `(A₂ ⊗_{p,A₁} P)^# ≅ A₂ ⊗_{A₁} P^#`. -/
def extendScalarsSheafifyIso (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
        ((changeOfRings θ).obj P) ≅
      (extendScalars J θ h₁ h₂).obj
        ((PresheafOfModules.sheafification (R := commRingSheaf J A₁ h₁) (𝟙 _)).obj P) :=
  @asIso _ _ _ _ _ (isIso_sheafification_map_changeOfRingsUnit θ h₁ h₂ P)

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- Extension of scalars commutes with tensor products: `A₂ ⊗_{A₁} (F ⊗_{A₁} G) ≅ (A₂ ⊗_{A₁} F)
⊗_{A₂} (A₂ ⊗_{A₁} G)`. -/
def extendScalarsTensorIso (F G : SheafOfModules.{w} (commRingSheaf J A₁ h₁)) :
    (extendScalars J θ h₁ h₂).obj ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨A₁,
        Presheaf.isSheaf_of_isSheaf_comp _ A₁
        (forget₂ CommRingCat RingCat) h₁⟩).obj F).obj G))
      ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂
        (forget₂ CommRingCat RingCat) h₂⟩).obj ((extendScalars J θ h₁ h₂).obj F)).obj
            ((extendScalars J θ h₁ h₂).obj G)) :=
  (extendScalars J θ h₁ h₂).mapIso
      ((eqToIso (DCAG.SheafOfModules.Tensor.sheafification_def
        ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩)).app
          (PresheafOfModules.tensorObj F.val G.val)) ≪≫
    (extendScalarsSheafifyIso θ h₁ h₂ (F.val ⊗ G.val)).symm ≪≫
    (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).mapIso
      (changeOfRingsTensorObjIso θ F.val G.val) ≪≫
    DCAG.SheafOfModules.TensorSheafification.tensorSheafifyIso A₂ h₂ ((changeOfRings θ).obj F.val)
      ((changeOfRings θ).obj G.val) ≪≫
    (eqToIso (DCAG.SheafOfModules.Tensor.sheafification_def
      ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).symm).app
        (PresheafOfModules.tensorObj ((extendScalars J θ h₁ h₂).obj F).val
          ((extendScalars J θ h₁ h₂).obj G).val)

end ExtendScalars

end DCAG.Sheaves.RingedToposModules

end
