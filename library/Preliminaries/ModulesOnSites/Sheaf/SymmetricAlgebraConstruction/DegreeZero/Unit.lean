/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/DegreeZero/Unit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification

/-!
# The sheafification of the free presheaf of modules of rank one

Let `α : R₀ ⟶ R` be a locally bijective morphism from a presheaf of rings to a sheaf of rings.

## Main definitions

* `PresheafOfModules.unitRestrictScalarsHom`: the morphism `unit R₀ ⟶ unit R` given by `α`.
* `PresheafOfModules.sheafificationObjUnitIso`: the sheafification of `unit R₀` is the structure
  sheaf `unit R`.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory Opposite

universe v u t

namespace PresheafOfModules

section RestrictScalars

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)

/-- The unit section of the free rank-one sheaf of `R`-modules, read as a section of the presheaf of
`R₀`-modules obtained from it by restriction of scalars. -/
noncomputable def unitRestrictScalarsOne :
    ((restrictScalars α).obj ((SheafOfModules.forget R).obj (SheafOfModules.unit R))).sections :=
  sectionsMk (fun X => (1 : R.obj.obj X)) (fun {_ _} f => unit_map_one R.obj f)

/-- The morphism `unit R₀ ⟶ unit R.obj` given by `α`, with the target read as a presheaf of
`R₀`-modules by restriction of scalars: it is the morphism out of the free rank-one presheaf of
modules named by the unit section of the target. -/
noncomputable def unitRestrictScalarsHom :
    unit R₀ ⟶ (restrictScalars α).obj ((SheafOfModules.forget R).obj (SheafOfModules.unit R)) :=
  (unitHomEquiv _).symm (unitRestrictScalarsOne α)

/-- The morphism `PresheafOfModules.unitRestrictScalarsHom α` sends the section `1` of `R₀` over
`X` to the section `1` of `R.obj` over `X`. -/
@[simp]
theorem unitRestrictScalarsHom_one (X : Cᵒᵖ) :
    Hom.app (unitRestrictScalarsHom α) X (1 : R₀.obj X) = (1 : R.obj.obj X) :=
  congrArg (fun s => s.val X) ((unitHomEquiv _).apply_symm_apply (unitRestrictScalarsOne α))

end RestrictScalars

section Sheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{t}] [HasWeakSheafify J AddCommGrpCat.{t}]

/-- The sheafification hom-equivalence, read on a local section. -/
theorem sheafificationHomEquiv_app {P : PresheafOfModules.{t} R₀} {F : SheafOfModules.{t} R}
    (f : (sheafification α).obj P ⟶ F) (X : Cᵒᵖ) (m : P.obj X) :
    Hom.app (sheafificationHomEquiv α f) X m = f.val.app X (Hom.app (sheafifyUnit α P) X m) := by
  rfl

/-- The forward direction of the identification: the morphism adjoint to
`PresheafOfModules.unitRestrictScalarsHom`. -/
noncomputable def sheafificationObjUnitHom :
    (sheafification α).obj (unit R₀) ⟶ SheafOfModules.unit R :=
  (sheafificationHomEquiv α).symm (unitRestrictScalarsHom α)

/-- The morphism `PresheafOfModules.sheafificationObjUnitHom α` sends the image of `1` under the
sheafification unit to `1`. -/
theorem sheafificationObjUnitHom_app_one (X : Cᵒᵖ) :
    (sheafificationObjUnitHom α).val.app X (Hom.app (sheafifyUnit α (unit R₀)) X
      (1 : R₀.obj X)) = (1 : R.obj.obj X) := by
  have h := sheafificationHomEquiv_app α (sheafificationObjUnitHom α) X (1 : R₀.obj X)
  rw [show sheafificationHomEquiv α (sheafificationObjUnitHom α) = unitRestrictScalarsHom α from
    (sheafificationHomEquiv α).apply_symm_apply _] at h
  exact h.symm.trans (unitRestrictScalarsHom_one α X)

/-- The image of the unit section of `R₀` under the sheafification unit is a section of the
sheafification of the free rank-one presheaf of modules: the restriction maps of `unit R₀`
preserve `1`. -/
noncomputable def sheafificationObjUnitOneSection :
    ((sheafification α).obj (unit R₀)).sections :=
  sectionsMk (fun X => Hom.app (sheafifyUnit α (unit R₀)) X (1 : R₀.obj X))
    (fun {X Y} f => (naturality_apply (sheafifyUnit α (unit R₀)) f (1 : R₀.obj X)).symm.trans
      (congrArg (fun z => Hom.app (sheafifyUnit α (unit R₀)) Y z) (unit_map_one R₀ f)))

/-- The backward direction of the identification: the morphism out of the free rank-one sheaf of
modules named by `PresheafOfModules.sheafificationObjUnitOneSection`. -/
noncomputable def sheafificationObjUnitInv :
    SheafOfModules.unit R ⟶ (sheafification α).obj (unit R₀) :=
  (SheafOfModules.unitHomEquiv _).symm (sheafificationObjUnitOneSection α)

/-- The morphism `PresheafOfModules.sheafificationObjUnitInv α` sends `1` to the image of `1` under
the sheafification unit. -/
theorem sheafificationObjUnitInv_app_one (X : Cᵒᵖ) :
    (sheafificationObjUnitInv α).val.app X (1 : R.obj.obj X) =
      Hom.app (sheafifyUnit α (unit R₀)) X (1 : R₀.obj X) :=
  congrArg (fun s => s.val X)
    ((SheafOfModules.unitHomEquiv _).apply_symm_apply (sheafificationObjUnitOneSection α))

/-- `PresheafOfModules.sheafificationObjUnitInv α` followed by
`PresheafOfModules.sheafificationObjUnitHom α` is the identity of `SheafOfModules.unit R`. -/
theorem sheafificationObjUnitInv_comp_hom :
    sheafificationObjUnitInv α ≫ sheafificationObjUnitHom α = 𝟙 (SheafOfModules.unit R) := by
  refine (SheafOfModules.unitHomEquiv (SheafOfModules.unit R)).injective
    (sections_ext _ _ fun X => ?_)
  have e₁ : (SheafOfModules.unitHomEquiv (SheafOfModules.unit R)
        (sheafificationObjUnitInv α ≫ sheafificationObjUnitHom α)).val X =
      (sheafificationObjUnitHom α).val.app X
        ((sheafificationObjUnitInv α).val.app X (1 : R.obj.obj X)) := rfl
  have e₂ : (SheafOfModules.unitHomEquiv (SheafOfModules.unit R)
      (𝟙 (SheafOfModules.unit R))).val X = (1 : R.obj.obj X) := rfl
  rw [e₁, e₂, sheafificationObjUnitInv_app_one α X, sheafificationObjUnitHom_app_one α X]

/-- `PresheafOfModules.sheafificationObjUnitHom α` followed by
`PresheafOfModules.sheafificationObjUnitInv α` is the identity of the sheafification of
`PresheafOfModules.unit R₀`. -/
theorem sheafificationObjUnitHom_comp_inv :
    sheafificationObjUnitHom α ≫ sheafificationObjUnitInv α =
      𝟙 ((sheafification α).obj (unit R₀)) := by
  refine (sheafificationHomEquiv α).injective
    ((unitHomEquiv _).injective (sections_ext _ _ fun X => ?_))
  have e₁ : (unitHomEquiv _ (sheafificationHomEquiv α
        (sheafificationObjUnitHom α ≫ sheafificationObjUnitInv α))).val X =
      (sheafificationObjUnitInv α).val.app X ((sheafificationObjUnitHom α).val.app X
        (Hom.app (sheafifyUnit α (unit R₀)) X (1 : R₀.obj X))) :=
    sheafificationHomEquiv_app α
      (sheafificationObjUnitHom α ≫ sheafificationObjUnitInv α) X (1 : R₀.obj X)
  have e₂ : (unitHomEquiv _ (sheafificationHomEquiv α
        (𝟙 ((sheafification α).obj (unit R₀))))).val X =
      Hom.app (sheafifyUnit α (unit R₀)) X (1 : R₀.obj X) :=
    sheafificationHomEquiv_app α (𝟙 ((sheafification α).obj (unit R₀))) X (1 : R₀.obj X)
  rw [e₁, e₂, sheafificationObjUnitHom_app_one α X, sheafificationObjUnitInv_app_one α X]

/-- The sheafification of the free rank-one presheaf of modules is the free rank-one sheaf of
modules. -/
noncomputable def sheafificationObjUnitIso :
    (sheafification α).obj (unit R₀) ≅ SheafOfModules.unit R where
  hom := sheafificationObjUnitHom α
  inv := sheafificationObjUnitInv α
  hom_inv_id := sheafificationObjUnitHom_comp_inv α
  inv_hom_id := sheafificationObjUnitInv_comp_hom α

end Sheafification

end PresheafOfModules

end
