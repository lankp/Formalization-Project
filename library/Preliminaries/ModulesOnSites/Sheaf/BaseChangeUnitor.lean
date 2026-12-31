/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/BaseChangeUnitor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Extension of scalars of the structure sheaf

Let `α : R ⟶ R'` be a morphism of presheaves or of sheaves of rings and `L` a left adjoint of
restriction of scalars along `α`.

## Main definitions

* `DCAG.PresheafOfModules.ChangeOfRings.baseChangeUnitor`: the isomorphism `L (unit R) ≅ unit R'`
  for presheaves of modules.
* `DCAG.SheafOfModules.ChangeOfRings.baseChangeUnitor`: the same for sheaves of modules.

## References

* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 01B4](https://stacks.math.columbia.edu/tag/01B4)
-/

@[expose] public section

open CategoryTheory

universe v u v' u'

namespace DCAG.PresheafOfModules.ChangeOfRings

open _root_.PresheafOfModules

variable {C : Type u'} [Category.{v'} C] {R R' : Cᵒᵖ ⥤ RingCat.{u}} (α : R ⟶ R')

/-- The unit section of the restriction of scalars of `unit R'`: the global section of `R'`
given by `1` over every object. -/
noncomputable def restrictScalarsUnitSection :
    ((restrictScalars.{u} α).obj (unit R')).sections :=
  sectionsMk (fun X ↦ (1 : R'.obj X)) (fun {_ _} f ↦ (R'.map f).hom.map_one)

/-- The morphism `unit R ⟶ (restrictScalars α).obj (unit R')` given by `α`. -/
noncomputable def unitToRestrictScalarsUnit :
    unit R ⟶ (restrictScalars.{u} α).obj (unit R') :=
  (unitHomEquiv _).symm (restrictScalarsUnitSection α)

/-- `unitToRestrictScalarsUnit α` sends the unit of `R.obj X` to the unit of `R'.obj X`. -/
lemma unitToRestrictScalarsUnit_app_one (X : Cᵒᵖ) :
    Hom.app (unitToRestrictScalarsUnit α) X (1 : R.obj X) = (1 : R'.obj X) :=
  congrArg (fun s ↦ sections.eval s X)
    ((unitHomEquiv ((restrictScalars.{u} α).obj (unit R'))).apply_symm_apply
      (restrictScalarsUnitSection α))

/-- The global sections of the restriction of scalars of `M` are those of `M`. -/
def restrictScalarsSectionsEquiv (M : PresheafOfModules.{u} R') :
    M.sections ≃ ((restrictScalars.{u} α).obj M).sections := Equiv.refl _

/-- The image of a section `s` under `restrictScalarsSectionsEquiv α M` has the same value as `s`
at every object. -/
lemma restrictScalarsSectionsEquiv_val (M : PresheafOfModules.{u} R') (s : M.sections)
    (X : Cᵒᵖ) : (restrictScalarsSectionsEquiv α M s).val X = s.val X := rfl

variable {L : PresheafOfModules.{u} R ⥤ PresheafOfModules.{u} R'}
  (adj : L ⊣ restrictScalars.{u} α)

/-- The canonical morphism `L (unit R) ⟶ unit R'`, for a left adjoint `L` of restriction of scalars
along `α`. -/
noncomputable def unitComparison : L.obj (unit R) ⟶ unit R' :=
  (adj.homEquiv _ _).symm (unitToRestrictScalarsUnit α)

/-- The adjoint transpose of `unitComparison α adj` is `unitToRestrictScalarsUnit α`. -/
lemma homEquiv_unitComparison :
    adj.homEquiv (unit R) (unit R') (unitComparison α adj) = unitToRestrictScalarsUnit α :=
  (adj.homEquiv _ _).apply_symm_apply _

/-- The composition with `unitComparison` is a bijection that corresponds to the identity of
`M.sections`. -/
lemma unitComparison_comp (M : PresheafOfModules.{u} R') (g : unit R' ⟶ M) :
    unitComparison α adj ≫ g =
      (adj.homEquiv _ M).symm
        (((restrictScalars.{u} α).obj M).unitHomEquiv.symm
          (restrictScalarsSectionsEquiv α M (M.unitHomEquiv g))) := by
  apply (adj.homEquiv _ M).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, homEquiv_unitComparison]
  apply (((restrictScalars.{u} α).obj M).unitHomEquiv).injective
  rw [Equiv.apply_symm_apply]
  apply sections_ext
  intro X
  rw [restrictScalarsSectionsEquiv_val]
  change Hom.app ((restrictScalars.{u} α).map g) X
      (Hom.app (unitToRestrictScalarsUnit α) X (1 : R.obj X)) = Hom.app g X (1 : R'.obj X)
  exact congrArg _ (unitToRestrictScalarsUnit_app_one ..)

/-- The canonical morphism `L (unit R) ⟶ unit R'` is an isomorphism. -/
instance isIso_unitComparison : IsIso (unitComparison α adj) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  have h : (fun (x : unit R' ⟶ M) ↦ unitComparison α adj ≫ x) =
      (adj.homEquiv _ M).symm ∘ ((restrictScalars.{u} α).obj M).unitHomEquiv.symm ∘
        restrictScalarsSectionsEquiv α M ∘ M.unitHomEquiv :=
    funext (unitComparison_comp α adj M)
  rw [h]
  exact (adj.homEquiv _ M).symm.bijective.comp
    ((((restrictScalars.{u} α).obj M).unitHomEquiv.symm.bijective).comp
      ((restrictScalarsSectionsEquiv α M).bijective.comp M.unitHomEquiv.bijective))

/-- The base-change unitor for presheaves of modules: `R' ⊗_R R ≅ R'`. -/
noncomputable def baseChangeUnitor : L.obj (unit R) ≅ unit R' := asIso (unitComparison α adj)

/-- The underlying morphism of `baseChangeUnitor α adj` is `unitComparison α adj`. -/
@[simp]
lemma baseChangeUnitor_hom : (baseChangeUnitor α adj).hom = unitComparison α adj := rfl

end DCAG.PresheafOfModules.ChangeOfRings

namespace DCAG.SheafOfModules.ChangeOfRings

open _root_.SheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J RingCat.{u}} (α : R ⟶ R')

/-- The unit section of the restriction of scalars of `unit R'`: the global section of `R'`
given by `1` over every object. -/
noncomputable def restrictScalarsUnitSection :
    ((restrictScalars.{u} α).obj (unit R')).sections :=
  PresheafOfModules.sectionsMk (fun X ↦ (1 : R'.obj.obj X))
    (fun {_ _} f ↦ (R'.obj.map f).hom.map_one)

/-- The morphism `unit R ⟶ (restrictScalars α).obj (unit R')` given by `α`. -/
noncomputable def unitToRestrictScalarsUnit :
    unit R ⟶ (restrictScalars.{u} α).obj (unit R') :=
  (unitHomEquiv _).symm (restrictScalarsUnitSection α)

/-- `unitToRestrictScalarsUnit α` sends the unit of `R.obj.obj X` to the unit of `R'.obj.obj X`. -/
lemma unitToRestrictScalarsUnit_val_app_one (X : Cᵒᵖ) :
    PresheafOfModules.Hom.app (unitToRestrictScalarsUnit α).val X (1 : R.obj.obj X) =
      (1 : R'.obj.obj X) :=
  DCAG.PresheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit_app_one α.hom X

/-- The global sections of the restriction of scalars of `M` are those of `M`. -/
def restrictScalarsSectionsEquiv (M : SheafOfModules.{u} R') :
    M.sections ≃ ((restrictScalars.{u} α).obj M).sections := Equiv.refl _

/-- The image of a section `s` under `restrictScalarsSectionsEquiv α M` has the same value as `s`
at every object. -/
lemma restrictScalarsSectionsEquiv_val (M : SheafOfModules.{u} R') (s : M.sections) (X : Cᵒᵖ) :
    (restrictScalarsSectionsEquiv α M s).val X = s.val X := rfl

variable {L : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R'}
  (adj : L ⊣ restrictScalars.{u} α)

/-- The canonical morphism `L (unit R) ⟶ unit R'`, for a left adjoint `L` of restriction of scalars
along `α`. -/
noncomputable def unitComparison : L.obj (unit R) ⟶ unit R' :=
  (adj.homEquiv _ _).symm (unitToRestrictScalarsUnit α)

/-- The adjoint transpose of `unitComparison α adj` is `unitToRestrictScalarsUnit α`. -/
lemma homEquiv_unitComparison :
    adj.homEquiv (unit R) (unit R') (unitComparison α adj) = unitToRestrictScalarsUnit α :=
  (adj.homEquiv _ _).apply_symm_apply _

/-- The composition with `unitComparison` is a bijection that corresponds to the identity of
`M.sections`. -/
lemma unitComparison_comp (M : SheafOfModules.{u} R') (g : unit R' ⟶ M) :
    unitComparison α adj ≫ g =
      (adj.homEquiv _ M).symm
        (((restrictScalars.{u} α).obj M).unitHomEquiv.symm
          (restrictScalarsSectionsEquiv α M (M.unitHomEquiv g))) := by
  apply (adj.homEquiv _ M).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right, homEquiv_unitComparison]
  apply (((restrictScalars.{u} α).obj M).unitHomEquiv).injective
  rw [Equiv.apply_symm_apply]
  apply PresheafOfModules.sections_ext
  intro X
  rw [restrictScalarsSectionsEquiv_val]
  change PresheafOfModules.Hom.app ((restrictScalars.{u} α).map g).val X
      (PresheafOfModules.Hom.app (unitToRestrictScalarsUnit α).val X (1 : R.obj.obj X)) =
    PresheafOfModules.Hom.app g.val X (1 : R'.obj.obj X)
  exact congrArg _ (unitToRestrictScalarsUnit_val_app_one ..)

/-- The canonical morphism `L (unit R) ⟶ unit R'` is an isomorphism. -/
instance isIso_unitComparison : IsIso (unitComparison α adj) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  have h : (fun (x : unit R' ⟶ M) ↦ unitComparison α adj ≫ x) =
      (adj.homEquiv _ M).symm ∘ ((restrictScalars.{u} α).obj M).unitHomEquiv.symm ∘
        restrictScalarsSectionsEquiv α M ∘ M.unitHomEquiv :=
    funext (unitComparison_comp α adj M)
  rw [h]
  exact (adj.homEquiv _ M).symm.bijective.comp
    ((((restrictScalars.{u} α).obj M).unitHomEquiv.symm.bijective).comp
      ((restrictScalarsSectionsEquiv α M).bijective.comp M.unitHomEquiv.bijective))

/-- The base-change unitor for sheaves of modules: `R' ⊗_R R ≅ R'`. -/
noncomputable def baseChangeUnitor : L.obj (unit R) ≅ unit R' := asIso (unitComparison α adj)

/-- The underlying morphism of `baseChangeUnitor α adj` is `unitComparison α adj`. -/
@[simp]
lemma baseChangeUnitor_hom : (baseChangeUnitor α adj).hom = unitComparison α adj := rfl

end DCAG.SheafOfModules.ChangeOfRings

end
