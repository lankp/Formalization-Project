/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Preliminaries.ModulesOnSites.ExtensionByZero
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The extensions by zero of the structure sheaves generate

Let `O` be a sheaf of rings on a small site.

## Main definitions

* `SheafOfModules.fromExtensionByZeroEquiv`: the morphisms `j_{U!}O_U ⟶ M` are the sections of `M`
  over `U`.
* `SheafOfModules.extensionByZeroIsoSheafifiedFreeYoneda`: `j_{U!}O_U` is the sheafification of the
  free presheaf of modules on the presheaf represented by `U`.

## Main results

* `SheafOfModules.exists_epi_from_coproduct_extensionByZero`: every sheaf of `O`-modules is a
  quotient of a direct sum of sheaves `j_{U!}O_U`.

## References

* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace SheafOfModules

section Unit

variable {D : Type u} [SmallCategory.{u} D] {K : GrothendieckTopology D}
  {R : Sheaf K RingCat.{u}}

/-- The morphism from the unit of a section `t` sends `1` to `t`. -/
lemma unitHomEquiv_symm_val_app_one (N : SheafOfModules.{u} R) (t : N.sections) (X : Dᵒᵖ) :
    ((unitHomEquiv N).symm t).val.app X (1 : R.obj.obj X) = t.val X :=
  (unitHomEquiv_apply_coe N ((unitHomEquiv N).symm t) X).symm.trans
    (congrArg (fun (r : N.sections) ↦ r.val X) ((unitHomEquiv N).apply_symm_apply t))

end Unit

section Restriction

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{u})

/-- The section of `M|_U` on the slice site over `U` of a section of `M` over `U`. -/
noncomputable def overSections (M : SheafOfModules.{u} O) (U : C) (s : M.val.obj (op U)) :
    (M.over U).sections :=
  PresheafOfModules.sectionsMk (fun V ↦ M.val.map V.unop.hom.op s) (fun V W f ↦ by
    change M.val.map f.unop.left.op (M.val.map V.unop.hom.op s) = M.val.map W.unop.hom.op s
    rw [← PresheafOfModules.map_comp_apply]
    exact M.val.congr_map_apply
      (by simpa only [op_comp] using congrArg Quiver.Hom.op f.unop.w) s)

/-- The value of `overSections O M U s` at the terminal object of the slice is `s`. -/
lemma overSections_eval_id (M : SheafOfModules.{u} O) (U : C) (s : M.val.obj (op U)) :
    (overSections O M U s).val (op (Over.mk (𝟙 U))) = s := by
  change M.val.map (𝟙 U).op s = s
  exact (M.val.congr_map_apply op_id s).trans
    (CategoryTheory.congr_fun (M.val.map_id (op U)) s)

/-- The sections of `M` over `U` are the global sections of `M|_U`. -/
noncomputable def overSectionsEquiv (M : SheafOfModules.{u} O) (U : C) :
    M.val.obj (op U) ≃ (M.over U).sections where
  toFun := overSections O M U
  invFun t := t.val (op (Over.mk (𝟙 U)))
  left_inv := overSections_eval_id O M U
  right_inv t := by
    apply Subtype.ext
    funext V
    have h := t.property (Over.homMk V.unop.hom (by simp) :
      V.unop ⟶ Over.mk (𝟙 U)).op
    change M.val.map V.unop.hom.op (t.val (op (Over.mk (𝟙 U)))) = t.val V at h
    exact h

/-- A morphism of sheaves of modules is an epimorphism if it is one of presheaves of modules. -/
lemma epi_of_epi_val {M N : SheafOfModules.{u} O} (p : M ⟶ N) [Epi p.val] : Epi p where
  left_cancellation {_} _ _ hfg := (forget O).map_injective
    ((cancel_epi p.val).1 (congrArg Hom.val hfg))

end Restriction

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (O : Sheaf J RingCat.{u})

/-- The canonical section of `j_{U!}O_U` over `U`, the image of `1` under the unit of the
adjunction. -/
noncomputable def extensionByZeroGen (U : C) :
    ((extensionByZero.{u, u, u, u} O U).obj (unit (O.over U))).val.obj (op U) :=
  (((extensionByZeroAdjunction.{u, u, u, u} O U).unit.app (unit (O.over U))).val.app
    (op (Over.mk (𝟙 U)))) (1 : (O.over U).obj.obj (op (Over.mk (𝟙 U))))

/-- The morphism `j_{U!}O_U ⟶ M` of a section of `M` over `U`. -/
noncomputable def fromExtensionByZero (M : SheafOfModules.{u} O) (U : C)
    (s : M.val.obj (op U)) : (extensionByZero.{u, u, u, u} O U).obj (unit (O.over U)) ⟶ M :=
  ((extensionByZeroAdjunction.{u, u, u, u} O U).homEquiv _ _).symm
    ((unitHomEquiv _).symm (overSections O M U s))

/-- The morphism `fromExtensionByZero O M U s` sends the canonical section to `s`. -/
lemma fromExtensionByZero_val_app_gen (M : SheafOfModules.{u} O) (U : C)
    (s : M.val.obj (op U)) :
    (fromExtensionByZero O M U s).val.app (op U) (extensionByZeroGen O U) = s := by
  have h0 : (extensionByZeroAdjunction.{u, u, u, u} O U).homEquiv _ _
      (fromExtensionByZero O M U s) =
      (unitHomEquiv (M.over U)).symm (overSections O M U s) :=
    ((extensionByZeroAdjunction.{u, u, u, u} O U).homEquiv _ _).apply_symm_apply _
  rw [Adjunction.homEquiv_unit] at h0
  have h' := congrArg
    (fun (φ : unit (O.over U) ⟶ (overFunctor O U).obj M) ↦
      φ.val.app (op (Over.mk (𝟙 U)))
        (1 : (O.over U).obj.obj (op (Over.mk (𝟙 U))))) h0
  dsimp only at h'
  rw [unitHomEquiv_symm_val_app_one, overSections_eval_id] at h'
  exact h'

/-- The sections of `M` over `U` are the morphisms `j_{U!}O_U ⟶ M`. -/
noncomputable def fromExtensionByZeroEquiv (M : SheafOfModules.{u} O) (U : C) :
    M.val.obj (op U) ≃ ((extensionByZero.{u, u, u, u} O U).obj (unit (O.over U)) ⟶ M) :=
  (overSectionsEquiv O M U).trans ((unitHomEquiv (M.over U)).symm.trans
    (((extensionByZeroAdjunction.{u, u, u, u} O U).homEquiv _ _).symm))

/-- The map that sends a morphism `j_{U!}O_U ⟶ M` to the image of the canonical section is a
bijection onto `M(U)`. -/
lemma bijective_val_app_gen (M : SheafOfModules.{u} O) (U : C) :
    Function.Bijective (fun φ : (extensionByZero.{u, u, u, u} O U).obj (unit (O.over U)) ⟶ M ↦
      φ.val.app (op U) (extensionByZeroGen O U)) := by
  have h : (fun φ : (extensionByZero.{u, u, u, u} O U).obj (unit (O.over U)) ⟶ M ↦
      φ.val.app (op U) (extensionByZeroGen O U))
      = (fromExtensionByZeroEquiv O M U).symm := by
    funext φ
    conv_lhs => rw [← (fromExtensionByZeroEquiv O M U).apply_symm_apply φ]
    exact fromExtensionByZero_val_app_gen O M U _
  exact h ▸ (fromExtensionByZeroEquiv O M U).symm.bijective

section SheafifiedFree

/-- The sheafification of the free presheaf of modules on the presheaf represented by `U`. -/
@[sga "4 II 6.8"]
noncomputable def sheafifiedFreeYoneda (U : C) : SheafOfModules.{u} O :=
  (PresheafOfModules.sheafification (𝟙 O.obj)).obj
    ((PresheafOfModules.free O.obj).obj (yoneda.obj U))

/-- The morphisms `sheafifiedFreeYoneda O U ⟶ M` are the sections of `M` over `U`. -/
@[sga "3 I 3.1.2.1" "more general"]
noncomputable def sheafifiedFreeYonedaEquiv (M : SheafOfModules.{u} O) (U : C) :
    (sheafifiedFreeYoneda O U ⟶ M) ≃ M.val.obj (op U) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 O.obj)).trans
    PresheafOfModules.freeYonedaEquiv

/-- The bijection `sheafifiedFreeYonedaEquiv` is natural in the sheaf of modules. -/
lemma sheafifiedFreeYonedaEquiv_comp {M N : SheafOfModules.{u} O} {U : C}
    (ψ : sheafifiedFreeYoneda O U ⟶ M) (φ : M ⟶ N) :
    sheafifiedFreeYonedaEquiv O N U (ψ ≫ φ)
      = φ.val.app (op U) (sheafifiedFreeYonedaEquiv O M U ψ) := rfl

/-- The morphism from the sheafified free presheaf of modules to `j_{U!}O_U` of the canonical
section. -/
noncomputable def freeYonedaToExtensionByZero (U : C) :
    sheafifiedFreeYoneda O U ⟶ (extensionByZero.{u, u, u, u} O U).obj (unit (O.over U)) :=
  (sheafifiedFreeYonedaEquiv O _ U).symm (extensionByZeroGen O U)

/-- The morphism `freeYonedaToExtensionByZero O U` is an isomorphism. -/
@[sga "4 IV 11.3.3" "special case"]
instance isIso_freeYonedaToExtensionByZero (U : C) :
    IsIso (freeYonedaToExtensionByZero O U) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  have key : ∀ φ : (extensionByZero.{u, u, u, u} O U).obj (unit (O.over U)) ⟶ M,
      sheafifiedFreeYonedaEquiv O M U (freeYonedaToExtensionByZero O U ≫ φ)
        = φ.val.app (op U) (extensionByZeroGen O U) := by
    intro φ
    rw [sheafifiedFreeYonedaEquiv_comp,
      show sheafifiedFreeYonedaEquiv O _ U (freeYonedaToExtensionByZero O U)
        = extensionByZeroGen O U from
          (sheafifiedFreeYonedaEquiv O _ U).apply_symm_apply _]
  have h : (fun φ : (extensionByZero.{u, u, u, u} O U).obj (unit (O.over U)) ⟶ M ↦
        freeYonedaToExtensionByZero O U ≫ φ)
      = (sheafifiedFreeYonedaEquiv O M U).symm ∘
        fun φ ↦ φ.val.app (op U) (extensionByZeroGen O U) :=
    funext fun φ ↦ (sheafifiedFreeYonedaEquiv O M U).eq_symm_apply.2 (key φ)
  rw [h]
  exact (sheafifiedFreeYonedaEquiv O M U).symm.bijective.comp (bijective_val_app_gen O M U)

/-- The sheaf `j_{U!}O_U` is the sheafification of the free presheaf of modules on the presheaf
represented by `U`. -/
@[sga "4 IV 11.3.3" "special case"]
noncomputable def extensionByZeroIsoSheafifiedFreeYoneda (U : C) :
    (extensionByZero.{u, u, u, u} O U).obj (unit (O.over U)) ≅ sheafifiedFreeYoneda O U :=
  (asIso (freeYonedaToExtensionByZero O U)).symm

end SheafifiedFree

/-- The pairs of an object and a section of `M` over it. -/
abbrev Elements (M : SheafOfModules.{u} O) : Type u := Σ X : C, M.val.obj (op X)

/-- The family of the sheaves `j_{U!}O_U`, one for each section of `M` over `U`. -/
noncomputable def generatorFamily (M : SheafOfModules.{u} O) :
    Elements O M → SheafOfModules.{u} O :=
  fun i ↦ (extensionByZero.{u, u, u, u} O i.1).obj (unit (O.over i.1))

/-- The canonical morphism from the direct sum of `generatorFamily O M` to `M`. -/
noncomputable def fromGenerators (M : SheafOfModules.{u} O) :
    (∐ generatorFamily O M) ⟶ M :=
  Sigma.desc (fun i ↦ fromExtensionByZero O M i.1 i.2)

/-- The morphism `fromGenerators O M` is an epimorphism of presheaves of modules. -/
lemma epi_fromGenerators_val (M : SheafOfModules.{u} O) : Epi (fromGenerators O M).val := by
  refine PresheafOfModules.epi_of_surjective ?_
  rintro ⟨V⟩ x
  refine ⟨(Sigma.ι (generatorFamily O M) ⟨V, x⟩).val.app (op V)
    (extensionByZeroGen O V), ?_⟩
  change ((Sigma.ι (generatorFamily O M) ⟨V, x⟩ ≫ fromGenerators O M).val.app (op V))
    (extensionByZeroGen O V) = x
  rw [show Sigma.ι (generatorFamily O M) ⟨V, x⟩ ≫ fromGenerators O M =
    fromExtensionByZero O M V x from Sigma.ι_comp_desc _ _]
  exact fromExtensionByZero_val_app_gen O M V x

/-- The morphism `fromGenerators O M` is an epimorphism of sheaves of modules. -/
instance epi_fromGenerators (M : SheafOfModules.{u} O) : Epi (fromGenerators O M) :=
  have := epi_fromGenerators_val O M
  epi_of_epi_val O _

/-- Every sheaf of `O`-modules is a quotient of a direct sum of sheaves `j_{U!}O_U`. -/
@[stacks 03EW "part (3)"]
theorem exists_epi_from_coproduct_extensionByZero (M : SheafOfModules.{u} O) :
    ∃ (ι : Type u) (U : ι → C)
      (π : (∐ fun i ↦ (extensionByZero.{u, u, u, u} O (U i)).obj (unit (O.over (U i)))) ⟶ M),
        Epi π :=
  ⟨Elements O M, fun i ↦ i.1, fromGenerators O M, epi_fromGenerators O M⟩

end SheafOfModules

end
