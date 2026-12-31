/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingSheafProductFactorLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactor

/-!
# A product of sheaves of rings as a product of modules
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w t

namespace DCAG.SheafOfModules.RingSheafProductFactor

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {ι : Type t}
  {factor : ι → Sheaf J CommRingCat.{w}} {R : Sheaf J CommRingCat.{w}}

variable (hp : ProductPresentation R factor)
  {M : _root_.SheafOfModules.{w} (Tensor.ringSheaf R)} (f : ∀ n, M ⟶ factorModule hp n)

/-- The section of `R` with the components `f n m`. -/
def liftSection (U : Cᵒᵖ) (m : ↥(M.val.obj U)) : ↥(R.obj.obj U) :=
  (hp.surjective U fun n ↦ (f n).val.app U m).choose

/-- The `n`-th component of `liftSection hp f U m` is `f n m`. -/
theorem app_liftSection (n : ι) (U : Cᵒᵖ) (m : ↥(M.val.obj U)) :
    (hp.π n).hom.app U (liftSection hp f U m) = (f n).val.app U m :=
  (hp.surjective U fun n ↦ (f n).val.app U m).choose_spec n

/-- The components of `liftSection` are additive. -/
theorem app_liftSection_add (k : ι) (U : Cᵒᵖ) (m m' : ↥(M.val.obj U)) :
    (hp.π k).hom.app U (liftSection hp f U (m + m'))
      = (hp.π k).hom.app U (liftSection hp f U m)
        + (hp.π k).hom.app U (liftSection hp f U m') :=
  ((app_liftSection hp f k U (m + m')).trans (((f k).val.app U).hom.map_add m m')).trans
    (congrArg₂ (· + ·) (app_liftSection hp f k U m).symm (app_liftSection hp f k U m').symm)

/-- `liftSection` is additive. -/
theorem liftSection_add (U : Cᵒᵖ) (m m' : ↥(M.val.obj U)) :
    liftSection hp f U (m + m') = liftSection hp f U m + liftSection hp f U m' :=
  hp.injective fun k ↦ (app_liftSection_add hp f k U m m').trans
    (hp.app_add k U (liftSection hp f U m) (liftSection hp f U m')).symm

/-- The components of `liftSection` are linear. -/
theorem app_liftSection_smul (k : ι) (U : Cᵒᵖ) (r : ↥(R.obj.obj U)) (m : ↥(M.val.obj U)) :
    (hp.π k).hom.app U
        (liftSection hp f U ((show ↥((Tensor.ringSheaf R).obj.obj U) from r) • m))
      = (hp.π k).hom.app U r * (hp.π k).hom.app U (liftSection hp f U m) :=
  ((app_liftSection hp f k U _).trans (((f k).val.app U).hom.map_smul r m)).trans
    (congrArg (fun z : ↥((factor k).obj.obj U) ↦ (hp.π k).hom.app U r * z)
      (app_liftSection hp f k U m).symm)

/-- `liftSection` is linear. -/
theorem liftSection_smul (U : Cᵒᵖ) (r : ↥(R.obj.obj U)) (m : ↥(M.val.obj U)) :
    liftSection hp f U ((show ↥((Tensor.ringSheaf R).obj.obj U) from r) • m)
      = r * liftSection hp f U m :=
  hp.injective fun k ↦ (app_liftSection_smul hp f k U r m).trans
    (hp.app_mul k U r (liftSection hp f U m)).symm

/-- The components of `liftSection` commute with restriction. -/
theorem app_map_liftSection (k : ι) {U V : Cᵒᵖ} (g : U ⟶ V) (m : ↥(M.val.obj U)) :
    (hp.π k).hom.app V (liftSection hp f V (M.val.map g m))
      = (factor k).obj.map g ((hp.π k).hom.app U (liftSection hp f U m)) :=
  ((app_liftSection hp f k V _).trans
      (PresheafOfModules.naturality_apply (f k).val g m)).trans
    (congrArg (fun z : ↥((factor k).obj.obj U) ↦ (factor k).obj.map g z)
      (app_liftSection hp f k U m).symm)

/-- `liftSection` commutes with restriction. -/
theorem map_liftSection {U V : Cᵒᵖ} (g : U ⟶ V) (m : ↥(M.val.obj U)) :
    liftSection hp f V (M.val.map g m) = R.obj.map g (liftSection hp f U m) :=
  hp.injective fun k ↦ (app_map_liftSection hp f k g m).trans
    (hp.app_map k g (liftSection hp f U m)).symm

/-- The morphism `M ⟶ R` of morphisms from `M` to the factors. -/
def liftHom : M ⟶ _root_.SheafOfModules.unit (Tensor.ringSheaf R) where
  val :=
    { app := fun U ↦ ConcreteCategory.ofHom
        { toFun := liftSection hp f U
          map_add' := liftSection_add hp f U
          map_smul' := fun r m ↦ liftSection_smul hp f U r m }
      naturality := fun {U V} g ↦ by
        refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
        exact map_liftSection hp f g m }

/-- The components of `liftHom hp f` are the `f n`. -/
theorem liftHom_comp_factorProjection (n : ι) :
    liftHom hp f ≫ factorProjection hp n = f n :=
  _root_.SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext fun m ↦ app_liftSection hp f n U m))

/-- A morphism to `R` with the components `f n` is `liftHom hp f`. -/
theorem eq_liftHom (φ : M ⟶ _root_.SheafOfModules.unit (Tensor.ringSheaf R))
    (hφ : ∀ n, φ ≫ factorProjection hp n = f n) : φ = liftHom hp f :=
  _root_.SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦
    ModuleCat.hom_ext (LinearMap.ext fun m ↦ hp.injective fun k ↦ by
      refine Eq.trans ?_ (app_liftSection hp f k U m).symm
      exact congrArg (fun ψ : M ⟶ factorModule hp k ↦ ψ.val.app U m) (hφ k)))

/-- The projections from `R` to the factors. -/
def unitFan : Fan (factorModule hp) :=
  Fan.mk (_root_.SheafOfModules.unit (Tensor.ringSheaf R)) (factorProjection hp)

/-- The sheaf of rings `R` is the product of its factors, as a module. -/
def isLimitUnitFan : IsLimit (unitFan hp) :=
  Fan.IsLimit.mk _ (fun s ↦ liftHom hp s.proj)
    (fun s n ↦ liftHom_comp_factorProjection hp s.proj n)
    (fun s φ hφ ↦ eq_liftHom hp s.proj φ hφ)

/-- The factors have a product as modules. -/
theorem hasProduct_factorModule : HasProduct (factorModule hp) :=
  HasLimit.mk ⟨unitFan hp, isLimitUnitFan hp⟩

variable [HasProduct (factorModule hp)]

/-- The product of the factors is `R`, as a module. -/
def piIsoUnit : (∏ᶜ factorModule hp) ≅ _root_.SheafOfModules.unit (Tensor.ringSheaf R) :=
  (limit.isLimit _).conePointUniqueUpToIso (isLimitUnitFan hp)

end DCAG.SheafOfModules.RingSheafProductFactor
