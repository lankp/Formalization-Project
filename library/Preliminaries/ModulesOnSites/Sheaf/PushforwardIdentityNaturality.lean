/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardIdentityNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms of restrictions to a dense subsite

## References

* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace PresheafOfModules

universe w w' uu vv

variable {C : Type uu} [Category.{vv} C] {R : Cᵒᵖ ⥤ RingCat.{w}}

/-- The naturality of linear maps on the sections of presheaves of modules, from that on elements.
-/
theorem naturality_of_apply (M₁ M₂ : PresheafOfModules.{w'} R) {Z Z' : Cᵒᵖ} (g : Z ⟶ Z')
    (app : M₁.obj Z ⟶ M₂.obj Z) (app' : M₁.obj Z' ⟶ M₂.obj Z')
    (h : ∀ m : M₁.obj Z, app' (M₁.map g m) = M₂.map g (app m)) :
    M₁.map g ≫ (ModuleCat.restrictScalars (R.map g).hom).map app' = app ≫ M₂.map g :=
  ModuleCat.hom_ext (LinearMap.ext h)

end PresheafOfModules

universe w u₁ v₁ u₂ v₂

namespace DCAG.DenseSubsiteModules

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (J : GrothendieckTopology C) (K : GrothendieckTopology C')
  (v : C ⥤ C') [v.IsDenseSubsite J K] (R : Sheaf K RingCat.{w})
  (M N : SheafOfModules.{w} R)

/-- Linear maps `M(v(Z)) ⟶ N(v(Z))` that are natural for the restrictions of `M` and `N` are natural
for those of their restrictions to the dense subsite. -/
theorem moduleRestriction_naturality
    (app : ∀ Z : Cᵒᵖ, M.val.obj (v.op.obj Z) ⟶ N.val.obj (v.op.obj Z))
    {Z Z' : Cᵒᵖ} (g : Z ⟶ Z')
    (h : M.val.map (v.op.map g) ≫
        (ModuleCat.restrictScalars (R.obj.map (v.op.map g)).hom).map (app Z') =
      app Z ≫ N.val.map (v.op.map g)) :
    ((moduleRestriction J K v R).obj M).val.map g ≫
        (ModuleCat.restrictScalars ((ringRestriction J K v R).obj.map g).hom).map (app Z') =
      app Z ≫ ((moduleRestriction J K v R).obj N).val.map g :=
  h

/-- The morphism of the restrictions of `M` and `N` to the dense subsite of natural linear maps
`M(v(Z)) ⟶ N(v(Z))`. -/
def moduleRestrictionHom
    (app : ∀ Z : Cᵒᵖ, M.val.obj (v.op.obj Z) ⟶ N.val.obj (v.op.obj Z))
    (h : ∀ (Z Z' : Cᵒᵖ) (g : Z ⟶ Z'), M.val.map (v.op.map g) ≫
        (ModuleCat.restrictScalars (R.obj.map (v.op.map g)).hom).map (app Z') =
      app Z ≫ N.val.map (v.op.map g)) :
    (moduleRestriction J K v R).obj M ⟶ (moduleRestriction J K v R).obj N :=
  ⟨{ app := app
     naturality := fun {Z Z'} g ↦
       moduleRestriction_naturality J K v R M N app g (h Z Z' g) }⟩

/-- The restriction of sheaves of modules to a dense subsite is full. -/
theorem full_moduleRestriction : (moduleRestriction J K v R).Full :=
  inferInstance

end DCAG.DenseSubsiteModules
