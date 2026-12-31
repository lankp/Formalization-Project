/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SubmoduleFactorThru.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# Morphisms to a submodule

## References

* [Stacks Project, Tag 01AP](https://stacks.math.columbia.edu/tag/01AP)
-/

@[expose] public section

universe v v₁ u₁ u

open CategoryTheory Opposite

namespace PresheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
  {M : PresheafOfModules.{v} R} (N : M.Submodule)

/-- The morphism `P ⟶ N` of a morphism `f : P ⟶ M` of presheaves of modules with values in a
submodule `N` of `M`. -/
noncomputable def factorThru {P : PresheafOfModules.{v} R} (f : P ⟶ M)
    (hf : ∀ (X : Cᵒᵖ) (x : P.obj X), f.app X x ∈ N.obj X) :
    P ⟶ N.toPresheafOfModules where
  app X := ModuleCat.ofHom (LinearMap.codRestrict (N.obj X) (f.app X).hom (hf X))
  naturality {X Y} g := by
    ext x
    apply Subtype.ext
    exact naturality_apply f g x

/-- `factorThru f` has the values of `f`. -/
@[simp]
lemma factorThru_app_val {P : PresheafOfModules.{v} R} (f : P ⟶ M)
    (hf : ∀ (X : Cᵒᵖ) (x : P.obj X), f.app X x ∈ N.obj X) (X : Cᵒᵖ) (x : P.obj X) :
    dsimp% ((N.factorThru f hf).app X x).val = f.app X x := rfl

/-- `factorThru f`, composed with the inclusion of `N`, is `f`. -/
@[reassoc (attr := simp)]
lemma factorThru_ι {P : PresheafOfModules.{v} R} (f : P ⟶ M)
    (hf : ∀ (X : Cᵒᵖ) (x : P.obj X), f.app X x ∈ N.obj X) :
    N.factorThru f hf ≫ N.ι = f := by
  ext X x
  rfl

end PresheafOfModules.Submodule

namespace SheafOfModules.Submodule

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M : SheafOfModules.{v} R} (N : M.Submodule)

/-- The morphism `P ⟶ N` of a morphism `f : P ⟶ M` of sheaves of modules with values in a submodule
`N` of `M`. -/
noncomputable def factorThru {P : SheafOfModules.{v} R} (f : P ⟶ M)
    (hf : ∀ (X : Cᵒᵖ) (x : P.val.obj X), f.val.app X x ∈ N.obj X) :
    P ⟶ N.toSheafOfModules :=
  ⟨N.toSubmodule.factorThru f.val hf⟩

/-- `factorThru f`, composed with the inclusion of `N`, is `f`. -/
@[reassoc (attr := simp)]
lemma factorThru_ι {P : SheafOfModules.{v} R} (f : P ⟶ M)
    (hf : ∀ (X : Cᵒᵖ) (x : P.val.obj X), f.val.app X x ∈ N.obj X) :
    N.factorThru f hf ≫ N.ι = f :=
  SheafOfModules.hom_ext (N.toSubmodule.factorThru_ι f.val hf)

end SheafOfModules.Submodule
