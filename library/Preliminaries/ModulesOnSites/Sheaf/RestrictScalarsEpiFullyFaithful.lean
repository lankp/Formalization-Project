/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RestrictScalarsEpiFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.RingTheory.FreeRing

/-!
# The presheaf of endomorphisms of a sheaf of modules

Let `M` and `N` be presheaves of modules over a presheaf of rings `R`.

## Main definitions

* `DCAG.NoncommChangeOfRings.Silver.sliceSMul`: multiplication by a section of `R` as an
  endomorphism of the restriction of `M` to a slice.
* `DCAG.NoncommChangeOfRings.Silver.instModulePresheafHomObj`: the group of morphisms from `M` to
  `N` over a slice is a module over the sections of `R`.

## References

* [Stacks Project, Tag 0930](https://stacks.math.columbia.edu/tag/0930)
* [Stacks Project, Tag 04VN](https://stacks.math.columbia.edu/tag/04VN)
* [Stacks Project, Tag 08YS](https://stacks.math.columbia.edu/tag/08YS)
-/

@[expose] public section

open CategoryTheory Opposite Limits

namespace DCAG.NoncommChangeOfRings.Silver

universe w₁ w₂ w₃ v v' u u'

/-- The free ring on one generator corepresents the forgetful functor of `RingCat.{u}`. -/
noncomputable def forgetRingCatCoyonedaIso :
    coyoneda.obj (op (RingCat.of (FreeRing PUnit.{u + 1}))) ≅ forget RingCat.{u} :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso
    { toFun := fun φ ↦ φ.hom (FreeRing.of PUnit.unit)
      invFun := fun r ↦ RingCat.ofHom (FreeRing.lift (fun _ ↦ r))
      left_inv := fun φ ↦ RingCat.hom_ext (FreeRing.hom_ext (fun _ ↦ by simp))
      right_inv := fun r ↦ by simp }) (fun _ ↦ rfl)

/-- The presheaf of sets of a sheaf of rings is a sheaf. -/
theorem isSheaf_forget_of_isSheaf {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
    (P : Cᵒᵖ ⥤ RingCat.{u}) (h : Presheaf.IsSheaf J P) :
    Presheaf.IsSheaf J (P ⋙ forget RingCat.{u}) := by
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_iso J (Functor.isoWhiskerLeft P forgetRingCatCoyonedaIso)
    (h (RingCat.of (FreeRing PUnit.{u + 1})))

section SliceAction

variable {C : Type u'} [Category.{v'} C] {R : Cᵒᵖ ⥤ RingCat.{u}}

/-- Multiplication by the sections of `R` over `X`, as a homomorphism of rings to the endomorphisms
of the restriction of `M` to the slice over `X`. -/
noncomputable def sliceSMul (M : PresheafOfModules.{v} R) (X : Cᵒᵖ) :
    R.obj X →+* End ((Over.forget X.unop).op ⋙ M.presheaf) where
  toFun s := End.of
    { app := fun W ↦ ((M.obj (op W.unop.left)).smul (R.map W.unop.hom.op s)).asHom
      naturality := fun W W' φ ↦ by
        have hc : W.unop.hom.op ≫ (Over.forget X.unop).op.map φ = W'.unop.hom.op :=
          Quiver.Hom.unop_inj (Over.w φ.unop)
        have h : R.map ((Over.forget X.unop).op.map φ) (R.map W.unop.hom.op s) =
            R.map W'.unop.hom.op s := by
          rw [← CategoryTheory.comp_apply, ← R.map_comp, hc]
        have key := PresheafOfModules.smul_map (M := M) ((Over.forget X.unop).op.map φ)
          (R.map W.unop.hom.op s)
        rw [h] at key
        exact key.symm }
  map_one' := End.ext <| NatTrans.ext (funext fun W ↦
    congrArg End.asHom (map_one ((M.obj (op W.unop.left)).smul.comp (R.map W.unop.hom.op).hom)))
  map_mul' s t := End.ext <| NatTrans.ext (funext fun W ↦
    congrArg End.asHom (map_mul ((M.obj (op W.unop.left)).smul.comp (R.map W.unop.hom.op).hom) s t))
  map_zero' := End.ext <| NatTrans.ext (funext fun W ↦
    congrArg End.asHom (map_zero ((M.obj (op W.unop.left)).smul.comp (R.map W.unop.hom.op).hom)))
  map_add' s t := End.ext <| NatTrans.ext (funext fun W ↦
    congrArg End.asHom (map_add ((M.obj (op W.unop.left)).smul.comp (R.map W.unop.hom.op).hom) s t))

end SliceAction

/-! ### The internal hom as a bimodule over the sections of the ring -/

section HomBimodule

variable {C : Type u'} [Category.{v'} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
  (M₁ M₂ : PresheafOfModules.{v} R) (X : Cᵒᵖ)

/-- The sections over `X` of the internal hom of the underlying presheaves of abelian groups form
an abelian group: they are the morphisms of a preadditive category. -/
noncomputable instance instAddCommGroupPresheafHomObj :
    AddCommGroup ((presheafHom M₁.presheaf M₂.presheaf).obj X) :=
  inferInstanceAs (AddCommGroup
    ((Over.forget X.unop).op ⋙ M₁.presheaf ⟶ (Over.forget X.unop).op ⋙ M₂.presheaf))

/-- Post-composition makes the sections over `X` of the internal hom a module over the
endomorphism ring of the restriction of `M₂`. -/
noncomputable instance instModuleEndPresheafHomObj :
    Module (End ((Over.forget X.unop).op ⋙ M₂.presheaf))
      ((presheafHom M₁.presheaf M₂.presheaf).obj X) :=
  inferInstanceAs (Module (End ((Over.forget X.unop).op ⋙ M₂.presheaf))
    ((Over.forget X.unop).op ⋙ M₁.presheaf ⟶ (Over.forget X.unop).op ⋙ M₂.presheaf))

/-- Pre-composition makes the sections over `X` of the internal hom a right module over the
endomorphism ring of the restriction of `M₁`. -/
noncomputable instance instModuleEndOpPresheafHomObj :
    Module (End ((Over.forget X.unop).op ⋙ M₁.presheaf))ᵐᵒᵖ
      ((presheafHom M₁.presheaf M₂.presheaf).obj X) :=
  inferInstanceAs (Module (End ((Over.forget X.unop).op ⋙ M₁.presheaf))ᵐᵒᵖ
    ((Over.forget X.unop).op ⋙ M₁.presheaf ⟶ (Over.forget X.unop).op ⋙ M₂.presheaf))

/-- Scaling a section of the internal hom on the left by a section of `R`: multiply the value by
the section. -/
noncomputable instance instModulePresheafHomObj :
    Module (R.obj X) ((presheafHom M₁.presheaf M₂.presheaf).obj X) :=
  Module.compHom _ (sliceSMul M₂ X)

/-- The module structure on the group of morphisms given by multiplication on the source. -/
noncomputable instance instModuleOpPresheafHomObj :
    Module (R.obj X)ᵐᵒᵖ ((presheafHom M₁.presheaf M₂.presheaf).obj X) :=
  Module.compHom _ (RingHom.op (sliceSMul M₁ X))

/-- The left and right actions of the sections of `R` on the internal hom commute: one is
post-composition and the other pre-composition. -/
instance instSMulCommClassPresheafHomObj :
    SMulCommClass (R.obj X) (R.obj X)ᵐᵒᵖ
      ((presheafHom M₁.presheaf M₂.presheaf).obj X) :=
  ⟨fun a b η ↦ Category.assoc (sliceSMul M₁ X b.unop).asHom η (sliceSMul M₂ X a).asHom⟩

end HomBimodule

end DCAG.NoncommChangeOfRings.Silver

end
