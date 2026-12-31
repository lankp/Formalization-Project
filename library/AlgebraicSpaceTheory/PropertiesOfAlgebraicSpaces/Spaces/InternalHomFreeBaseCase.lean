/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InternalHomFreeBaseCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms out of the free module of rank one

Let `R` be a sheaf of rings on a site.  This file computes the global sections of the restriction of
a sheaf of modules to a slice, and the morphisms out of the free module of rank one, for modules in
a universe which contains that of `R`.

## Main definitions

* `DCAG.SheafOfModules.sectionsOverEquivFreeUniverse`: the global sections of `M` on the slice over
  `V` are the sections of `M` over `V`.
* `DCAG.SheafOfModules.uliftUnitHomEquiv`: the morphisms from the free module of rank one to `M` are
  the global sections of `M`.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.PresheafOfModules.InternalHom

universe w u v r t m

namespace DCAG.SheafOfModules

open _root_.SheafOfModules

section UliftUnit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The global sections of the restriction of `M` to the slice over `V` are the sections of `M` over
`V`. -/
noncomputable def sectionsOverEquivFreeUniverse (M : _root_.SheafOfModules.{m} R)
    (V : C) : (M.over V).sections ≃ M.val.obj (op V) where
  toFun s := s.val (op (Over.mk (𝟙 V)))
  invFun x := PresheafOfModules.sectionsMk (M := (M.over V).val)
    (fun Z ↦ M.val.map (Z.unop.hom.op) x) fun {Z Z'} g ↦ by
      change M.val.map (g.unop.left.op) (M.val.map (Z.unop.hom.op) x) = _
      rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w]
  left_inv s := by
    ext Z
    change M.val.map (Z.unop.hom.op) (s.val (op (Over.mk (𝟙 V)))) = _
    exact s.property ((Over.homMk Z.unop.hom (by simp) : Z.unop ⟶ Over.mk (𝟙 V))).op
  right_inv x := congr($(M.val.map_id (op V)) x)

/-- The morphism from the free module of rank one to `M` given by a global section `s` of `M`: it
sends a function `y` to `y • s`. -/
noncomputable def uliftUnitHomOfSection (M : _root_.SheafOfModules.{max t r} R) (s : M.sections) :
    (uliftForPresentation.{u, v, r, r, t} (unit R)).val ⟶ M.val :=
  PresheafOfModules.Hom.mk
    (fun X ↦ ModuleCat.ofHom
      { toFun := fun y ↦ (ULift.down y : (R.obj.obj X : Type r)) • s.eval X
        map_add' := fun y y' ↦ add_smul (ULift.down y : (R.obj.obj X : Type r))
          (ULift.down y' : (R.obj.obj X : Type r)) (s.eval X)
        map_smul' := fun a y ↦ mul_smul a (ULift.down y : (R.obj.obj X : Type r)) (s.eval X) })
    (fun {X Y} f ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      exact ((PresheafOfModules.map_smul M.val f (ULift.down y : (R.obj.obj X : Type r))
        (s.eval X)).trans (congrArg _ (PresheafOfModules.sections_property s f))).symm)

/-- The morphisms from the free module of rank one to `M` are the global sections of `M`. -/
noncomputable def uliftUnitHomEquiv (M : _root_.SheafOfModules.{max t r} R) :
    ((uliftForPresentation.{u, v, r, r, t} (unit R)).val ⟶ M.val) ≃ M.sections where
  toFun φ := PresheafOfModules.sectionsMk
    (fun X ↦ φ.app X (ULift.up (1 : (R.obj.obj X : Type r))))
    (fun {X Y} f ↦ (PresheafOfModules.naturality_apply φ f _).symm.trans
      (congrArg (φ.app Y) (ULift.ext (R.obj.map f).hom.map_one)))
  invFun := uliftUnitHomOfSection M
  left_inv φ := by
    apply PresheafOfModules.hom_ext
    intro X
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    have hy : (ULift.down y : (R.obj.obj X : Type r)) •
        (ULift.up (1 : (R.obj.obj X : Type r)) :
          ((uliftForPresentation.{u, v, r, r, t} (unit R)).val.obj X : Type (max t r))) = y :=
      ULift.ext (mul_one (ULift.down y : (R.obj.obj X : Type r)))
    exact (((φ.app X).hom.map_smul _ _).symm).trans (congrArg (fun z ↦ φ.app X z) hy)
  right_inv s := PresheafOfModules.sections_ext _ _ fun X ↦ one_smul _ (s.eval X)

end UliftUnit

end DCAG.SheafOfModules

end
