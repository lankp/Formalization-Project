/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/GrothendieckAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
import Preliminaries.ModulesOnSites.GrothendieckAbelianSmall
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Free presheaves of modules, and Grothendieck abelian categories of modules

Let `C` be a category with a Grothendieck topology and `R` a sheaf of rings on it. The universes of
`C`, of `R` and of the modules are independent, up to the bound that the universe of the modules
contains the others.

## Main definitions

* `DCAG.SheafOfModules.tensorPresheaf`: the presheaf of modules `R ⊗_ℤ F` of an abelian presheaf
  `F`.

## Main results

* `DCAG.SheafOfModules.presheafModulesGrothendieck`, `DCAG.SheafOfModules.sheafModulesGrothendieck`:
  presheaves and sheaves of `R`-modules form Grothendieck abelian categories.

## References

* [Stacks Project, Tag 03DB](https://stacks.math.columbia.edu/tag/03DB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace DCAG.SheafOfModules

section ExtendScalars

universe w v u r

variable {D : Type w} [Category.{v} D] (R : Dᵒᵖ ⥤ RingCat.{r})

/-- The restriction map of the presheaf `R ⊗_ℤ F`. -/
noncomputable def tensorPresheafRestrict (F : Dᵒᵖ ⥤ Ab.{max r u}) {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    (R.obj X ⊗[ℤ] F.obj X) →ₛₗ[(R.map f).hom] (R.obj Y ⊗[ℤ] F.obj Y) where
  toFun := TensorProduct.map (R.map f).hom.toAddMonoidHom.toIntLinearMap
    (F.map f).hom.toIntLinearMap
  map_add' := map_add _
  map_smul' a x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul b x => simp [TensorProduct.smul_tmul', smul_eq_mul]

/-- The restriction map of `R ⊗_ℤ F` sends `a ⊗ x` to the tensor product of the restrictions. -/
lemma tensorPresheafRestrict_tmul (F : Dᵒᵖ ⥤ Ab.{max r u}) {X Y : Dᵒᵖ} (f : X ⟶ Y)
    (a : R.obj X) (x : F.obj X) :
    tensorPresheafRestrict R F f (a ⊗ₜ[ℤ] x) = R.map f a ⊗ₜ[ℤ] F.map f x :=
  TensorProduct.map_tmul _ _ _ _

/-- The presheaf of modules `R ⊗_ℤ F` of an abelian presheaf `F`. -/
noncomputable def tensorPresheaf (F : Dᵒᵖ ⥤ Ab.{max r u}) : PresheafOfModules.{max r u} R where
  obj X := ModuleCat.of (R.obj X) (R.obj X ⊗[ℤ] F.obj X)
  map f := (ModuleCat.semilinearMapAddEquiv (R.map f).hom _ _) (tensorPresheafRestrict R F f)
  map_id X := by
    refine ModuleCat.hom_ext (AlgebraTensorModule.ext fun a x => ?_)
    change tensorPresheafRestrict R F (𝟙 X) (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] x
    simp [tensorPresheafRestrict_tmul]
  map_comp f g := by
    refine ModuleCat.hom_ext (AlgebraTensorModule.ext fun a x => ?_)
    change tensorPresheafRestrict R F (f ≫ g) (a ⊗ₜ[ℤ] x) =
      tensorPresheafRestrict R F g (tensorPresheafRestrict R F f (a ⊗ₜ[ℤ] x))
    simp [tensorPresheafRestrict_tmul]

/-- The restriction maps of the underlying abelian presheaf are those of the presheaf of modules. -/
private lemma presheaf_map_apply {M : PresheafOfModules.{max r u} R} {X Y : Dᵒᵖ} (g : X ⟶ Y)
    (y : M.presheaf.obj X) : M.presheaf.map g y = M.map g y := rfl

/-- The `R`-linear map `R ⊗_ℤ F ⟶ M` of an additive map `F ⟶ M`. -/
noncomputable def tensorPresheafLift {F : Dᵒᵖ ⥤ Ab.{max r u}}
    {M : PresheafOfModules.{max r u} R} (f : F ⟶ M.presheaf) : tensorPresheaf R F ⟶ M where
  app X := ModuleCat.ofHom
    (X := (tensorPresheaf R F).obj X) (Y := M.obj X)
    (AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton (R.obj X) (F.obj X →ₗ[ℤ] M.obj X)
        (f.app X).hom.toIntLinearMap))
  naturality {X Y} g := by
    refine ModuleCat.hom_ext (AlgebraTensorModule.ext fun a x => ?_)
    change R.map g a • f.app Y (F.map g x) = M.map g (a • (show M.obj X from f.app X x))
    rw [PresheafOfModules.map_smul]
    congr 1
    exact (NatTrans.naturality_apply f g x).trans (presheaf_map_apply R g _)

end ExtendScalars

section FreeRepresentable

universe u v t

variable {C : Type u} [Category.{v} C]

/-- The free abelian presheaf on the presheaf represented by `U`. -/
noncomputable abbrev freeRepresentable (U : C) : Cᵒᵖ ⥤ Ab.{max u v t} :=
  yoneda.obj U ⋙ uliftFunctor.{max u v t} ⋙ AddCommGrpCat.free

/-- The morphism from the free abelian presheaf on `U` to `F` that sends `f : V ⟶ U` to the
restriction of `m ∈ F(U)` along `f`. -/
noncomputable def freeRepresentableToPresheaf (U : C) (F : Cᵒᵖ ⥤ Ab.{max u v t})
    (m : F.obj (op U)) : freeRepresentable.{u, v, t} U ⟶ F where
  app point := AddCommGrpCat.ofHom
    (FreeAbelianGroup.lift (fun arrow : ULift.{max u v t} (point.unop ⟶ U) =>
      F.map arrow.down.op m))
  naturality source target arrow := by
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro generator
    change ULift.{max u v t} (source.unop ⟶ U) at generator
    change FreeAbelianGroup.lift
        (fun a : ULift.{max u v t} (target.unop ⟶ U) => F.map a.down.op m)
        (FreeAbelianGroup.map (fun a : ULift.{max u v t} (source.unop ⟶ U) =>
          ULift.up (arrow.unop ≫ a.down)) (FreeAbelianGroup.of generator)) =
      F.map arrow (FreeAbelianGroup.lift
        (fun a : ULift.{max u v t} (source.unop ⟶ U) => F.map a.down.op m)
        (FreeAbelianGroup.of generator))
    refine (congrArg (FreeAbelianGroup.lift _) (FreeAbelianGroup.map_of_apply ..)).trans
      ((FreeAbelianGroup.lift_apply_of ..).trans (Eq.trans ?_
        (congrArg (F.map arrow) (FreeAbelianGroup.lift_apply_of ..)).symm))
    exact ConcreteCategory.congr_hom (F.map_comp generator.down.op arrow) m

/-- The morphism `freeRepresentableToPresheaf U F m` sends `f : V ⟶ U` to the restriction of `m`
along `f`. -/
lemma freeRepresentableToPresheaf_app_of (U : C) (F : Cᵒᵖ ⥤ Ab.{max u v t})
    (m : F.obj (op U)) (point : Cᵒᵖ) (arrow : ULift.{max u v t} (point.unop ⟶ U)) :
    (freeRepresentableToPresheaf.{u, v, t} U F m).app point (FreeAbelianGroup.of arrow) =
      F.map arrow.down.op m :=
  FreeAbelianGroup.lift_apply_of _ _

end FreeRepresentable

section Grothendieck

universe u v r t

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- Abelian presheaves have a sheafification in every universe that contains the site. -/
instance coefficientSheafification [UnivLE.{u, t}] [UnivLE.{v, t}] : HasSheafify J Ab.{t} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{t, v, u} J

/-- Sheafification inverts exactly the locally bijective maps, in every universe that contains the
site. -/
instance coefficientLocallyBijective [UnivLE.{u, t}] [UnivLE.{v, t}] :
    J.WEqualsLocallyBijective Ab.{t} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v, t, u, t + 1, t} J

variable (Rp : Cᵒᵖ ⥤ RingCat.{r})

/-- Every `m ∈ M(U)` is the image of the generator under a morphism from the free presheaf of
modules on `U` to `M`. -/
lemma exists_tensorPresheafLift_eval (U : C) (M : PresheafOfModules.{max u v r t} Rp)
    (m : M.obj (op U)) :
    ∃ a : tensorPresheaf.{u, v, max u v t, r} Rp (freeRepresentable.{u, v, max r t} U) ⟶ M,
      a.app (op U) ((1 : Rp.obj (op U)) ⊗ₜ[ℤ]
        (FreeAbelianGroup.of (ULift.up (𝟙 U)) :
          (freeRepresentable.{u, v, max r t} U).obj (op U))) = m := by
  refine ⟨tensorPresheafLift.{u, v, max u v t, r} Rp
    (freeRepresentableToPresheaf.{u, v, max r t} U M.presheaf m), ?_⟩
  change (1 : Rp.obj (op U)) •
    (freeRepresentableToPresheaf.{u, v, max r t} U M.presheaf m).app (op U)
      (FreeAbelianGroup.of (ULift.up (𝟙 U))) = m
  rw [one_smul]
  exact (freeRepresentableToPresheaf_app_of.{u, v, max r t} U M.presheaf m (op U)
    (ULift.up (𝟙 U))).trans (ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) m)

/-- Presheaves of modules form a Grothendieck abelian category. -/
@[sga "3 I 3.2.1" "more general", sga "3 I 5.2" "special case"]
theorem presheafModulesGrothendieck :
    IsGrothendieckAbelian.{max u v r t} (PresheafOfModules.{max u v r t} Rp) :=
  Small.isGrothendieckAbelian_presheafOfModules.{u, max u v r t, v, r} Rp

/-- Sheaves of modules form a Grothendieck abelian category. -/
theorem sheafModulesGrothendieck (R : Sheaf J RingCat.{r}) :
    IsGrothendieckAbelian.{max u v r t} (SheafOfModules.{max u v r t} R) :=
  Small.isGrothendieckAbelian_sheafOfModules.{u, max u v r t, v, r} R

end Grothendieck

end DCAG.SheafOfModules

end
