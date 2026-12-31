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
public import Preliminaries.ModulesOnSites.TensorPresheaf
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
import Preliminaries.ModulesOnSites.GrothendieckAbelianSmall
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Free presheaves of modules, and Grothendieck abelian categories of modules

Let `C` be a category with a Grothendieck topology and `R` a sheaf of rings on it. The universes of
`C`, of `R` and of the modules are independent, up to the bound that the universe of the modules
contains the others.

## Main results

* `DCAG.SheafOfModules.presheafModulesGrothendieck`, `DCAG.SheafOfModules.sheafModulesGrothendieck`:
  presheaves and sheaves of `R`-modules form Grothendieck abelian categories.

## References

* [Stacks Project, Tag 03DB](https://stacks.math.columbia.edu/tag/03DB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace DCAG.SheafOfModules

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
    ∃ a : PresheafOfModules.tensorPresheaf.{max u v t} Rp (freeRepresentable.{u, v, max r t} U) ⟶ M,
      a.app (op U) ((1 : Rp.obj (op U)) ⊗ₜ[ℤ]
        (FreeAbelianGroup.of (ULift.up (𝟙 U)) :
          (freeRepresentable.{u, v, max r t} U).obj (op U))) = m := by
  refine ⟨PresheafOfModules.tensorPresheafLift.{max u v t} Rp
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
