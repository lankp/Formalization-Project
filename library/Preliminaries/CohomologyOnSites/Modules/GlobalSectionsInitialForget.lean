/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/GlobalSectionsInitialForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsCorepresentable
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear

/-!
# Global sections of sheaves of modules on a site with a terminal object

Let `O` be a sheaf of rings on a site `C` and `X` a terminal object of `C`, that is, an initial
object of `Cᵒᵖ`. The global sections of a sheaf of `O`-modules are its sections over `X`. The
universes of the site, of the rings and of the modules are independent.

## Main definitions

* `DCAG.Cohomology.SiteModules.globalSectionsEquivOfIsInitial`: the bijection `Γ(C, M) ≃ M(X)`.
* `DCAG.Cohomology.SiteModules.globalSectionsFunctorForgetIsoEvaluation`: the same as an isomorphism
  of functors to abelian groups.
* `DCAG.Cohomology.SiteModules.globalSectionsLinearEquivOfIsInitial`: the same as an isomorphism of
  modules over a ring that acts through global sections of `O`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r w

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{r})

/-- If `X` is an initial object of `Cᵒᵖ`, then the global sections of a sheaf of modules are its
sections over `X`. -/
def globalSectionsEquivOfIsInitial (M : SheafOfModules.{w} O) (X : Cᵒᵖ) (hX : IsInitial X) :
    GlobalSections O M ≃ M.val.obj X :=
  Equiv.ofBijective (fun s ↦ s.eval X) (by
    refine ⟨fun s t h ↦ Subtype.ext (funext fun Y ↦ ?_),
      fun a ↦ ⟨M.val.sectionsMk (fun Y ↦ M.val.map (hX.to Y) a) fun Y Z f ↦ ?_, ?_⟩⟩
    · exact (s.2 (hX.to Y)).symm.trans ((congrArg (M.val.map (hX.to Y)) h).trans (t.2 (hX.to Y)))
    · rw [← PresheafOfModules.map_comp_apply, hX.hom_ext (hX.to Y ≫ f) (hX.to Z)]
    · change M.val.map (hX.to X) a = a
      rw [hX.hom_ext (hX.to X) (𝟙 X)]
      exact ConcreteCategory.congr_hom (M.val.map_id X) a)

/-- If `X` is an initial object of `Cᵒᵖ`, then the functor of global sections is that of the
sections over `X`, as functors to abelian groups and up to the universe. -/
def globalSectionsFunctorForgetIsoEvaluation (X : Cᵒᵖ) (hX : IsInitial X) :
    globalSectionsFunctor.{u, v, r, w} O ⋙
        forget₂ (ModuleCat.{max u w} ↥(GlobalSectionRing O)) AddCommGrpCat.{max u w} ≅
      SheafOfModules.evaluation.{w} O X ⋙ forget₂ (ModuleCat.{w} (O.obj.obj X)) AddCommGrpCat.{w} ⋙
        AddCommGrpCat.uliftFunctor.{max u w, w} :=
  NatIso.ofComponents
    (fun M ↦ AddEquiv.toAddCommGrpIso
      { (globalSectionsEquivOfIsInitial O M X hX).trans Equiv.ulift.symm with
        map_add' := fun _ _ ↦ rfl })
    (fun _ ↦ rfl)

variable {A : Type*} [CommRing A]

/-- If `X` is an initial object of `Cᵒᵖ` and a ring `A` acts through a homomorphism to `Γ(C, O)`,
then `globalSectionsEquivOfIsInitial` is `A`-linear. -/
def globalSectionsLinearEquivOfIsInitial (M : SheafOfModules.{w} O) (X : Cᵒᵖ) (hX : IsInitial X)
    (ρ : A →+* ↥(GlobalSectionRing O)) (σ : A →+* O.obj.obj X)
    (hρσ : (globalSectionEval O X).comp ρ = σ) :
    letI := Module.compHom (GlobalSections O M) ρ
    letI := Module.compHom (M.val.obj X : Type _) σ
    GlobalSections O M ≃ₗ[A] (M.val.obj X : Type _) :=
  letI := Module.compHom (GlobalSections O M) ρ
  letI := Module.compHom (M.val.obj X : Type _) σ
  { globalSectionsEquivOfIsInitial O M X hX with
    map_add' _ _ := rfl
    map_smul' a s := congrArg (· • s.eval X) (RingHom.congr_fun hρσ a) }

end DCAG.Cohomology.SiteModules

end
