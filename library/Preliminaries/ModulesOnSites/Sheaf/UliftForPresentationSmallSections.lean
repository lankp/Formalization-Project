/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UliftForPresentationSmallSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Module.Shrink
public import Preliminaries.Categories.Pullback
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlatComp
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Descent
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.ModulesOnSites.Presheaf.Tensor
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.FaithfullyFlatDescent
public import Preliminaries.SetTheory.EssentiallySmallSchemes
public import Preliminaries.Topology.Separation.IsolatedPoint
public import SchemeTheory.Descent.SectionUniverseLiftColimits

/-!
# Sheaves of modules with small sections
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

section Shrink

variable (S : SheafOfModules.{max t m} R) [hS : ∀ X, Small.{m} (S.val.obj X)]

/-- The sections of `S` over `X` in the smaller universe. -/
abbrev shrinkSectionsEquiv (X : Cᵒᵖ) : Shrink.{m} (S.val.obj X) ≃ₗ[R.obj.obj X] S.val.obj X :=
  Shrink.linearEquiv (R.obj.obj X) (S.val.obj X)

/-- The restrictions of `S` on the sections in the smaller universe. -/
def shrinkSectionsRestrict {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    Shrink.{m} (S.val.obj X) →ₛₗ[(R.obj.map f).hom] Shrink.{m} (S.val.obj Y) :=
  ((shrinkSectionsEquiv S Y).symm.toLinearMap.comp (S.val.restrictₛₗ f)).comp
    (shrinkSectionsEquiv S X).toLinearMap

/-- `shrinkSectionsRestrict` is the restriction of `S`. -/
lemma shrinkSectionsRestrict_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : Shrink.{m} (S.val.obj X)) :
    shrinkSectionsRestrict S f x =
      (shrinkSectionsEquiv S Y).symm (S.val.restrictₛₗ f (shrinkSectionsEquiv S X x)) := rfl

/-- The presheaf of modules `X ↦ S(X)` in the smaller universe. -/
def shrinkSectionsPresheaf : PresheafOfModules.{m} R.obj where
  obj X := ModuleCat.of (R.obj.obj X) (Shrink.{m} (S.val.obj X))
  map {X Y} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (R.obj.map f).hom).obj
      (ModuleCat.of (R.obj.obj Y) (Shrink.{m} (S.val.obj Y))))
    { toFun := shrinkSectionsRestrict S f
      map_add' := map_add _
      map_smul' := fun a x ↦ (shrinkSectionsRestrict S f).map_smulₛₗ a x }
  map_id X := by
    ext x
    change shrinkSectionsRestrict S (𝟙 X) x = x
    rw [shrinkSectionsRestrict_apply, S.val.restrictₛₗ_id_apply]
    exact (shrinkSectionsEquiv S X).symm_apply_apply x
  map_comp f g := by
    ext x
    change shrinkSectionsRestrict S (f ≫ g) x =
      shrinkSectionsRestrict S g (shrinkSectionsRestrict S f x)
    simp only [shrinkSectionsRestrict_apply, LinearEquiv.apply_symm_apply,
      S.val.restrictₛₗ_comp_apply]

/-- Raising the universe of `shrinkSectionsPresheaf S` gives `S`. -/
def uliftShrinkSectionsPresheafIso :
    (shrinkSectionsPresheaf S).uliftSections.{t} ≅ S.val :=
  PresheafOfModules.isoMk
    (fun X ↦ (ULift.moduleEquiv.trans (shrinkSectionsEquiv S X)).toModuleIso)
    (fun X Y f ↦ by
      ext x
      change shrinkSectionsEquiv S Y (shrinkSectionsRestrict S f
          (ULift.down (x : ULift.{t} (Shrink.{m} (S.val.obj X))))) =
        S.val.restrictₛₗ f (shrinkSectionsEquiv S X
          (ULift.down (x : ULift.{t} (Shrink.{m} (S.val.obj X)))))
      rw [shrinkSectionsRestrict_apply, LinearEquiv.apply_symm_apply])

/-- The sheaf of modules `X ↦ S(X)` in the smaller universe. -/
def shrinkSections : SheafOfModules.{m} R where
  val := shrinkSectionsPresheaf S
  isSheaf := Presheaf.isSheaf_of_isSheaf_comp J _ AddCommGrpCat.uliftFunctor.{t}
    ((Presheaf.isSheaf_of_iso_iff
      ((PresheafOfModules.toPresheaf R.obj).mapIso (uliftShrinkSectionsPresheafIso S))).2 S.isSheaf)

/-- Raising the universe of `shrinkSections S` gives `S`. -/
def uliftForPresentationShrinkSectionsIso :
    uliftForPresentation.{u, v, r, m, t} (shrinkSections S) ≅ S :=
  (fullyFaithfulForget R).preimageIso (uliftShrinkSectionsPresheafIso S)

end Shrink

/-- If `S` embeds into a sheaf of modules with sections in `Type m`, then its sections are
`m`-small. -/
theorem small_sections_of_mono {Y : SheafOfModules.{m} R} {S : SheafOfModules.{max t m} R}
    (i : S ⟶ uliftForPresentation.{u, v, r, m, t} Y) [Mono i] (X : Cᵒᵖ) :
    Small.{m} (S.val.obj X) := by
  refine small_of_injective (f := fun x : S.val.obj X ↦ ((i.val.app X).hom x).down) ?_
  intro x y h
  exact PresheafOfModules.injective_of_mono ((forget R).map i) X (ULift.ext h)

/-- A monomorphism `S ⟶ Y`, where `Y` has sections in `Type m`, comes from a monomorphism `S' ⟶ Y`
of sheaves of modules with sections in `Type m`. -/
theorem exists_iso_uliftForPresentationMap_of_mono {Y : SheafOfModules.{m} R}
    {S : SheafOfModules.{max t m} R} (i : S ⟶ uliftForPresentation.{u, v, r, m, t} Y) [Mono i] :
    ∃ (S' : SheafOfModules.{m} R) (i' : S' ⟶ Y) (_ : Mono i')
      (e : uliftForPresentation.{u, v, r, m, t} S' ≅ S),
      e.hom ≫ i = uliftForPresentationMap.{u, v, r, m, t} i' := by
  have := small_sections_of_mono i
  let e := uliftForPresentationShrinkSectionsIso.{u, v, r, m, t} S
  refine ⟨shrinkSections S, uliftForPresentationMapDown (e.hom ≫ i), ?_, e,
    (uliftForPresentationMap_down _).symm⟩
  refine (uliftForPresentationFunctor.{u, v, r, m, t} (R := R)).mono_of_mono_map ?_
  change Mono (uliftForPresentationMap.{u, v, r, m, t} _)
  rw [uliftForPresentationMap_down]
  infer_instance

end SheafOfModules
