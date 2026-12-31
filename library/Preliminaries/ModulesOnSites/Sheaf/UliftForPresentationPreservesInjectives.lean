/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/UliftForPresentationPreservesInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroUnitULift
public import Preliminaries.ModulesOnSites.Sheaf.SeparatorUnivLE
public import Preliminaries.ModulesOnSites.Sheaf.UliftForPresentationSmallSections
public import Preliminaries.SitesAndSheaves.UniverseLiftSeparator
public import SchemeTheory.Descent.SectionUniverseLift

/-!
# The lift to a larger universe preserves injective sheaves of modules
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe z u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{r})

section Injective

variable [HasWeakSheafify J AddCommGrpCat.{max t m}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max t m}]
  [IsGrothendieckAbelian.{z} (SheafOfModules.{max t m} R)]

/-- If the lift of `G` is a separator, then the lift of an injective sheaf of modules is injective.
-/
theorem injective_uliftForPresentation_of_isSeparator {G : SheafOfModules.{m} R}
    (hG : IsSeparator (uliftForPresentation.{u, v, r, m, t} G))
    (I : SheafOfModules.{m} R) [Injective I] :
    Injective (uliftForPresentation.{u, v, r, m, t} I) := by
  rw [injective_iff_rlp_monomorphisms_zero,
    ← IsGrothendieckAbelian.generatingMonomorphisms_rlp hG]
  rintro A B i ⟨T⟩
  obtain ⟨T', i', _, e, he⟩ := exists_iso_uliftForPresentationMap_of_mono T.arrow
  have key : HasLiftingProperty (uliftForPresentationMap.{u, v, r, m, t} i')
      (0 : uliftForPresentation.{u, v, r, m, t} I ⟶ 0) := by
    refine ⟨fun {f g} sq ↦ ?_⟩
    let l := uliftForPresentationMap.{u, v, r, m, t}
      (Injective.factorThru (uliftForPresentationMapDown f) i')
    have hl : uliftForPresentationMap.{u, v, r, m, t} i' ≫ l = f := by
      rw [← uliftForPresentationMap_comp, Injective.comp_factorThru]
      exact uliftForPresentationMap_down f
    exact ⟨⟨⟨l, hl, (isZero_zero _).eq_of_tgt _ _⟩⟩⟩
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.isoMk e (Iso.refl _) (he.trans (Category.comp_id _).symm)) _).1 key

end Injective

section Separator

open DCAG.SheafOfModules

attribute [local instance] siteHasSheafify siteWEqualsLocallyBijective

/-- The extension by zero of `O_U` in the larger universe is a lift. -/
theorem extensionByZeroUnit_mem_essImage_uliftForPresentationFunctor
    [HasWeakSheafify J AddCommGrpCat.{max v r}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max v r}] (U : C) :
    (uliftForPresentationFunctor.{u, v, r, max v r, max u v r t} (R := R)).essImage
      (extensionByZeroUnit.{u, v, r, t} R U) := by
  have := isLocallyInjective_id_structure.{u, v, r} (R := R)
  have := isLocallySurjective_id_structure.{u, v, r} (R := R)
  let e : (presheafULift.{max u v r t} R.obj).obj (extensionByZeroUnitPresheafBase R.obj U) ≅
      (extensionByZeroUnitPresheafBase R.obj U).uliftSections.{max u v r t} :=
    PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (fun _ _ _ ↦ rfl)
  exact ⟨(PresheafOfModules.sheafification.{max v r} (𝟙 R.obj)).obj
      (extensionByZeroUnitPresheafBase R.obj U),
    ⟨(PresheafOfModules.sheafificationUliftObjIso.{u, v, r, max v r, max u v r t}
        (𝟙 R.obj) (extensionByZeroUnitPresheafBase R.obj U)).symm ≪≫
      (PresheafOfModules.sheafification.{max u v r t} (𝟙 R.obj)).mapIso e.symm ≪≫
      extensionByZeroUnitULiftIso.{u, v, r, t} R U⟩⟩

/-- The extensions by zero of the `O_U` separate sheaves of modules. -/
theorem isSeparating_ofObj_extensionByZeroUnit :
    (ObjectProperty.ofObj (extensionByZeroUnit.{u, v, r, t} R)).IsSeparating := by
  intro M N f g h
  ext X x
  have hx := congrArg (extensionByZeroUnitHomEquiv.{u, v, r, t} R X.unop N)
    (h _ ⟨X.unop⟩ ((extensionByZeroUnitHomEquiv.{u, v, r, t} R X.unop M).symm x))
  rwa [extensionByZeroUnitHomEquiv_naturality, extensionByZeroUnitHomEquiv_naturality,
    Equiv.apply_symm_apply] at hx

variable [HasSheafify J AddCommGrpCat.{max v r}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max v r}]

/-- The lift of a separator is a separator. -/
theorem isSeparator_uliftForPresentation_of_isSeparator {G : SheafOfModules.{max v r} R}
    (hG : IsSeparator G) :
    IsSeparator (uliftForPresentation.{u, v, r, max v r, max u v r t} G) := by
  refine (uliftForPresentationFunctor.{u, v, r, max v r, max u v r t}
    (R := R)).isSeparator_obj_of_isSeparating (fun {A S} i hi ↦ ?_)
    (isSeparating_ofObj_extensionByZeroUnit.{u, v, r, t} R) ?_ hG
  · let i₀ : S ⟶ uliftForPresentation.{u, v, r, max v r, max u v r t} A := i
    have : Mono i₀ := hi
    obtain ⟨S', i', _, e, he⟩ := exists_iso_uliftForPresentationMap_of_mono i₀
    exact ⟨S', i', e, he⟩
  · rintro _ ⟨U⟩
    exact extensionByZeroUnit_mem_essImage_uliftForPresentationFunctor.{u, v, r, t} R U

/-- The lift to a larger universe preserves injective sheaves of modules. -/
theorem uliftForPresentationFunctor_preservesInjectiveObjects
    [HasSeparator (SheafOfModules.{max v r} R)] :
    (uliftForPresentationFunctor.{u, v, r, max v r, max u v r t} (R := R)).PreservesInjectiveObjects
    where
  injective_obj {I} _ := by
    have : IsGrothendieckAbelian.{max u v r t} (SheafOfModules.{max u v r t} R) :=
      isGrothendieckAbelian_of_univLE.{max u v r t, v, u, r} R
    exact injective_uliftForPresentation_of_isSeparator.{max u v r t, u, v, r, max v r,
      max u v r t} R (isSeparator_uliftForPresentation_of_isSeparator.{u, v, r, t} R
        (isSeparator_separator _)) I

end Separator

end SheafOfModules
