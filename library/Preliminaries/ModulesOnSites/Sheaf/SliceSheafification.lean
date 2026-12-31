/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence

/-!
# Sheafification of presheaves of modules and restriction to a slice

Let `U` be an object of a site with a sheaf of rings.

## Main definitions

* `DCAG.SheafOfModules.SliceSheafification.sheafifyOverIso`: sheafification of presheaves of modules
  commutes with restriction to the slice over `U`.

## References

* [Stacks Project, Tag 00XB](https://stacks.math.columbia.edu/tag/00XB) — the localized site `C/U`.
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
-/

@[expose] public section

open CategoryTheory Limits

universe w t v u

namespace DCAG.SheafOfModules.SliceSheafification

section Uniqueness

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {Rs : Sheaf J RingCat.{t}} (α : R₀ ⟶ Rs.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A locally bijective morphism from a presheaf of modules into (the restriction of scalars of) a
sheaf of modules exhibits the latter as the sheafification of the former. -/
theorem isIso_sheafificationHomEquiv_symm {P : PresheafOfModules.{w} R₀}
    {T : SheafOfModules.{w} Rs}
    (u : P ⟶ (SheafOfModules.forget Rs ⋙ PresheafOfModules.restrictScalars α).obj T)
    (hinj : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf R₀).map u))
    (hsurj : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf R₀).map u)) :
    IsIso ((PresheafOfModules.sheafificationHomEquiv α).symm u) := by
  have := hinj
  have := hsurj
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{w} Rs),
    PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm]
  have h : IsIso ((presheafToSheaf J AddCommGrpCat.{w}).map
      ((PresheafOfModules.toPresheaf R₀).map u)) :=
    (J.W_iff _).1 (J.W_of_isLocallyBijective _)
  exact DCAG.TensorCoherence.isIso_homEquiv_symm _ _ h

end Uniqueness

section Slice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{t}) (U : C)

/-- The restriction of presheaves of modules to the slice over `U`. -/
noncomputable abbrev presheafOverFunctor :
    PresheafOfModules.{w} R.obj ⥤ PresheafOfModules.{w} (R.over U).obj :=
  PresheafOfModules.pushforward.{w} (F := Over.forget U) (𝟙 (R.over U).obj)

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (P : PresheafOfModules.{w} R.obj)

/-- The sheafification unit `P ⟶ P^#` restricted to the slice site over `U`, as a morphism of
presheaves of `R|_U`-modules. -/
noncomputable def restrictedUnit :
    (presheafOverFunctor.{w} R U).obj P ⟶
      (PresheafOfModules.restrictScalars (𝟙 (R.over U).obj)).obj
        (((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P).over U).val where
  app V := ((PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R.obj)).unit.app P).app
    ((Over.forget U).op.obj V)
  naturality f := ((PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R.obj)).unit.app P).naturality
    ((Over.forget U).op.map f)

/-- The restricted sheafification unit at the level of the underlying presheaves of abelian groups.
-/
noncomputable def overToSheafify :
    ((presheafOverFunctor.{w} R U).obj P).presheaf ⟶
      (PresheafOfModules.toPresheaf (R.over U).obj).obj
        (((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P).over U).val :=
  (PresheafOfModules.toPresheaf (R.over U).obj).map (restrictedUnit.{w} R U P)

/-- `overToSheafify` is the whiskering of the sheafification unit along `Over.forget U`. -/
theorem overToSheafify_eq : overToSheafify.{w} R U P =
    Functor.whiskerLeft (Over.forget U).op (CategoryTheory.toSheafify J P.presheaf) :=
  rfl

/-- The restricted sheafification unit is locally surjective: `Over.forget U` is cocontinuous,
so local surjectivity restricts to the slice site. -/
theorem isLocallySurjective_overToSheafify :
    Presheaf.IsLocallySurjective (J.over U) (overToSheafify.{w} R U P) := by
  rw [overToSheafify_eq]
  exact Presheaf.isLocallySurjective_whisker (J.over U) J (Over.forget U) _

/-- The restricted sheafification unit is locally injective. -/
theorem isLocallyInjective_overToSheafify :
    Presheaf.IsLocallyInjective (J.over U) (overToSheafify.{w} R U P) := by
  rw [overToSheafify_eq]
  exact Presheaf.isLocallyInjective_whisker (J.over U) J (Over.forget U) _

variable [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The canonical morphism from the sheafification of the restriction of `P` to the restriction of
the sheafification of `P`. -/
noncomputable def sheafifyOverHom :
    (PresheafOfModules.sheafification.{w} (𝟙 (R.over U).obj)).obj
        ((presheafOverFunctor.{w} R U).obj P) ⟶
      ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P).over U :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (R.over U).obj)).symm (restrictedUnit.{w} R U P)

/-- The comparison morphism `sheafifyOverHom` is an isomorphism. -/
instance isIso_sheafifyOverHom : IsIso (sheafifyOverHom.{w} R U P) :=
  isIso_sheafificationHomEquiv_symm.{w} (R₀ := (R.over U).obj) (Rs := R.over U)
    (P := (presheafOverFunctor.{w} R U).obj P)
    (T := ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P).over U)
    (𝟙 (R.over U).obj) (restrictedUnit.{w} R U P)
    (isLocallyInjective_overToSheafify.{w} R U P) (isLocallySurjective_overToSheafify.{w} R U P)

/-- Sheafification of presheaves of modules commutes with restriction to a slice site. -/
noncomputable def sheafifyOverIso :
    (PresheafOfModules.sheafification.{w} (𝟙 (R.over U).obj)).obj
        ((presheafOverFunctor.{w} R U).obj P) ≅
      ((PresheafOfModules.sheafification.{w} (𝟙 R.obj)).obj P).over U :=
  asIso (sheafifyOverHom.{w} R U P)

end Slice

end DCAG.SheafOfModules.SliceSheafification

end
