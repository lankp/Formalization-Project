/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Preliminaries.DerivedCategories.Absolute
import Preliminaries.DerivedCategories.Shift.ComputesShift

/-!
# Derived Hom along a ring homomorphism, for arbitrary derived categories

For a homomorphism of rings `f : A → B`, the functor `Hom_A(B, -)` from `A`-modules to `B`-modules
is right adjoint to the restriction of scalars. So is its right derived functor
`RHom_A(B, -) : D(A) ⥤ D(B)` to the restriction of scalars `D(B) ⥤ D(A)`.

`Dualizing.derivedHom` is this functor for the standard derived categories. Here `D(A)` and `D(B)`
are arbitrary localizations.

## Main definitions

* `Dualizing.AnyModel.derivedHom`: the functor `RHom_A(B, -)`.

## Main results

* `Dualizing.AnyModel.restrictScalarsDerived_adj_derivedHom`: it is right adjoint to the
  restriction of scalars.

## References

* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

-- The functor `Hom_A(B, -)` is additive in all universes.
attribute [local instance] Dualizing.instAdditiveModuleCatCoextendScalars_preliminaries

universe u v u' w w'

namespace Dualizing.AnyModel

/-- Every complex of `A`-modules has a quasi-isomorphism into a K-injective complex. -/
private theorem exists_isKInjective_quasiIso {A : Type u} [Ring A]
    (K : CochainComplex (ModuleCat.{max v u} A) ℤ) :
    ∃ (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f :=
  have : EnoughInjectives (ModuleCat.{max v u} A) := ModuleCat.enoughInjectives.{v, u} A
  let ⟨I, q, hq, hI⟩ := CochainComplex.exists_quasiIso_isKInjective K
  ⟨I, q, hI, hq⟩

/-- Every complex has a quasi-isomorphism into a complex `I` such that the morphisms into `I` are
the same in the homotopy category and in the derived category. -/
private theorem exists_quasiIso_Qh_map_bijective {A : Type u} [Ring A]
    [HasDerivedCategory.{w} (ModuleCat.{max v u} A)]
    (M : HomotopyCategory (ModuleCat.{max v u} A) (ComplexShape.up ℤ)) :
    ∃ (I : HomotopyCategory (ModuleCat.{max v u} A) (ComplexShape.up ℤ)) (s : M ⟶ I),
      HomotopyCategory.quasiIso _ (ComplexShape.up ℤ) s ∧ ∀ N, Function.Bijective
        (DerivedCategory.Qh.map : (N ⟶ I) → (DerivedCategory.Qh.obj N ⟶ _)) := by
  obtain ⟨M, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  obtain ⟨J, q, _, hq⟩ := exists_isKInjective_quasiIso.{u, v} M
  exact ⟨_, (HomotopyCategory.quotient _ _).map q,
    (HomotopyCategory.quotient_map_mem_quasiIso_iff q).2 hq,
    fun N ↦ CochainComplex.IsKInjective.Qh_map_bijective N J⟩

/-- The functor `Hom_A(B, -)` has a pointwise right derived functor with values in `D(B)`. -/
theorem coextendScalars_hasPointwiseRightDerivedFunctor {A : Type u} {B : Type u'}
    [Ring A] [Ring B] [HasDerivedCategory.{w'} (ModuleCat.{max v u u'} B)] (f : A →+* B) :
    ((ModuleCat.coextendScalars.{u, u', max v u u'} f).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{max v u u'} A) (.up ℤ)) :=
  (hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      max v u u', w', max v u u', max (u + 1) (v + 1) (u' + 1),
      max (u + 1) (v + 1) (u' + 1), max (u + 1) (v + 1) (u' + 1)} _
    exists_isKInjective_quasiIso.{u, max v u'}).1

variable {A : Type u} {B : Type u'} [Ring A] [Ring B]
  [HasDerivedCategory.{w} (ModuleCat.{max v u u'} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{max v u u'} B)]

/-- The functor `RHom_A(B, -) : D(A) ⥤ D(B)` of a ring homomorphism `f : A → B`. -/
noncomputable def derivedHom (f : A →+* B) :
    DerivedCategory (ModuleCat.{max v u u'} A) ⥤ DerivedCategory (ModuleCat.{max v u u'} B) :=
  have := coextendScalars_hasPointwiseRightDerivedFunctor.{u, v, u', w'} f
  ((ModuleCat.coextendScalars.{u, u', max v u u'} f).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (ModuleCat.{max v u u'} A) (ComplexShape.up ℤ))

/-- **Stacks, Tag 0A70.** Let `f : A → B` be a homomorphism of rings. The functor
`RHom_A(B, -) : D(A) ⥤ D(B)` is right adjoint to the restriction of scalars `D(B) ⥤ D(A)`. -/
@[stacks 0A70]
theorem restrictScalarsDerived_adj_derivedHom (f : A →+* B) :
    Nonempty ((ModuleCat.restrictScalars.{max v u u'} f).mapDerivedCategory ⊣
      derivedHom.{u, v, u', w, w'} f) := by
  let G := ModuleCat.restrictScalars.{max v u u'} f
  let F := (ModuleCat.coextendScalars.{u, u', max v u u'} f).mapHomotopyCategory (.up ℤ) ⋙
    DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (ModuleCat.{max v u u'} A) (.up ℤ)
  let W' := HomotopyCategory.quasiIso (ModuleCat.{max v u u'} B) (.up ℤ)
  have := coextendScalars_hasPointwiseRightDerivedFunctor.{u, v, u', w'} f
  let β : F ⟶ DerivedCategory.Qh ⋙ derivedHom.{u, v, u', w, w'} f :=
    F.totalRightDerivedUnit DerivedCategory.Qh W
  have : (derivedHom.{u, v, u', w, w'} f).IsRightDerivedFunctor β W :=
    inferInstanceAs ((F.totalRightDerived DerivedCategory.Qh W).IsRightDerivedFunctor β W)
  have : G.mapDerivedCategory.IsLeftDerivedFunctor G.mapDerivedCategoryFactorsh.hom W' :=
    isLeftDerivedFunctor_of_inverts _ _ G.mapDerivedCategoryFactorsh
  have := isRightDerivedFunctor_comp_of_coresolutions W β G.mapDerivedCategory
    exists_quasiIso_Qh_map_bijective.{u, max v u', w}
  have hG := Functor.isInvertedBy_mapHomotopyCategory_comp_Qh G
  have := (isLeftDerivedFunctor_iff_of_inverts
    (G.mapDerivedCategory ⋙ derivedHom.{u, v, u', w, w'} f)
    ((Functor.associator _ _ _).inv ≫ whiskerRight G.mapDerivedCategoryFactorsh.hom _)
    (MorphismProperty.IsInvertedBy.of_comp W' _ hG _)).2 inferInstance
  exact ⟨(Adjunction.mapHomotopyCategoryAdjunction
    (ModuleCat.restrictCoextendScalarsAdj.{max v u u'} f) (.up ℤ)).derived W' W
      G.mapDerivedCategoryFactorsh.hom β⟩

end Dualizing.AnyModel
