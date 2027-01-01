/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/LerayForUnboundedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.ModulesOnSites.Sites.Cohomology.Localization.DerivedDirectImageAndRestriction

/-!
# Derived sections of the derived direct image

Let `F : A ⥤ B` and `G : B ⥤ C` be additive functors with `A` and `B` Grothendieck abelian. If the
comparison `G ⟶ RG` is an isomorphism at `F(I)` for every K-injective complex `I`, then
`RG ∘ RF ≅ R(G ∘ F)`. For a morphism of ringed sites `f : (C, O_C) ⟶ (D, O_D)` given by the functor
`u : D ⥤ C` this gives `RΓ(V, -) ∘ Rf_* ≅ RΓ(u(V), -)`, if `f_*` preserves K-injective complexes.
This holds for `f` flat.

## Main definitions

* `ComputesSecond`: the condition on `F` and `G`.
* `derivedCompIsoOfComputes`: the isomorphism `RG ∘ RF ≅ R(G ∘ F)`.
* `derivedSectionsOverObjectPushforwardIso`: the isomorphism `RΓ(V, -) ∘ Rf_* ≅ RΓ(u(V), -)`, if the
  complexes `f_* I` compute `RΓ(V, -)`.
* `derivedSectionsOverObjectPushforwardIsoOfKInjective`: the same, if `f_*` preserves K-injective
  complexes.

## Main results

* `isKInjective_pushforwardTopos_of_flat`: the direct image along a flat morphism preserves
  K-injective complexes.

## References

* [Stacks Project, Tag 0D6H](https://stacks.math.columbia.edu/tag/0D6H)
* [Stacks Project, Tag 093Y](https://stacks.math.columbia.edu/tag/093Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.Cohomology.Localization

namespace DCAG.Cohomology.LerayUnbounded

universe u v w u₁ u₂ u₃ v₁ v₂ v₃ wA wB wC wGB

section General

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{wA} A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  [IsGrothendieckAbelian.{wGB} B] [HasDerivedCategory.{wB} B] {C : Type u₃} [Category.{v₃} C]
  [Abelian C] [HasDerivedCategory.{wC} C]

/-- The comparison of an additive functor `F`, applied in each degree, with its right derived
functor. -/
noncomputable abbrev totalDerivedUnit (F : A ⥤ B) [F.Additive] :
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ DerivedFunctor.totalRightDerived F :=
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
    DerivedCategory.Qh (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))

/-- The composite `G ∘ F ⟶ RG ∘ F ⟶ RG ∘ RF` of the comparisons of two additive functors. -/
noncomputable def derivedCompUnit (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive] :
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⟶
      DerivedCategory.Qh ⋙
        (DerivedFunctor.totalRightDerived F ⋙ DerivedFunctor.totalRightDerived G) :=
  Functor.whiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ)) (totalDerivedUnit G) ≫
    Functor.whiskerRight (totalDerivedUnit F) (DerivedFunctor.totalRightDerived G)

/-- For every K-injective complex `I`, the complex `F(I)` computes the right derived functor of
`G`: the comparison `G(F(I)) ⟶ RG(F(I))` is an isomorphism. -/
abbrev ComputesSecond (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive] : Prop :=
  ∀ (I : CochainComplex A ℤ), I.IsKInjective →
    IsIso ((totalDerivedUnit G).app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))

/-- If the complexes `F(I)` compute `RG`, then `RG ∘ RF` is a right derived functor of `G ∘ F`. -/
theorem isRightDerivedFunctor_derivedCompUnit_of_computes (F : A ⥤ B) [F.Additive] (G : B ⥤ C)
    [G.Additive] (hG : ComputesSecond F G) :
    (DerivedFunctor.totalRightDerived F ⋙
        DerivedFunctor.totalRightDerived G).IsRightDerivedFunctor (derivedCompUnit F G)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
  isRightDerivedFunctor_comp_of_kInjectives _ _ _ _ _ _
    (fun I _ => DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective _ _ _ I)
    (fun I hI => hG I hI)

omit [IsGrothendieckAbelian.{w, v₁, u₁} A] [HasDerivedCategory A] in
/-- If `F` preserves K-injective complexes, then the complexes `F(I)` compute `RG`. -/
theorem computesSecond_of_isKInjective (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    (hF : ∀ (I : CochainComplex A ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) :
    ComputesSecond F G := fun I hI ↦ by
  have := hF I hI
  exact DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective _ _ _
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)

/-- If `F ⋙ G ≅ H` and the complexes `F(I)` compute `RG`, then `RG ∘ RF ≅ RH`. -/
noncomputable def derivedCompIsoOfComputes (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]
    (H : A ⥤ C) [H.Additive] (e : F ⋙ G ≅ H) (hG : ComputesSecond F G) :
    DerivedFunctor.totalRightDerived F ⋙ DerivedFunctor.totalRightDerived G ≅
      DerivedFunctor.totalRightDerived H :=
  letI := isRightDerivedFunctor_derivedCompUnit_of_computes F G hG
  Functor.rightDerivedNatIso _ _ (derivedCompUnit F G) (totalDerivedUnit H)
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)) DerivedCategory.Qh)

end General

section RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

variable {X Y : RingedSite.{u, u, u}} (f : RingedSite.Hom X Y) (V : Y.C)

attribute [local instance] AlgebraicGeometry.RingedSite.Hom.pushforwardTopos_additive

/-- Sections over `V` of the direct image form an additive functor. -/
local instance additive_pushforwardTopos_comp_sectionsOverObject :
    (f.toRingedToposSiteHom.pushforwardTopos ⋙ sectionsOverObject Y V).Additive where
  map_add := by intros; rfl

/-- The sections over `V` of the direct image are the sections over `u(V)`. -/
theorem pushforwardTopos_comp_sectionsOverObject :
    f.toRingedToposSiteHom.pushforwardTopos ⋙ sectionsOverObject Y V =
      sectionsOverObject X (f.u.obj V) := rfl

/-- If the complexes `f_* I`, for `I` K-injective, compute `RΓ(V, -)`, then
`RΓ(V, -) ∘ Rf_* ≅ RΓ(u(V), -)` ([Stacks, Tag 0D6H]). -/
@[stacks 0D6H "if the direct images of K-injective complexes compute the derived sections over V"]
noncomputable def derivedSectionsOverObjectPushforwardIso
    (hf :
      letI : @Functor.Additive (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          AddCommGrpCat.{u} SheafOfModules.instCategory _ _ _ (sectionsOverObject Y V) :=
        additive_sectionsOverObject Y V
      ComputesSecond f.toRingedToposSiteHom.pushforwardTopos (sectionsOverObject Y V)) :
    derivedPushforward.{u} f.toRingedToposSiteHom ⋙ derivedSectionsOverObject Y V ≅
      derivedSectionsOverObject X (f.u.obj V) :=
  letI : @Functor.Additive (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      AddCommGrpCat.{u} SheafOfModules.instCategory _ _ _ (sectionsOverObject Y V) :=
    additive_sectionsOverObject Y V
  letI : @Functor.Additive (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      AddCommGrpCat.{u} SheafOfModules.instCategory _ _ _ (sectionsOverObject X (f.u.obj V)) :=
    additive_sectionsOverObject X (f.u.obj V)
  derivedCompIsoOfComputes f.toRingedToposSiteHom.pushforwardTopos (sectionsOverObject Y V)
    (sectionsOverObject X (f.u.obj V))
    (eqToIso (pushforwardTopos_comp_sectionsOverObject f V)) hf

/-- If `f_*` preserves K-injective complexes, then `RΓ(V, -) ∘ Rf_* ≅ RΓ(u(V), -)`. Source: [Stacks
Project, Tag 0D6H], where `f` is arbitrary. -/
noncomputable def derivedSectionsOverObjectPushforwardIsoOfKInjective
    (hf : ∀ (I : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ), I.IsKInjective →
      CochainComplex.IsKInjective
        ((f.toRingedToposSiteHom.pushforwardTopos.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)) :
    derivedPushforward.{u} f.toRingedToposSiteHom ⋙ derivedSectionsOverObject Y V ≅
      derivedSectionsOverObject X (f.u.obj V) :=
  letI : @Functor.Additive (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      AddCommGrpCat.{u} SheafOfModules.instCategory _ _ _ (sectionsOverObject Y V) :=
    additive_sectionsOverObject Y V
  derivedSectionsOverObjectPushforwardIso f V (computesSecond_of_isKInjective _ _ hf)

/-- The inverse image of sheaves of modules along a morphism of ringed sites is additive. -/
local instance additive_pullbackTopos
    [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    f.toRingedToposSiteHom.pullbackTopos.Additive :=
  Adjunction.left_adjoint_additive
    (RingedToposSiteHom.pullbackPushforwardAdjunctionTopos f.toRingedToposSiteHom)

/-- The direct image along a flat morphism of ringed sites, that is, one whose inverse image of
modules is left exact, preserves K-injective complexes. Source: [Stacks Project, Tag 093Y]. -/
@[stacks 093Y "for a morphism of ringed sites", sga "4 V 4.9" "more general"]
theorem isKInjective_pushforwardTopos_of_flat
    [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [PreservesFiniteLimits f.toRingedToposSiteHom.pullbackTopos]
    (I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hI : I.IsKInjective) :
    CochainComplex.IsKInjective
      ((f.toRingedToposSiteHom.pushforwardTopos.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) :=
  have : PreservesColimitsOfSize.{0, 0} f.toRingedToposSiteHom.pullbackTopos :=
    (RingedToposSiteHom.pullbackPushforwardAdjunctionTopos
      f.toRingedToposSiteHom).leftAdjoint_preservesColimits
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _
    (RingedToposSiteHom.pullbackPushforwardAdjunctionTopos f.toRingedToposSiteHom) I

end RingedSite

end DCAG.Cohomology.LerayUnbounded

end
