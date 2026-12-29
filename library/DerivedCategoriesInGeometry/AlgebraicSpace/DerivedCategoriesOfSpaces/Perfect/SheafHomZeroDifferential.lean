/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineDerivedAssociated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoproductQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SheafHomCoproduct
public import Preliminaries.DerivedCategories.ZeroDifferentialProduct

/-!
# The dual of a complex with zero differentials on an affine algebraic space

Let `U` be an affine object of the big fppf site and `K` the complex of `𝒪_U`-modules

`⋯ ⟶ 𝒪 ⟶ 𝒪 ⟶ 𝒪 ⟶ 0`

with a copy of `𝒪` in every degree `≤ 0` and zero differentials.  If `R𝓗om(K, 𝒪)` has
quasi-coherent cohomology, it is represented by the complex

`0 ⟶ 𝒪 ⟶ 𝒪 ⟶ 𝒪 ⟶ ⋯`

with a copy of `𝒪` in every degree `≥ 0` and zero differentials: `K` is the direct sum of the
`𝒪[n]`, `n ≥ 0`, and `R𝓗om(-, 𝒪)` turns this sum into the product of the `𝒪[-n]`.

## Main definitions

* `AlgebraicGeometry.Space.affineDerivedDualSections U`: the functor `RΓ(R𝓗om(-, 𝒪))`.

## Main results

* `AlgebraicGeometry.Space.nonempty_sheafHom_zeroDifferentialComplex_iso`: the statement above.
* `AlgebraicGeometry.Space.nonempty_affineDerivedDualSections_zeroDifferentialComplex_iso`: the
  same for `RΓ(R𝓗om(K, 𝒪))`, without the hypothesis on the cohomology.

## References

* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- `RΓ(𝒪[-n]) ≅ R[-n]`, for `R` the ring of global functions of the affine `U` and `M[-n]` the
module `M` placed in degree `n`. -/
def affineDerivedSectionsSingleUnitIso (n : ℤ) :
    (affineDerivedSections U).obj ((DerivedCategory.singleFunctor _ n).obj
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (representedSpace U)))) ≅
      (DerivedCategory.singleFunctor _ n).obj
        (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :=
  (affineDerivedSections U).mapIso
      (representedAffineDerivedAssociatedSingleUnitIso B S hS U n).symm ≪≫
    (asIso ((affineDerivedAdjunction U).unit.app _)).symm

/-- The functor `RΓ(R𝓗om(-, 𝒪)) : D(𝒪_U)ᵒᵖ ⥤ D(R)`, for `R` the ring of global functions of the
affine `U`.  An abbreviation, so that the preservation of zero morphisms and of limits by the
composite applies. -/
abbrev affineDerivedDualSections :
    (DerivedCategory (SheafOfModules.{u}
        (ringedToposStructureRingSheaf B S hS (representedSpace U))))ᵒᵖ ⥤
      DerivedCategory (ModuleCat.{u} Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)) :=
  (smallEtaleDerivedSheafHom B S hS (representedSpace U)).flip.obj
    (structureDerived (representedSpace U)) ⋙ affineDerivedSections U

instance : (affineDerivedDualSections U).Additive :=
  have := additive_smallEtaleDerivedSheafHom_flip (representedSpace U)
    (structureDerived (representedSpace U))
  inferInstanceAs (Functor.Additive (_ ⋙ _))

/-- `M ↦ M^~` sends the complex `0 ⟶ R ⟶ R ⟶ ⋯` with zero differentials to the complex
`0 ⟶ 𝒪 ⟶ 𝒪 ⟶ ⋯` with zero differentials. -/
def representedAffineAssociatedNonnegConstIso :
    ((representedAffineAssociated B S hS U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (nonnegConst (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))) ≅
      nonnegConst
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (representedSpace U))) :=
  isoNonnegConst (fun _ _ ↦ (representedAffineAssociated B S hS U).map_zero _ _) _
    (fun _ hn ↦ (representedAffineAssociated B S hS U).mapIso (nonnegConstXIso _ hn) ≪≫
      representedAffineAssociatedObjUnitIso B S hS U)
    (fun _ hn ↦ (representedAffineAssociated B S hS U).map_isZero (isZero_nonnegConst_X _ hn))

variable {U} in
/-- Let `Z n ≅ 𝒪` for `n ≤ 0` and `Z n = 0` for `n > 0`.  Then
`RΓ(R𝓗om(-, 𝒪))` sends `Z n`, placed in degree `n`, to the term of degree `-n` of the complex
`0 ⟶ R ⟶ R ⟶ ⋯`, placed in degree `-n`. -/
theorem nonempty_single_nonnegConst_X_iso
    (Z : ℤ → SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (representedSpace U)))
    (hZ : ∀ n ≤ 0, Nonempty (Z n ≅ SheafOfModules.unit _)) (hZ' : ∀ n > 0, IsZero (Z n)) (n : ℤ) :
    Nonempty ((DerivedCategory.singleFunctor _ (-n)).obj
        ((nonnegConst (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))).X (-n)) ≅
      (affineDerivedDualSections U).obj
        (op ((DerivedCategory.singleFunctor _ n).obj (Z n)))) := by
  by_cases hn : n ≤ 0
  · obtain ⟨z⟩ := hZ n hn
    exact ⟨(DerivedCategory.singleFunctor _ (-n)).mapIso (nonnegConstXIso _ (by lia)) ≪≫
      (affineDerivedSectionsSingleUnitIso U (-n)).symm ≪≫
        (affineDerivedSections U).mapIso
          (((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (by simp)).symm.app _ ≪≫
            (sheafHomSingleUnitIso (representedSpace U) n
              (structureDerived (representedSpace U))).symm) ≪≫
        (affineDerivedDualSections U).mapIso ((DerivedCategory.singleFunctor _ n).mapIso z).op⟩
  · exact ⟨IsZero.iso (Functor.map_isZero _ (isZero_nonnegConst_X _ (by lia)))
      ((affineDerivedDualSections U).map_isZero (Functor.map_isZero _ (hZ' n (by lia))).op)⟩

variable {U} in
/-- **`RΓ(R𝓗om(K, 𝒪))` for `K` with zero differentials**: let `Z n ≅ 𝒪` for `n ≤ 0` and `Z n = 0`
for `n > 0`, and let `K` be the complex with terms `Z n` and zero differentials.  Then
`RΓ(R𝓗om(K, 𝒪))` is represented by the complex `0 ⟶ R ⟶ R ⟶ ⋯` with zero differentials: `K` is the
direct sum of the `𝒪[n]`, `n ≥ 0`, and `RΓ(R𝓗om(-, 𝒪))` turns it into the product of the
`R[-n]`. -/
theorem nonempty_affineDerivedDualSections_zeroDifferentialComplex_iso
    (Z : ℤ → SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (representedSpace U)))
    (hZ : ∀ n ≤ 0, Nonempty (Z n ≅ SheafOfModules.unit _)) (hZ' : ∀ n > 0, IsZero (Z n)) :
    Nonempty ((affineDerivedDualSections U).obj
        (op (DerivedCategory.Q.obj (zeroDifferentialComplex Z))) ≅
      DerivedCategory.Q.obj (nonnegConst (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)))) := by
  let O := structureDerived (representedSpace U)
  let G := nonnegConst (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
  have := preservesLimitsOfShape_smallEtaleDerivedSheafHom_flip (representedSpace U) ℤ O
  have := (affineDerivedAdjunction U).rightAdjoint_preservesLimits
  have : PreservesColimitsOfShape (Discrete (ULift.{u} ℤ)) (DerivedCategory.Q
      (C := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (representedSpace U)))) :=
    preservesColimitsOfShape_discrete_derivedCategoryQ_modules B S hS (representedSpace U) _
  have : PreservesColimitsOfShape (Discrete ℤ) (DerivedCategory.Q
      (C := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (representedSpace U)))) :=
    preservesColimitsOfShape_discrete_shrink.{u} _ ℤ
  have := ModuleCat.preservesLimitsOfShape_int_Q Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  have h₁ := isLimitFanMkObjOfIsLimit (affineDerivedDualSections U) _ _
    (Cofan.IsColimit.op (derivedIsColimitCofan Z))
  have h₂ := derivedIsLimitFanNonnegConst (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
  have : HasProduct fun n : ℤ ↦ (affineDerivedDualSections U).obj
    (op ((DerivedCategory.singleFunctor _ n).obj (Z n))) := ⟨⟨⟨_, h₁⟩⟩⟩
  have : HasProduct fun n : ℤ ↦ (DerivedCategory.singleFunctor _ n).obj (G.X n) := ⟨⟨⟨_, h₂⟩⟩⟩
  exact ⟨h₁.conePointUniqueUpToIso (limit.isLimit _) ≪≫
    Pi.whiskerEquiv (Equiv.neg ℤ) (fun n ↦ (nonempty_single_nonnegConst_X_iso Z hZ hZ' n).some) ≪≫
      (limit.isLimit _).conePointUniqueUpToIso h₂⟩

variable {U} in
/-- **The dual of a complex with zero differentials**: let `Z n ≅ 𝒪` for `n ≤ 0` and `Z n = 0` for
`n > 0`, and let `K` be the complex with terms `Z n` and zero differentials.  If `R𝓗om(K, 𝒪)` has
quasi-coherent cohomology, then it is represented by the complex `0 ⟶ 𝒪 ⟶ 𝒪 ⟶ ⋯` with zero
differentials. -/
theorem nonempty_sheafHom_zeroDifferentialComplex_iso
    (Z : ℤ → SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (representedSpace U)))
    (hZ : ∀ n ≤ 0, Nonempty (Z n ≅ SheafOfModules.unit _)) (hZ' : ∀ n > 0, IsZero (Z n))
    (hN : QcohDerived B S hS (representedSpace U)
      (((smallEtaleDerivedSheafHom B S hS (representedSpace U)).obj
        (op (DerivedCategory.Q.obj (zeroDifferentialComplex Z)))).obj
          (structureDerived (representedSpace U)))) :
    Nonempty (((smallEtaleDerivedSheafHom B S hS (representedSpace U)).obj
        (op (DerivedCategory.Q.obj (zeroDifferentialComplex Z)))).obj
          (structureDerived (representedSpace U)) ≅
      DerivedCategory.Q.obj (nonnegConst
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS (representedSpace U))))) := by
  obtain ⟨e⟩ := nonempty_affineDerivedDualSections_zeroDifferentialComplex_iso Z hZ hZ'
  have := isIso_affineDerivedAdjunction_counit_app U _ hN
  exact ⟨(@asIso _ _ _ _ _ this).symm ≪≫ (affineDerivedAssociated U).mapIso e ≪≫
    (representedAffineAssociated B S hS U).mapDerivedCategoryFactors.app _ ≪≫
      DerivedCategory.Q.mapIso (representedAffineAssociatedNonnegConstIso U)⟩

end AlgebraicGeometry.Space
