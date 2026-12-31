/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChart
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineChartStalkRings
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkCohomologyMap
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkLocalizationCriterion
public import Preliminaries.DerivedCategories.Functors.ExactAdjunctionHom
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Passing to the stalk on morphisms of the derived category

Let $X$ be a scheme and $x$ a point.  The functor $M \mapsto M_x$ from $\mathcal{O}_X$-modules to
$\mathcal{O}_{X,x}$-modules is exact and induces $D(X) \to D(\mathcal{O}_{X,x})$.  This file
describes it on morphisms through an affine open neighborhood $U = \operatorname{Spec}(R)$ of $x$:
on $U$ it is the localization from $R$ to $R_{\mathfrak{p}} \cong \mathcal{O}_{X,x}$.

## Main results

* `AlgebraicGeometry.isIso_unit_extendScalars_specGermRingHom_quotient`: for a maximal ideal
  $\mathfrak{m}$ of $R$, the localization map $R/\mathfrak{m} \to
  (R/\mathfrak{m})_{\mathfrak{m}}$ is an isomorphism.
* `AlgebraicGeometry.Scheme.map_bijective_derivedStalk_tilde`: for a closed point of
  $\operatorname{Spec}(R)$ with maximal ideal $\mathfrak{m}$, passing to the stalk is bijective on
  $\operatorname{Hom}(\widetilde{K}, \widetilde{(R/\mathfrak{m})[n]})$.
* `AlgebraicGeometry.Scheme.map_bijective_derivedStalk_iff_restrict`: passing to the stalk of $X$
  is bijective on $\operatorname{Hom}(E, F)$ if and only if restriction to $U$ followed by the stalk
  on $U$ is.

## References

* [Stacks, Tags 01HV, 01I9, 06Z0]

## Tags

scheme, stalk, derived category, localization
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.ModuleSkyscraper (modulesStalkFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

/-- For a point $y$ of $\operatorname{Spec}(R)$ whose ideal $\mathfrak{m}$ is maximal, the unit
$R/\mathfrak{m} \to \mathcal{O}_{\operatorname{Spec}(R), y} \otimes_R R/\mathfrak{m}$ of extension
and restriction of scalars is an isomorphism: it is a localization at $\mathfrak{m}$
(`AlgebraicGeometry.isLocalizedModule_tensorProduct_mk_specGermRingHom`), and the elements outside
$\mathfrak{m}$ act bijectively on $R/\mathfrak{m}$. -/
theorem isIso_unit_extendScalars_specGermRingHom_quotient (R : CommRingCat.{u}) (y : Spec R)
    (hy : y.asIdeal.IsMaximal) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (specGermRingHom R y)).unit.app
      (ModuleCat.of R (R ⧸ y.asIdeal))) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  let : Algebra R ((Spec R).presheaf.stalk y) := (specGermRingHom R y).toAlgebra
  have h := isLocalizedModule_tensorProduct_mk_specGermRingHom R y (M := R ⧸ y.asIdeal)
  have hunit (s : y.asIdeal.primeCompl) :
      IsUnit (algebraMap R (Module.End R (R ⧸ y.asIdeal)) s) := by
    obtain ⟨t, ht⟩ := Ideal.Quotient.exists_inv (I := y.asIdeal)
      (a := Ideal.Quotient.mk _ (s : R)) fun h0 ↦
        s.2 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    have h1 : algebraMap R (Module.End R (R ⧸ y.asIdeal)) (s * t) = 1 := by
      ext
      simpa [Algebra.smul_def] using ht
    rw [map_mul] at h1
    exact ((Algebra.commute_algebraMap_left (s : R) _).isUnit_mul_iff.1 (h1 ▸ isUnit_one)).1
  have hid : IsLocalizedModule y.asIdeal.primeCompl (LinearMap.id : R ⧸ y.asIdeal →ₗ[R] _) :=
    ⟨hunit, fun z ↦ ⟨(z, 1), one_smul _ _⟩, fun h ↦ ⟨1, congrArg _ h⟩⟩
  let g := TensorProduct.mk R ((Spec R).presheaf.stalk y) (R ⧸ y.asIdeal) 1
  have hg : ⇑g = IsLocalizedModule.linearEquiv y.asIdeal.primeCompl LinearMap.id g :=
    funext fun z ↦ (IsLocalizedModule.linearEquiv_apply y.asIdeal.primeCompl LinearMap.id g z).symm
  have hb : Function.Bijective g := hg ▸ LinearEquiv.bijective _
  exact hb

namespace Scheme

/-- Extension of scalars from $R$ to $\mathcal{O}_{\operatorname{Spec}(R), y}$ is left exact, as
this is a localization of $R$. -/
instance instPreservesFiniteLimitsExtendScalarsSpecGermRingHom (R : CommRingCat.{u})
    (y : Spec R) :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (specGermRingHom R y)) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (flat_specGermRingHom R y)

/-- Let $y$ be a point of $\operatorname{Spec}(R)$ whose ideal $\mathfrak{m}$ is maximal.  For every
$K \in D(R)$ and every integer $n$, passing to the stalk at $y$ is a bijection
$\operatorname{Hom}(\widetilde{K}, \widetilde{(R/\mathfrak{m})[n]}) \to
\operatorname{Hom}(\widetilde{K}_y, (\widetilde{(R/\mathfrak{m})[n]})_y)$. -/
theorem map_bijective_derivedStalk_tilde (R : CommRingCat.{u}) (y : Spec R)
    (hy : y.asIdeal.IsMaximal) (K : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    Function.Bijective ((modulesStalkFunctor (Spec R) y).mapDerivedCategory.map :
      ((tilde.functor R).mapDerivedCategory.obj K ⟶ (tilde.functor R).mapDerivedCategory.obj
        (((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          (ModuleCat.of R (R ⧸ y.asIdeal)))⟦n⟧)) → _) := by
  have := isIso_unit_extendScalars_specGermRingHom_quotient R y hy
  have h := (ModuleCat.extendRestrictScalarsAdj.{u, u, u}
    (specGermRingHom R y)).map_bijective_mapDerivedCategory_shift_single
      (ModuleCat.of R (R ⧸ y.asIdeal)) K n
  let e : (tilde.functor R).mapDerivedCategory ⋙
      (modulesStalkFunctor (Spec R) y).mapDerivedCategory ≅
      (ModuleCat.extendScalars.{u, u, u} (specGermRingHom R y)).mapDerivedCategory :=
    Functor.mapDerivedCategoryCompIso _ _ ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ (tildeModulesStalkIso R y)
  rw [← Functor.map_bijective_congr e (Iso.refl _) (Iso.refl _)] at h
  have ff := (derivedTildeCompιFullyFaithful R).ofIso (derivedTildeCompι R)
  exact (Function.Bijective.of_comp_iff _ (ff.map_bijective _ _)).1 h

variable {X : Scheme.{u}} {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (y : U)

/-- For an open immersion $j \colon U \to X$ and $y \in U$, the base change of $M_{j(y)}$ along the
isomorphism $\mathcal{O}_{X, j(y)} \cong \mathcal{O}_{U, y}$ is $(M|_U)_y$. -/
def stalkCompExtendScalarsIsoRestrict :
    modulesStalkFunctor X (j y) ⋙ ModuleCat.extendScalars.{u, u, u} (j.stalkMap y).hom ≅
      Scheme.Modules.restrictFunctor j ⋙ modulesStalkFunctor U y :=
  DCAG.ModuleSkyscraper.pullbackStalkIso j y ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback j).symm _

/-- Let $j \colon U \to X$ be an open immersion, $y \in U$ and $x = j(y)$.  For $E, F \in D(X)$,
passing to the stalk at $x$ is bijective on $\operatorname{Hom}(E, F)$ if and only if
$\operatorname{Hom}(E, F) \to \operatorname{Hom}(E|_U, F|_U) \to \operatorname{Hom}((E|_U)_y,
(F|_U)_y)$ is. -/
theorem map_bijective_derivedStalk_iff_restrict (E F : DerivedCategory X.Modules) :
    Function.Bijective ((modulesStalkFunctor X (j y)).mapDerivedCategory.map : (E ⟶ F) → _) ↔
      Function.Bijective (((Scheme.Modules.restrictFunctor j).mapDerivedCategory ⋙
        (modulesStalkFunctor U y).mapDerivedCategory).map : (E ⟶ F) → _) := by
  let e := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  have hG : (ModuleCat.extendScalars.{u, u, u} (j.stalkMap y).hom).IsEquivalence :=
    Functor.isEquivalence_of_iso (ModuleCat.restrictScalarsIsoExtendScalarsOfRingEquiv e)
  have hu : ∀ M, IsIso ((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
    (j.stalkMap y).hom).unit.app M) := fun M ↦ inferInstance
  let i : (modulesStalkFunctor X (j y)).mapDerivedCategory ⋙
      (ModuleCat.extendScalars.{u, u, u} (j.stalkMap y).hom).mapDerivedCategory ≅
      (Scheme.Modules.restrictFunctor j).mapDerivedCategory ⋙
        (modulesStalkFunctor U y).mapDerivedCategory :=
    Functor.mapDerivedCategoryCompIso _ _ ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
        (stalkCompExtendScalarsIsoRestrict j y) ≪≫
      (Functor.mapDerivedCategoryCompIso _ _).symm
  rw [← Functor.map_bijective_congr i (Iso.refl E) (Iso.refl F)]
  have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u}
    (j.stalkMap y).hom).isIso_mapDerivedCategory_unit_app hu
      ((modulesStalkFunctor X (j y)).mapDerivedCategory.obj F)
  exact (Function.Bijective.of_comp_iff' ((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
    (j.stalkMap y).hom).mapDerivedCategory.map_bijective_of_isIso_unit _ _) _).symm

end Scheme

end AlgebraicGeometry
