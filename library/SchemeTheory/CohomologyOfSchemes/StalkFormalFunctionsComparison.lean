/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/StalkFormalFunctionsFrom02O8.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.AbelianExact
public import SchemeTheory.CohomologyOfSchemes.IdealPowerQuotientSections
public import SchemeTheory.CohomologyOfSchemes.IdealPowerQuotientUniformBound
public import SchemeTheory.CohomologyOfSchemes.StalkBaseChangeComparison
public import SchemeTheory.ConstructionsOfSchemes.DeRham.LineBundle.TotalSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic

/-!
# The theorem on formal functions for the structure sheaf

Let `f : X ⟶ Y` be proper with `Y` locally Noetherian and `y` a point of `Y`. Then the completion of
the stalk `(f_* 𝒪_X)_y` is the limit of the rings of functions on the infinitesimal neighborhoods of
the fibre `X_y`. Hence every idempotent function on `X_y` extends to a neighborhood of `y`.

The bounds of the theorem for proper schemes over a Noetherian ring apply to `X ×_Y Spec 𝒪_{Y,y}`.

## Main results

* `DCAG.FormalFunctions.isFormalFunctionsStalk`:
  the **theorem on formal functions**, in degree zero.
* `DCAG.FormalFunctions.extendsOverNeighbourhood_of_isLocallyNoetherian`:
  idempotent functions extend.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02OD, 0G7X
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry ModuleCat.Algebra

universe u

namespace DCAG.FormalFunctions

open DCAG.Algebraization DCAG.Cohomology.FormalFunctions

attribute [local instance] DCAG.Cohomology.AffineBase.baseSectionsAlgebra

variable {X Y : Scheme.{u}}

/-! ### Preliminaries -/

/-- A linear map takes `Jᵐ M` to `Jᵐ N`. -/
theorem map_mem_pow_smul_top {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M →ₗ[R] N) (J : Ideal R) (m : ℕ) {x : M}
    (hx : x ∈ J ^ m • (⊤ : Submodule R M)) : e x ∈ J ^ m • (⊤ : Submodule R N) := by
  refine Submodule.smul_induction_on hx (fun a ha z _ ↦ ?_) fun z w hz hw ↦ ?_
  · rw [map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · rw [map_add]
    exact add_mem hz hw

/-- The isomorphism `H⁰(W, M) ≅ Γ(W, M)` is natural, on elements. -/
private theorem rightDerivedZeroIso_naturality_apply {W : Scheme.{u}} {M N : W.Modules}
    (φ : M ⟶ N) (x : ↥((((moduleGlobalSections W).rightDerived 0)).obj M)) :
    ((moduleGlobalSectionsRightDerivedZeroIso W).hom.app N).hom
        ((((moduleGlobalSections W).rightDerived 0).map φ).hom x) =
      φ.app ⊤ (((moduleGlobalSectionsRightDerivedZeroIso W).hom.app M).hom x) :=
  NatTrans.naturality_apply (moduleGlobalSectionsRightDerivedZeroIso W).hom φ x

/-- The two maps between `H⁰(W, M)` and `Γ(W, M)` are inverse, on `H⁰(W, M)`. -/
private theorem rightDerivedZeroIso_hom_inv_apply {W : Scheme.{u}} (M : W.Modules)
    (x : ↥((((moduleGlobalSections W).rightDerived 0)).obj M)) :
    ((moduleGlobalSectionsRightDerivedZeroIso W).inv.app M).hom
        (((moduleGlobalSectionsRightDerivedZeroIso W).hom.app M).hom x) = x :=
  ((moduleGlobalSectionsRightDerivedZeroIso W).app M).hom_inv_id_apply x

/-- The two maps between `H⁰(W, M)` and `Γ(W, M)` are inverse, on `Γ(W, M)`. -/
private theorem rightDerivedZeroIso_inv_hom_apply {W : Scheme.{u}} (M : W.Modules)
    (s : Γ(M, (⊤ : W.Opens))) :
    ((moduleGlobalSectionsRightDerivedZeroIso W).hom.app M).hom
        (((moduleGlobalSectionsRightDerivedZeroIso W).inv.app M).hom s) = s :=
  ((moduleGlobalSectionsRightDerivedZeroIso W).app M).inv_hom_id_apply s

/-! ### The quotients by powers of the ideal -/

section Transport

variable (f : X ⟶ Y) (y : Y)

/-- The quotient `𝒪_{X'} / (𝔪_y 𝒪_{X'})ⁿ` on `X' = X ×_Y Spec 𝒪_{Y,y}`. -/
private abbrev baseQuotient (n : ℕ) : (stalkBaseChange f y).Modules :=
  idealPowerQuotient (infinitesimalBaseIdealSheaf f y) n
    (Scheme.unitModule (stalkBaseChange f y))

/-- The projection `𝒪_{X'} ⟶ 𝒪_{X'} / (𝔪_y 𝒪_{X'}) ⁿ`. -/
private abbrev baseQuotientπ (n : ℕ) :
    Scheme.unitModule (stalkBaseChange f y) ⟶ baseQuotient f y n :=
  cokernel.π (C := (stalkBaseChange f y).Modules)
    (idealPowerMultiple (infinitesimalBaseIdealSheaf f y) n
      (Scheme.unitModule (stalkBaseChange f y))).ι

private theorem subschemeIso_appTop_inv_hom (n : ℕ) :
    (infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop ≫
        (infinitesimalNeighbourhoodIsoSubscheme f y n).hom.appTop = 𝟙 _ :=
  (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop (Iso.hom_inv_id _))

private theorem subschemeIso_appTop_hom_inv (n : ℕ) :
    (infinitesimalNeighbourhoodIsoSubscheme f y n).hom.appTop ≫
        (infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop = 𝟙 _ :=
  (Scheme.Hom.comp_appTop _ _).symm.trans (congrArg Scheme.Hom.appTop (Iso.inv_hom_id _))

private theorem subschemeIso_hom_inv (n : ℕ)
    (s : Γ((infinitesimalBaseIdealSheaf f y ^ n).subscheme, ⊤)) :
    ((infinitesimalNeighbourhoodIsoSubscheme f y n).hom.appTop).hom
        (((infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop).hom s) = s :=
  ConcreteCategory.congr_hom (subschemeIso_appTop_inv_hom f y n) s

private theorem subschemeIso_inv_hom (n : ℕ)
    (t : Γ(infinitesimalNeighbourhood f y n, ⊤)) :
    ((infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop).hom
        (((infinitesimalNeighbourhoodIsoSubscheme f y n).hom.appTop).hom t) = t :=
  ConcreteCategory.congr_hom (subschemeIso_appTop_hom_inv f y n) t

private theorem quotIso_hom_inv (n : ℕ)
    (s : Γ((infinitesimalBaseIdealSheaf f y ^ n).subscheme, ⊤)) :
    (idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).hom.app ⊤
        ((idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).inv.app ⊤ s) =
      s :=
  ((moduleGlobalSections (stalkBaseChange f y)).mapIso
    (idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n)).inv_hom_id_apply s

private theorem quotIso_inv_hom (n : ℕ) (w : Γ(baseQuotient f y n,
    (⊤ : (stalkBaseChange f y).Opens))) :
    (idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).inv.app ⊤
        ((idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).hom.app ⊤ w) =
      w :=
  ((moduleGlobalSections (stalkBaseChange f y)).mapIso
    (idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n)).hom_inv_id_apply w

/-! ### Functions on the infinitesimal neighborhoods -/

/-- The map from the sections of `𝒪_{X'} / 𝓘ⁿ` to the functions on the `n`th infinitesimal
neighborhood `X_n`. -/
private def quotSectionsToInfinitesimal (n : ℕ)
    (w : Γ(baseQuotient f y n, (⊤ : (stalkBaseChange f y).Opens))) :
    Γ(infinitesimalNeighbourhood f y n, ⊤) :=
  ((infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop).hom
    ((idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).hom.app ⊤ w)

/-- The inverse map from the functions on `X_n` to the sections of `𝒪_{X'} / 𝓘ⁿ`. -/
private def infinitesimalToQuotSections (n : ℕ) (t : Γ(infinitesimalNeighbourhood f y n, ⊤)) :
    Γ(baseQuotient f y n, (⊤ : (stalkBaseChange f y).Opens)) :=
  (idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).inv.app ⊤
    (((infinitesimalNeighbourhoodIsoSubscheme f y n).hom.appTop).hom t)

private theorem quotSectionsToInfinitesimal_infinitesimalToQuotSections (n : ℕ)
    (t : Γ(infinitesimalNeighbourhood f y n, ⊤)) :
    quotSectionsToInfinitesimal f y n (infinitesimalToQuotSections f y n t) = t := by
  change ((infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop).hom
      ((idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).hom.app ⊤
        ((idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).inv.app ⊤
          (((infinitesimalNeighbourhoodIsoSubscheme f y n).hom.appTop).hom t))) = t
  rw [quotIso_hom_inv, subschemeIso_inv_hom]

private theorem infinitesimalToQuotSections_quotSectionsToInfinitesimal (n : ℕ)
    (w : Γ(baseQuotient f y n, (⊤ : (stalkBaseChange f y).Opens))) :
    infinitesimalToQuotSections f y n (quotSectionsToInfinitesimal f y n w) = w :=
  (congrArg (fun s : Γ((infinitesimalBaseIdealSheaf f y ^ n).subscheme, ⊤) ↦
      (idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).inv.app ⊤ s)
    (subschemeIso_hom_inv f y n
      ((idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).hom.app ⊤
        w))).trans (quotIso_inv_hom f y n w)

/-- The map from the sections of `𝒪_{X'} / 𝓘ⁿ` to the functions on `X_n` is compatible with the maps
from the functions on `X'`. -/
private theorem quotSectionsToInfinitesimal_π (n : ℕ) (s : Γ(stalkBaseChange f y, ⊤)) :
    quotSectionsToInfinitesimal f y n ((baseQuotientπ f y n).app ⊤ s) =
      ((infinitesimalιBaseChange f y n).appTop).hom s := by
  have h1 := idealPowerQuotientSubschemeSectionsIso_hom_app_top_π
    (infinitesimalBaseIdealSheaf f y) n s
  have h2 := ConcreteCategory.congr_hom (subschemeι_appTop_eq f y n) s
  rw [CommRingCat.comp_apply] at h2
  change ((infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop).hom
      ((idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).hom.app ⊤
        ((baseQuotientπ f y n).app ⊤ s)) = _
  rw [h1, h2, subschemeIso_inv_hom]

/-- The restriction to the subscheme of `𝓘ⁿ` corresponds to the transition map of the
neighborhoods. -/
private theorem transition_appTop_eq_of_inclusion {n k : ℕ} (h : n ≤ k)
    (s : Γ((infinitesimalBaseIdealSheaf f y ^ k).subscheme, ⊤)) :
    ((infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop).hom
        ((idealPowerSubschemeInclusion (infinitesimalBaseIdealSheaf f y) h).appTop s) =
      ((infinitesimalTransition f y h).appTop).hom
        (((infinitesimalNeighbourhoodIsoSubscheme f y k).inv.appTop).hom s) := by
  have h2 := ConcreteCategory.congr_hom (appTop_infinitesimalTransition_eq f y h)
    (((infinitesimalNeighbourhoodIsoSubscheme f y k).inv.appTop).hom s)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, subschemeIso_hom_inv] at h2
  rw [← h2, subschemeIso_inv_hom]

/-- The maps from the sections of `𝒪_{X'} / 𝓘ⁿ` to the functions on `X_n` are compatible with the
transition maps. -/
private theorem quotSectionsToInfinitesimal_drop {n k : ℕ} (h : n ≤ k)
    (w : Γ(baseQuotient f y k, (⊤ : (stalkBaseChange f y).Opens))) :
    quotSectionsToInfinitesimal f y n
        ((idealPowerQuotientDrop (infinitesimalBaseIdealSheaf f y) h
          (Scheme.unitModule (stalkBaseChange f y))).app ⊤ w) =
      ((infinitesimalTransition f y h).appTop).hom (quotSectionsToInfinitesimal f y k w) :=
  (congrArg (fun s : Γ((infinitesimalBaseIdealSheaf f y ^ n).subscheme, ⊤) ↦
      ((infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop).hom s)
    (idealPowerQuotientSubschemeSectionsIso_hom_app_top_drop
      (infinitesimalBaseIdealSheaf f y) h w)).trans
    (transition_appTop_eq_of_inclusion f y h
      ((idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) k).hom.app ⊤ w))

private theorem quotSectionsToInfinitesimal_zero (n : ℕ) :
    quotSectionsToInfinitesimal f y n 0 = 0 :=
  (congrArg (fun s : Γ((infinitesimalBaseIdealSheaf f y ^ n).subscheme, ⊤) ↦
      ((infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop).hom s)
    (map_zero ((idealPowerQuotientSubschemeIso (infinitesimalBaseIdealSheaf f y) n).hom.app
      ⊤).hom)).trans (map_zero ((infinitesimalNeighbourhoodIsoSubscheme f y n).inv.appTop).hom)

/-! ### The cohomology of the base change -/

/-- The map `H⁰(X', 𝒪_{X'} / 𝓘ⁿ) ⟶ Γ(X_n, 𝒪)`. -/
private def quotToInfinitesimal (n : ℕ)
    (x : ↥((((moduleGlobalSections (stalkBaseChange f y)).rightDerived 0)).obj
      (baseQuotient f y n))) : Γ(infinitesimalNeighbourhood f y n, ⊤) :=
  quotSectionsToInfinitesimal f y n
    (((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).hom.app
      (baseQuotient f y n)).hom x)

/-- The inverse map `Γ(X_n, 𝒪) ⟶ H⁰(X', 𝒪_{X'} / 𝓘ⁿ)`. -/
private def infinitesimalToQuot (n : ℕ) (t : Γ(infinitesimalNeighbourhood f y n, ⊤)) :
    ↥((((moduleGlobalSections (stalkBaseChange f y)).rightDerived 0)).obj
      (baseQuotient f y n)) :=
  ((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).inv.app
      (baseQuotient f y n)).hom (infinitesimalToQuotSections f y n t)

private theorem quotToInfinitesimal_infinitesimalToQuot (n : ℕ)
    (t : Γ(infinitesimalNeighbourhood f y n, ⊤)) :
    quotToInfinitesimal f y n (infinitesimalToQuot f y n t) = t :=
  (congrArg (quotSectionsToInfinitesimal f y n)
    (rightDerivedZeroIso_inv_hom_apply (baseQuotient f y n)
      (infinitesimalToQuotSections f y n t))).trans
    (quotSectionsToInfinitesimal_infinitesimalToQuotSections f y n t)

private theorem infinitesimalToQuot_quotToInfinitesimal (n : ℕ)
    (x : ↥((((moduleGlobalSections (stalkBaseChange f y)).rightDerived 0)).obj
      (baseQuotient f y n))) :
    infinitesimalToQuot f y n (quotToInfinitesimal f y n x) = x :=
  (congrArg ((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).inv.app
      (baseQuotient f y n)).hom
    (infinitesimalToQuotSections_quotSectionsToInfinitesimal f y n
      (((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).hom.app
        (baseQuotient f y n)).hom x))).trans
    (rightDerivedZeroIso_hom_inv_apply (baseQuotient f y n) x)

private theorem quotToInfinitesimal_bijective (n : ℕ) :
    Function.Bijective (quotToInfinitesimal f y n) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨infinitesimalToQuot f y n, infinitesimalToQuot_quotToInfinitesimal f y n,
      quotToInfinitesimal_infinitesimalToQuot f y n⟩

private theorem quotToInfinitesimal_zero (n : ℕ) : quotToInfinitesimal f y n 0 = 0 :=
  (congrArg (quotSectionsToInfinitesimal f y n)
      (map_zero ((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).hom.app
        (baseQuotient f y n)).hom)).trans (quotSectionsToInfinitesimal_zero f y n)

/-- The maps `H⁰(X', 𝒪_{X'} / 𝓘ⁿ) ⟶ Γ(X_n, 𝒪)` are compatible with the transition maps. -/
private theorem quotToInfinitesimal_drop {n k : ℕ} (h : n ≤ k)
    (z : ↥((((moduleGlobalSections (stalkBaseChange f y)).rightDerived 0)).obj
      (baseQuotient f y k))) :
    quotToInfinitesimal f y n
        ((((moduleGlobalSections (stalkBaseChange f y)).rightDerived 0).map
          (idealPowerQuotientDrop (infinitesimalBaseIdealSheaf f y) h
            (Scheme.unitModule (stalkBaseChange f y)))).hom z) =
      infinitesimalFunctionsMap f y n k h (quotToInfinitesimal f y k z) :=
  (congrArg (quotSectionsToInfinitesimal f y n)
    (rightDerivedZeroIso_naturality_apply _ z)).trans
    (quotSectionsToInfinitesimal_drop f y h _)

/-! ### The stalk -/

/-- The `𝒪_{Y,y}`-linear map `(f_* 𝒪_X)_y ⟶ H⁰(X', 𝒪_{X'})`. -/
private def stalkToCohomology :
    pushforwardStalkModule f y →ₗ[↥(Y.presheaf.stalk y)]
      cohomologyOverBase ↥(Y.presheaf.stalk y) (stalkBaseChangeStructure f y) 0
        (Scheme.unitModule (stalkBaseChange f y)) where
  toFun a := ((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).inv.app
    (Scheme.unitModule (stalkBaseChange f y))).hom ((stalkBaseChangeRestrictHom f y).hom a)
  map_add' a b := by
    simp only [map_add]
    exact map_add ((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).inv.app
      (Scheme.unitModule (stalkBaseChange f y))).hom _ _
  map_smul' r a := by
    have hr : (stalkBaseChangeRestrictHom f y).hom ((toPushforwardStalk f y).hom r) =
        baseRingHom ↥(Y.presheaf.stalk y) (stalkBaseChangeStructure f y) r := by
      have h := ConcreteCategory.congr_hom
        (stalkBaseChangeRestrictHom_toPushforwardStalk f y) r
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h
      exact h
    change ((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).inv.app
        (Scheme.unitModule (stalkBaseChange f y))).hom
        ((stalkBaseChangeRestrictHom f y).hom ((toPushforwardStalk f y).hom r * a)) =
      (baseRingHom ↥(Y.presheaf.stalk y) (stalkBaseChangeStructure f y) r) •
        ((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).inv.app
          (Scheme.unitModule (stalkBaseChange f y))).hom
          ((stalkBaseChangeRestrictHom f y).hom a)
    rw [map_mul, hr]
    exact map_smul ((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).inv.app
      (Scheme.unitModule (stalkBaseChange f y))).hom _ _

private theorem stalkToCohomology_bijective
    (hbc : Function.Bijective (stalkBaseChangeRestrictHom f y).hom) :
    Function.Bijective (stalkToCohomology f y) := by
  have hiso : Function.Bijective ((moduleGlobalSectionsRightDerivedZeroIso
      (stalkBaseChange f y)).inv.app (Scheme.unitModule (stalkBaseChange f y))).hom :=
    Function.bijective_iff_has_inverse.2
      ⟨((moduleGlobalSectionsRightDerivedZeroIso (stalkBaseChange f y)).hom.app
          (Scheme.unitModule (stalkBaseChange f y))).hom,
        rightDerivedZeroIso_inv_hom_apply (Scheme.unitModule (stalkBaseChange f y)),
        rightDerivedZeroIso_hom_inv_apply (Scheme.unitModule (stalkBaseChange f y))⟩
  exact hiso.comp hbc

/-- The map `(f_* 𝒪_X)_y ⟶ H⁰(X', 𝒪_{X'}) ⟶ Γ(X_n, 𝒪)` is the restriction. -/
private theorem quotToInfinitesimal_stalk (n : ℕ) (a : pushforwardStalkModule f y) :
    quotToInfinitesimal f y n
        ((((moduleGlobalSections (stalkBaseChange f y)).rightDerived 0).map
          (baseQuotientπ f y n)).hom (stalkToCohomology f y a)) =
      infinitesimalStalkRestrict f y n a := by
  have e3 := ConcreteCategory.congr_hom (infinitesimalStalkRestrictHom_eq f y n) a
  rw [CommRingCat.comp_apply] at e3
  refine ((congrArg (quotSectionsToInfinitesimal f y n)
    (rightDerivedZeroIso_naturality_apply (baseQuotientπ f y n)
      (stalkToCohomology f y a))).trans
    ((quotSectionsToInfinitesimal_π f y n _).trans ?_))
  refine (congrArg ((infinitesimalιBaseChange f y n).appTop).hom
    (rightDerivedZeroIso_inv_hom_apply (Scheme.unitModule (stalkBaseChange f y))
      ((stalkBaseChangeRestrictHom f y).hom a))).trans e3.symm

/-! ### The theorem -/

/-- An element of the stalk whose image in `H⁰(X', 𝒪_{X'})` lies in `𝔪_yᵐ H⁰(X', 𝒪_{X'})` lies in
`𝔪_yᵐ (f_* 𝒪_X)_y`. -/
private theorem mem_pow_smul_top_of_stalkToCohomology_mem
    (hbc : Function.Bijective (stalkBaseChangeRestrictHom f y).hom) (m : ℕ)
    {x : pushforwardStalkModule f y}
    (hx : stalkToCohomology f y x ∈
      stalkMaximalIdeal y ^ m • (⊤ : Submodule (Y.presheaf.stalk y) _)) :
    x ∈ stalkMaximalIdeal y ^ m • (⊤ : Submodule (Y.presheaf.stalk y) _) := by
  let e := LinearEquiv.ofBijective (stalkToCohomology f y) (stalkToCohomology_bijective f y hbc)
  have h := map_mem_pow_smul_top e.symm.toLinearMap (stalkMaximalIdeal y) m hx
  rwa [show e.symm.toLinearMap (stalkToCohomology f y x) = x from e.symm_apply_apply x] at h

/-- An element of the stalk that is zero on `X_n` is zero in `H⁰(X', 𝒪_{X'} / 𝓘ⁿ)`. -/
private theorem map_baseQuotientπ_stalkToCohomology_eq_zero (n : ℕ)
    {x : pushforwardStalkModule f y} (hx : infinitesimalStalkRestrict f y n x = 0) :
    (((moduleGlobalSections (stalkBaseChange f y)).rightDerived 0).map
      (baseQuotientπ f y n)).hom (stalkToCohomology f y x) = 0 :=
  (quotToInfinitesimal_bijective f y n).1
    (((quotToInfinitesimal_stalk f y n x).trans hx).trans (quotToInfinitesimal_zero f y n).symm)

end Transport

/-- **Theorem on formal functions.** Let `f : X ⟶ Y` be proper with `Y` locally Noetherian and `y` a
point of `Y`. Then the completion of `(f_* 𝒪_X)_y` is the limit of the `Γ(X_n, 𝒪)`, for the
infinitesimal neighborhoods `X_n` of the fibre over `y`. -/
theorem isFormalFunctionsStalk (f : X ⟶ Y) [IsProper f] [IsLocallyNoetherian Y] (y : Y) :
    IsFormalFunctionsStalk f y := by
  have hA : IsNoetherianRing ↥(Y.presheaf.stalk y) := inferInstance
  have : IsLocallyNoetherian (stalkBaseChange f y) := inferInstance
  have hcoh : SheafOfModules.IsCoherent (Scheme.unitModule (stalkBaseChange f y)) :=
      (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _)
  have hbc := bijective_stalkBaseChangeRestrictHom f y
  obtain ⟨c, hker, -, hrange⟩ :=
    @exists_uniform_bound_cohomology_idealPowerQuotient ↥(Y.presheaf.stalk y) _ hA _
      (stalkBaseChangeStructure f y) inferInstance (stalkMaximalIdeal y)
      (Scheme.unitModule (stalkBaseChange f y)) hcoh 0
  refine isFormalFunctionsStalk_of_uniformBounds f y c (fun n hn x hx ↦ ?_)
    (fun n k hnk hc ↦ ?_)
  · exact mem_pow_smul_top_of_stalkToCohomology_mem f y hbc _ (hker n hn
      (LinearMap.mem_ker.2 (map_baseQuotientπ_stalkToCohomology_eq_zero f y n
        (LinearMap.mem_ker.1 hx))))
  · refine Submodule.ext fun t ↦ ⟨?_, ?_⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨z, hz⟩ := (quotToInfinitesimal_bijective f y k).2 s
      obtain ⟨v, hv⟩ := LinearMap.mem_range.1 ((hrange n k hc).le (LinearMap.mem_range_self _ z))
      obtain ⟨a, ha⟩ := (stalkToCohomology_bijective f y hbc).2 v
      exact ⟨a, by rw [← quotToInfinitesimal_stalk f y n a, ha, hv,
        quotToInfinitesimal_drop f y hnk z, hz]⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨z, hz⟩ := LinearMap.mem_range.1
        ((hrange n k hc).ge (LinearMap.mem_range_self _ (stalkToCohomology f y a)))
      exact ⟨quotToInfinitesimal f y k z,
        by rw [← quotToInfinitesimal_drop f y hnk z, hz]; exact quotToInfinitesimal_stalk f y n a⟩

/-- Let `f : X ⟶ Y` be proper with `Y` locally Noetherian and `y` a point of `Y`. Then every
idempotent function on the fibre over `y` is the restriction of a function on `f⁻¹(U)`, for some
open `U` that contains `y`. -/
theorem extendsOverNeighbourhood_of_isLocallyNoetherian (f : X ⟶ Y) [IsProper f]
    [IsLocallyNoetherian Y] (y : Y) (e : Γ(f.fiber y, ⊤)) (he : IsIdempotentElem e) :
    DCAG.AlgebraicGeometry.Fibres.ExtendsOverNeighbourhood f y e :=
  extendsOverNeighbourhood_of_isFormalFunctionsStalk f y (isFormalFunctionsStalk f y) e he

end DCAG.FormalFunctions
