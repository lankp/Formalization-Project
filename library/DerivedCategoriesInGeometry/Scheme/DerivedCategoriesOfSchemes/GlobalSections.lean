/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAcyclic/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.Cohomology.UniformVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives

/-!
# The cohomological dimension of derived global sections

Let `X` be a quasi-compact and quasi-separated scheme.  There is an integer `N` such that
`H^p(X, F) = 0` for every quasi-coherent module `F` and every `p ≥ N` ([Stacks, Tag
071L]).  Therefore `RΓ(X, -)` carries the objects of `D(𝒪_X)` with quasi-coherent cohomology in
degrees `≤ d` to objects with cohomology in degrees `≤ d + N - 1` ([Stacks, Tag 08D4]).

## Main results

* `AlgebraicGeometry.exists_isZero_hgroup_top`: the uniform vanishing of the cohomology of
  quasi-coherent modules.
* `AlgebraicGeometry.isLE_rightDerivedSections_obj_of_isQuasicoherent`: the bound on `RΓ(X, -)`.

## References

* [Stacks Project, Tag 071L](https://stacks.math.columbia.edu/tag/071L)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology (sectionsFunctor)
open DCAG.Cohomology.SiteCohomologyPresheaf (totalRightDerivedMapDerivedCategoryIso)
open DCAG.PseudoCoherence (mapDerivedCategoryCompHomologyFunctorIso)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-! ### Global sections as an abelian group -/

/-- The abelian group of global sections of a module on a scheme. -/
abbrev globalSectionsGroup (X : Scheme.{u}) : X.Modules ⥤ AddCommGrpCat.{u} :=
  secF.{u, u, u} X.ringCatSheaf (⊤ : X.Opens)

/-- The functor of global sections is additive. -/
instance globalSectionsGroup_additive (X : Scheme.{u}) : (globalSectionsGroup X).Additive :=
  ⟨rfl⟩

/-- The functor of global sections preserves countable products. -/
instance globalSectionsGroup_preservesCountableProducts (X : Scheme.{u}) :
    PreservesLimitsOfShape (Discrete ℕ) (globalSectionsGroup X) :=
  inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
    (SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens)) ⋙
      forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj (op (⊤ : X.Opens)))) AddCommGrpCat.{u}))

/-- A module whose underlying abelian group is zero is zero. -/
theorem isZero_of_isZero_forget₂ {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    (h : IsZero ((forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj M)) : IsZero M :=
  ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.subsingleton_of_isZero h)

/-! ### Uniform vanishing of cohomology -/

/-- **On a quasi-compact and quasi-separated scheme `X` there is an `N` with `H^p(X, F) = 0` for
every quasi-coherent module `F` and every `p ≥ N`** ([Stacks, Tag 071L]). -/
theorem exists_isZero_hgroup_top (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ N : ℕ, ∀ (F : X.Modules), F.IsQuasicoherent → ∀ p : ℕ, N ≤ p →
      IsZero (Hgroup X.ringCatSheaf (⊤ : X.Opens) p F) := by
  obtain ⟨n, U, hUaff, hUcov⟩ := exists_fin_affine_cover_of_isCompact (⊤ : X.Opens)
    (by simpa using isCompact_univ (X := (X : Type u)))
  refine ⟨X.coverDegreeBound U, fun F hF p hp ↦ ?_⟩
  have : F.IsQuasicoherent := hF
  refine isZero_cohomology_of_coverDegreeBound_le F U hUcov (fun i ↦ (hUaff i).isCompact)
    (fun i A B hA hB hAaff hBaff ↦ ?_) p hp
  have : IsAffine (U i).toScheme := hUaff i
  exact isAffineOpen_inf_of_le (U i) hAaff hBaff hA hB

/-- On a quasi-compact and quasi-separated scheme there is an `N` such that the right derived
functors of global sections vanish on quasi-coherent modules in degrees `≥ N`. -/
theorem exists_isZero_rightDerivedPlus_globalSectionsGroup (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ N : ℕ, ∀ M : X.Modules, M.IsQuasicoherent → ∀ p : ℤ, (N : ℤ) ≤ p →
      IsZero (((globalSectionsGroup X).rightDerivedPlus p).obj M) := by
  obtain ⟨N, hN⟩ := exists_isZero_hgroup_top X
  refine ⟨N, fun M hM p hp ↦ ?_⟩
  have : M.IsQuasicoherent := hM
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = (k : ℤ) :=
    ⟨p.toNat, (Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg N) hp)).symm⟩
  exact (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff
    (globalSectionsGroup X) hk M).2 (hN M hM k (by lia))

/-! ### Derived global sections -/

/-- **For `X` quasi-compact and quasi-separated there is an `N` such that `RΓ(X, E)` has cohomology
in degrees `≤ d + N - 1` for every object `E` of `D(𝒪_X)` with quasi-coherent cohomology in degrees
`≤ d`** ([Stacks, Tag 08D4]). -/
theorem isLE_rightDerivedSections_obj_of_isQuasicoherent (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X]
    (RΓ : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, ⊤)))
    (α : (sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΓ)
    [RΓ.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))] :
    ∃ N : ℤ, ∀ (E : DerivedCategory X.Modules) (d : ℤ),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) →
      E.IsLE d → (RΓ.obj E).IsLE (d + N - 1) := by
  obtain ⟨N, hN⟩ := exists_isZero_rightDerivedPlus_globalSectionsGroup X
  refine ⟨(N : ℤ), fun E d hcoh hE ↦ ?_⟩
  let T := forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}
  let W := HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)
  let RG := ((sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh W
  let αG := ((sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh W
  let RGrp := ((globalSectionsGroup X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh W
  let αGrp := ((globalSectionsGroup X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh W
  have hbound : (RGrp.obj E).IsLE (d + (N : ℤ) - 1) :=
    isLE_rightDerivedFunctor_obj_of_isZero X (globalSectionsGroup X) RGrp αGrp N hN E hcoh
      d hE
  let e : RΓ ≅ RG := Functor.rightDerivedUnique RΓ RG α αG W
  let eT : RG ⋙ T.mapDerivedCategory ≅ RGrp :=
    totalRightDerivedMapDerivedCategoryIso (sectionsFunctor X ⊤) T
  rw [DerivedCategory.isLE_iff]
  intro m hm
  have hz : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} m).obj (RGrp.obj E)) :=
    DerivedCategory.isZero_of_isLE _ (d + (N : ℤ) - 1) m (by lia)
  have hz' : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} m).obj
      (T.mapDerivedCategory.obj (RΓ.obj E))) :=
    hz.of_iso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} m).mapIso
      (T.mapDerivedCategory.mapIso (e.app E) ≪≫ eT.app E))
  exact isZero_of_isZero_forget₂ _
    (hz'.of_iso ((mapDerivedCategoryCompHomologyFunctorIso T m).app (RΓ.obj E)).symm)

end AlgebraicGeometry

end
