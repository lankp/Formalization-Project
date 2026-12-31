/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/QcqsPushforwardBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardBounds
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.PreimageUniformBound

/-!
# Bounds for the derived direct image along a quasi-compact and quasi-separated morphism

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes and `Y` quasi-compact.
There is an integer `N` such that `Rf_* E` lives in degrees `≤ b + N` for every object `E` of
`D(𝒪_X)` with quasi-coherent cohomology in degrees `≤ b` [Stacks, Tag 08D5], part (2).

## Main results

* `AlgebraicGeometry.isLE_derivedPreimageSections_obj_of_isZero_hgroup`: a bound for
  `RΓ(f⁻¹(V), E)`.
* `AlgebraicGeometry.exists_isLE_derivedPushforward_obj`: the bound for `Rf_* E`.
* `AlgebraicGeometry.exists_isIso_homologyFunctor_map_derivedPushforward_truncGEπ`:
  `H^i(Rf_* E) ≅ H^i(Rf_*(τ_{≥ b} E))` for `i ≥ b + N`.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPushforwardUnit)
open DCAG.Cohomology.DerivedSectionsLeray
  (derivedPreimageSections derivedPreimageSectionsUnit preimageSections)

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance]
  DCAG.Cohomology.UnboundedHigherDirectImage.isGrothendieckAbelian_moduleSheaves

variable {X Y : Scheme.{u}}

/-! ### Sections over an inverse image -/

/-- If `H^p(f⁻¹(V), ℱ) = 0` for all quasi-coherent modules `ℱ` and `p ≥ N`, then the right derived
functors of `Γ(f⁻¹(V), -)` vanish on quasi-coherent modules in degrees `≥ N`. -/
theorem isZero_rightDerivedPlus_preimageSections_of_isZero_hgroup (f : X ⟶ Y)
    (V : Y.Opens) (N : ℕ)
    (hvan : ∀ F : X.Modules, F.IsQuasicoherent → ∀ q : ℕ, N ≤ q →
      IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ V) q F))
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (hM : M.IsQuasicoherent)
    (p : ℤ) (hp : (N : ℤ) ≤ p) :
    IsZero (((preimageSections f.toLRSHom.toShHom V).rightDerivedPlus p).obj M) := by
  have hM' : (M : X.Modules).IsQuasicoherent := hM
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) :=
    ⟨p.toNat, (Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg N) hp)).symm⟩
  refine (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff
    (preimageSections f.toLRSHom.toShHom V) (rfl : ((n : ℕ) : ℤ) = ((n : ℕ) : ℤ)) M).2 ?_
  have hAb := @hvan M hM' n (by exact_mod_cast hp)
  exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.subsingleton_of_isZero
    (hAb.of_iso (((preimageSections f.toLRSHom.toShHom V).rightDerivedCompIso
      (forget₂ (ModuleCat.{u} ((structureSheafRing Y.toRingedSpace).obj.obj (op V)))
        AddCommGrpCat.{u}) n).app M).symm))

/-- Let `H^p(f⁻¹(V), ℱ) = 0` for all quasi-coherent modules `ℱ` and `p ≥ N`. If `E` has
quasi-coherent cohomology in degrees `≤ b`, then `RΓ(f⁻¹(V), E)` lives in degrees `≤ b + N - 1`. -/
theorem isLE_derivedPreimageSections_obj_of_isZero_hgroup (f : X ⟶ Y) (V : Y.Opens)
    (N : ℕ)
    (hvan : ∀ F : X.Modules, F.IsQuasicoherent → ∀ q : ℕ, N ≤ q →
      IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ V) q F))
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).obj E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) :
    ((derivedPreimageSections f.toLRSHom.toShHom V).obj E).IsLE (b + (N : ℤ) - 1) := by
  have hirdf : (derivedPreimageSections f.toLRSHom.toShHom V).IsRightDerivedFunctor
      (derivedPreimageSectionsUnit f.toLRSHom.toShHom V)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
        (ComplexShape.up ℤ)) := inferInstance
  exact @isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus X _ _ _ _ _ _
    (preimageSections f.toLRSHom.toShHom V)
    (DCAG.Cohomology.DerivedSectionsLeray.preimageSections_additive _ _)
    (preservesLimitsOfShape_discrete_nat_preimageSections f V)
    (derivedPreimageSections f.toLRSHom.toShHom V)
    (derivedPreimageSectionsUnit f.toLRSHom.toShHom V) hirdf N
    (fun M hM p hp ↦ isZero_rightDerivedPlus_preimageSections_of_isZero_hgroup f V N hvan M hM
      p hp) E hcoh b hE

/-! ### The derived direct image -/

/-- Let `f` be quasi-compact and quasi-separated and `Y` quasi-compact. There is an integer `N` such
that `Rf_* E` lives in degrees `≤ b + N` if `E` has quasi-coherent cohomology in degrees `≤ b`. -/
@[ega "III 1.4.12" "more general"]
theorem exists_isLE_derivedPushforward_obj (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y] :
    ∃ N : ℕ, ∀ E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).obj E).IsQuasicoherent) →
      ∀ b : ℤ, E.IsLE b →
        ((derivedPushforward f.toLRSHom.toShHom).obj E).IsLE (b + (N : ℤ)) := by
  obtain ⟨N, B, hB, _, hvan⟩ :=
    DCAG.Cohomology.AffineCover.exists_isZero_hgroup_preimage_of_isBasis f
  refine ⟨N, fun E hcoh b hE ↦ ?_⟩
  rw [DerivedCategory.isLE_iff]
  intro i hi
  refine DCAG.Cohomology.UnboundedHigherDirectImage.isZero_homologyDerivedPushforward_of_isBasis
    f.toLRSHom.toShHom hB E i fun V hV ↦ ?_
  have hvan' : ∀ F : X.Modules, F.IsQuasicoherent → ∀ q : ℕ, N + 1 ≤ q →
      IsZero (Hgroup X.ringCatSheaf (f ⁻¹ᵁ V) q F) :=
    fun F hF q hq ↦ hvan V hV F hF q (by lia)
  have := isLE_derivedPreimageSections_obj_of_isZero_hgroup f V (N + 1) hvan' E hcoh b hE
  refine DerivedCategory.isZero_of_isLE _ (b + ((N + 1 : ℕ) : ℤ) - 1) i ?_
  push_cast
  lia

/-- Let `F` be a triangulated functor of derived categories. If `F(τ_{≤ b-1} E)` lives in degrees
`≤ c`, then `H^i(F(E)) ⟶ H^i(F(τ_{≥ b} E))` is an isomorphism for `i > c`. -/
private lemma isIso_homologyFunctor_map_truncGEπ_of_isLE {A B : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] [Category* B] [Abelian B] [HasDerivedCategory B]
    (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ] [F.IsTriangulated]
    (E : DerivedCategory A) (b c i : ℤ) (hi : c < i)
    (h : (F.obj ((DerivedCategory.TStructure.t.truncLE (b - 1)).obj E)).IsLE c) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (F.map ((DerivedCategory.TStructure.t.truncGEπ b).app E))) :=
  DerivedCategory.isIso_homologyMap_mor₂ _
    (F.map_distinguished _
      (DerivedCategory.TStructure.t.triangleLEGE_distinguished (b - 1) b (by lia) E)) i
    (@DerivedCategory.isZero_of_isLE _ _ _ _ _ c i hi h)
    (@DerivedCategory.isZero_of_isLE _ _ _ _ _ c (i + 1) (hi.trans (lt_add_one i)) h)

/-- Let `f` be quasi-compact and quasi-separated and `Y` quasi-compact. There is an integer `N` such
that `H^i(Rf_* E) ⟶ H^i(Rf_*(τ_{≥ b} E))` is an isomorphism for `i ≥ b + N` and all `E` with
quasi-coherent cohomology. -/
theorem exists_isIso_homologyFunctor_map_derivedPushforward_truncGEπ (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y] :
    ∃ N : ℕ, ∀ E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).obj E).IsQuasicoherent) →
      ∀ b i : ℤ, b + (N : ℤ) ≤ i →
        IsIso ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).map
          ((derivedPushforward f.toLRSHom.toShHom).map
            ((DerivedCategory.TStructure.t.truncGEπ b).app E))) := by
  obtain ⟨N, hN⟩ := exists_isLE_derivedPushforward_obj f
  refine ⟨N + 1, fun E hcoh b i hi ↦ ?_⟩
  have hi₀ : b - 1 + (N : ℤ) < i := by push_cast at hi; lia
  have hP := containsZero_isQuasicoherent X
  have _ := SheafOfModules.isGrothendieckAbelianU.{u, u, u} (structureSheafRing X.toRingedSpace)
  let _ := Functor.IsRightDerivedFunctor.commShift (derivedPushforward f.toLRSHom.toShHom)
    (derivedPushforwardUnit f.toLRSHom.toShHom)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ComplexShape.up ℤ)) ℤ
  have _ : (derivedPushforward f.toLRSHom.toShHom).IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward f.toLRSHom.toShHom) _ (derivedPushforwardUnit f.toLRSHom.toShHom)
  exact isIso_homologyFunctor_map_truncGEπ_of_isLE (derivedPushforward f.toLRSHom.toShHom) E b
    (b - 1 + (N : ℤ)) i hi₀ (hN _
      (@DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj _ _ _ _
        (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)) _ hP E hcoh (b - 1))
      (b - 1) (DerivedCategory.TStructure.t.isLE_truncLE_obj E (b - 1) (b - 1) le_rfl))

end AlgebraicGeometry

end
