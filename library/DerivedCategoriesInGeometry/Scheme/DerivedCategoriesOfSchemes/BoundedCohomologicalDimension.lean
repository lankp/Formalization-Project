/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TotalDirectImage/BoundedCohomologicalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.Cohomology.UniformVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import Preliminaries.SetTheory.Pullback
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationHomology
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.CohomologyPresheafSheafification
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections
public import Preliminaries.CohomologyOfSheaves.HigherDirectImageAffine.BasisVanishing
public import Preliminaries.CohomologyOfSheaves.RingedSpace.DerivedPushforward
public import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import SchemeTheory.CohomologyOfSchemes.TotalDirectImage.PreimageSectionsVanishing

/-!
# Bounded cohomological dimension of a quasi-compact quasi-separated morphism

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes with `S` quasi-compact.
There is an integer `N`, depending only on `f`, such that `H^m(Rf_* E) = 0` for `m ≥ b + N` if `E`
has quasi-coherent cohomology sheaves and `H^m(E) = 0` for `m > b` [Stacks, Tag 08D5].

## Main results

* `AlgebraicGeometry.isZero_homology_derivedPushforward_of_isBasis`: the bound holds for every
  morphism `f`, if the cohomology of quasi-coherent modules over the preimages of a basis of opens
  of `S` vanishes in degrees `≥ N`.
* `AlgebraicGeometry.exists_isZero_homology_derivedPushforward`: the bound for a quasi-compact and
  quasi-separated morphism.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedSectionsLeray
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward)
open DCAG.Cohomology.OpenSubspace (derivedSectionsOnOpen)
open DCAG.Cohomology.SiteCohomologyPresheaf (totalRightDerivedMapDerivedCategoryIso)
open DCAG.Cohomology.HypercohomologyEdge
  (derivedSectionsPresheaf sheafificationCohomologyPresheafIso)
open DCAG.Cohomology.OpenSubspace (cohomologyPresheafEvaluationIso)

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)

/-- Sections over `f⁻¹ V` of an `𝒪_X`-module, as an abelian group. -/
private abbrev sectionsOnPreimageGroup : X.Modules ⥤ AddCommGrpCat.{u} :=
  secF.{u, u, u} X.ringCatSheaf (f ⁻¹ᵁ V)

private instance sectionsOnPreimageGroup_additive :
    (sectionsOnPreimageGroup f V).Additive :=
  ⟨by intros; rfl⟩

/-- Sections over `f⁻¹ V` commute with countable products. -/
private instance sectionsOnPreimageGroup_preservesCountableProducts :
    PreservesLimitsOfShape (Discrete ℕ) (sectionsOnPreimageGroup f V) :=
  inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
    (SheafOfModules.evaluation X.ringCatSheaf (op (f ⁻¹ᵁ V)) ⋙
      forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj (op (f ⁻¹ᵁ V)))) AddCommGrpCat.{u}))

/-- The unbounded total right derived functor `R Γ(f⁻¹ V, -) : D(𝒪_X) ⥤ D(Ab)` of the
abelian-group-valued sections over `f⁻¹ V`. -/
private abbrev derivedSectionsOnPreimageGroup :
    DerivedCategory X.Modules ⥤ DerivedCategory AddCommGrpCat.{u} :=
  ((sectionsOnPreimageGroup f V).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-- Derived abelian-group-valued sections over `V` of a derived direct image agree with derived
sections over `f⁻¹ V`, as functors `D(𝒪_X) ⥤ D(Ab)`. -/
private def derivedSectionsOnPreimageGroupIso :
    derivedSectionsOnPreimageGroup f V ≅
      derivedPushforward f.toLRSHom.toShHom ⋙ derivedSectionsOnOpen S.ringCatSheaf V :=
  (totalRightDerivedMapDerivedCategoryIso (preimageSections f.toLRSHom.toShHom V)
      (forget₂ (ModuleCat.{u} ((structureSheafRing S.toRingedSpace).obj.obj (op V)))
        AddCommGrpCat.{u})).symm ≪≫
    Functor.isoWhiskerRight (derivedSectionsPushforwardIso f.toLRSHom.toShHom V).symm
      ((forget₂ (ModuleCat.{u} ((structureSheafRing S.toRingedSpace).obj.obj (op V)))
        AddCommGrpCat.{u}).mapDerivedCategory) ≪≫
    Functor.isoWhiskerLeft (derivedPushforward f.toLRSHom.toShHom)
      (totalRightDerivedMapDerivedCategoryIso (sectionsOverOpen S.toRingedSpace V)
        (forget₂ (ModuleCat.{u} ((structureSheafRing S.toRingedSpace).obj.obj (op V)))
          AddCommGrpCat.{u}))

/-- Let `f : X ⟶ S` be a morphism of schemes and `B` a basis of the opens of `S` such that the
cohomology of quasi-coherent `𝒪_X`-modules over `f⁻¹ V` vanishes in degrees `≥ N` for `V ∈ B`. Then
`H^m(Rf_* E) = 0` for `m ≥ b + N` if `E` has quasi-coherent cohomology sheaves and lies in degrees
`≤ b`. -/
theorem isZero_homology_derivedPushforward_of_isBasis {N : ℕ} {B : Set S.Opens}
    (hB : Opens.IsBasis B)
    (hvan : ∀ V ∈ B, ∀ M : X.Modules, M.IsQuasicoherent → ∀ p : ℤ, (N : ℤ) ≤ p →
      IsZero (((secF.{u, u, u} X.ringCatSheaf (f ⁻¹ᵁ V)).rightDerivedPlus p).obj M))
    (E : DerivedCategory.{u + 1} X.Modules)
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) (m : ℤ) (hm : b + (N : ℤ) ≤ m) :
    IsZero ((DerivedCategory.homologyFunctor S.Modules m).obj
      ((derivedPushforward f.toLRSHom.toShHom).obj E)) := by
  set O := S.ringCatSheaf
  set K := (derivedPushforward f.toLRSHom.toShHom).obj E
  let P : PresheafOfModules O.obj :=
    (DerivedCategory.homologyFunctor _ m).obj ((derivedSectionsPresheaf O).obj K)
  have hPre (W) (hW : W ∈ B) : IsZero (P.presheaf.obj (op W)) := by
    have h := isLE_rightDerivedFunctor_obj_of_isZero X (sectionsOnPreimageGroup f W)
      (derivedSectionsOnPreimageGroup f W)
      (((sectionsOnPreimageGroup f W).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)))
      N (fun M hM p hp ↦ hvan W hW M hM p hp) E hcoh b hE
    have hz : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} m).obj
        ((derivedSectionsOnPreimageGroup f W).obj E)) :=
      DerivedCategory.isZero_of_isLE _ (b + (N : ℤ) - 1) m (by lia)
    exact (hz.of_iso (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} m).mapIso
      ((derivedSectionsOnPreimageGroupIso f W).app E)).symm)).of_iso
      ((cohomologyPresheafEvaluationIso O W m).app K)
  exact (DCAG.Topology.BasisVanishing.isZero_sheafification_of_isZero_on_basis
    (R := O) P hB hPre).of_iso
    ((sheafificationCohomologyPresheafIso O m).app K).symm

/-- For a quasi-compact and quasi-separated morphism `f : X ⟶ S` with `S` quasi-compact there is an
integer `N` such that `H^m(Rf_* E) = 0` for `m ≥ b + N` if `E` has quasi-coherent cohomology sheaves
and lies in degrees `≤ b`. -/
@[stacks 08D5 "part (2)"]
theorem exists_isZero_homology_derivedPushforward (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] [CompactSpace S] :
    ∃ N : ℤ, ∀ E : DerivedCategory X.Modules,
      (∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent) →
      ∀ b : ℤ, E.IsLE b → ∀ m : ℤ, b + N ≤ m →
      IsZero ((DerivedCategory.homologyFunctor S.Modules m).obj
        ((RingedSpace.derivedPushforward f.toLRSHom.toShHom).obj E)) := by
  obtain ⟨N, B, hB, hvan⟩ := exists_isBasis_isZero_rightDerivedPlus_sectionsOnPreimage f
  exact ⟨N, isZero_homology_derivedPushforward_of_isBasis f hB hvan⟩

end AlgebraicGeometry

end
