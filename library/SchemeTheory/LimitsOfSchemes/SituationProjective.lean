/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SituationProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.Basic
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing

/-!
# Projective space as a top-degree base-change situation

The higher direct images of a quasi-coherent module along `ℙⁿ_R ⟶ Spec R` vanish above `n`, and so
do those along every base change.

## Main definitions

* `DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation.ofProjectiveSpace`: the situation of
  `ℙⁿ_R ⟶ Spec R` in degree `n`.

## Main results

* `DCAG.ProjectiveCohomology.isZero_rightDerivedPlus_pushforward_of_lt`: the vanishing.
*
  `DCAG.AlgebraicGeometry.TopDegreeBaseChangeSituation.isZero_rightDerivedPlus_pushforward_baseChange_projectiveSpace`:
  the vanishing after base change.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.CechSheaf

universe u

attribute [local instance] HasDerivedCategory.standard

noncomputable section

namespace DCAG.Cohomology.AffineBase

/-- The derived functor of global sections as modules vanishes at `ℱ` in degree `q` if and only if
`H^q(X, ℱ)` does. -/
theorem isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup
    (X : Scheme.{u}) (F : X.Modules) (q : ℕ) :
    IsZero (((moduleGlobalSections X).rightDerivedPlus (q : ℤ)).obj F) ↔
      IsZero (Hgroup X.ringCatSheaf ⊤ q F) :=
  (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff (moduleGlobalSections X) q F).symm.trans
    (DCAG.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
      X.ringCatSheaf ⊤ q F)

end DCAG.Cohomology.AffineBase

namespace DCAG.ProjectiveCohomology

open DCAG.Cohomology.AffineBase

variable (n : ℕ) (R : CommRingCat.{u})

/-- The intersection of two standard charts of projective `n`-space over a ring is compact. -/
theorem isCompact_chart_inf (i j : Fin (n + 1)) :
    IsCompact ((chart n R i ⊓ chart n R j : (projectiveSpaceOverRing n R).Opens) :
      Set (projectiveSpaceOverRing n R)) := by
  have h : (⨅ k, chart n R (![i, j] k)) = chart n R i ⊓ chart n R j :=
    le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
      (le_iInf fun k ↦ by fin_cases k <;> simp)
  have hc := isAffineOpen_iInf_chart n R (![i, j])
  rw [h] at hc
  exact hc.isCompact

/-- Projective `n`-space over a ring is quasi-compact. -/
instance compactSpace_projectiveSpaceOverRing : CompactSpace (projectiveSpaceOverRing n R) := by
  rw [← isCompact_univ_iff]
  have h : (Set.univ : Set (projectiveSpaceOverRing n R)) =
      ⋃ i, (chart n R i : Set (projectiveSpaceOverRing n R)) := by
    have hcov := iSup_chart_eq_top n R
    rw [← SetLike.coe_set_eq] at hcov
    simpa using hcov.symm
  rw [h]
  exact isCompact_iUnion fun i ↦ (isAffineOpen_chart n R i).isCompact

/-- Projective `n`-space over a ring is quasi-separated. -/
instance quasiSeparatedSpace_projectiveSpaceOverRing :
    QuasiSeparatedSpace (projectiveSpaceOverRing n R) :=
  AlgebraicGeometry.Scheme.quasiSeparatedSpace_of_isOpenCover (chart n R)
    (iSup_chart_eq_top n R) (isAffineOpen_chart n R)
    fun i j ↦ by simpa using isCompact_chart_inf n R i j

open DCAG.AlgebraicGeometry.TopDegreeBaseChange in
/-- The higher direct images of a quasi-coherent module along `ℙⁿ_R ⟶ Spec R` vanish above `n`. -/
theorem isZero_rightDerivedPlus_pushforward_of_lt
    (i : ℤ) (hi : (n : ℤ) < i) (F : (projectiveSpaceOverRing n R).Modules)
    [F.IsQuasicoherent] :
    IsZero (((Scheme.Modules.pushforward
      ((projectiveSpaceOverRing n R) ↘ (Spec R))).rightDerivedPlus i).obj F) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, (q : ℤ) = i :=
    ⟨i.toNat, Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg n) hi.le)⟩
  exact isZero_rightDerivedPlus_pushforward_of_isZero_cohomology _ (q : ℤ) F
    ((isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup _ F q).mpr
      (isZero_Hgroup_of_lt n R F q (by exact_mod_cast hi)))

end DCAG.ProjectiveCohomology

namespace DCAG.AlgebraicGeometry

namespace TopDegreeBaseChangeSituation

open DCAG.ProjectiveCohomology

/-- The top-degree base-change situation of projective `n`-space over a ring, of top degree `n`. -/
def ofProjectiveSpace (n : ℕ) (R : CommRingCat.{u}) {X' Y' : Scheme.{u}}
    (g' : X' ⟶ projectiveSpaceOverRing n R) (f' : X' ⟶ Y') (g : Y' ⟶ Spec R)
    (sq : IsPullback g' f' ((projectiveSpaceOverRing n R) ↘ (Spec R)) g) :
    TopDegreeBaseChangeSituation.{u} where
  X := projectiveSpaceOverRing n R
  Y := Spec R
  f := (projectiveSpaceOverRing n R) ↘ (Spec R)
  d := n
  isCompact_X := inferInstance
  isQuasiSeparated_X := inferInstance
  isCompact_Y := inferInstance
  isQuasiSeparated_Y := inferInstance
  vanishes_above i hi F hF :=
    have := hF
    isZero_rightDerivedPlus_pushforward_of_lt n R i hi F
  X' := X'
  Y' := Y'
  g' := g'
  f' := f'
  g := g
  isPullback := sq

section Projections

variable (n : ℕ) (R : CommRingCat.{u}) {X' Y' : Scheme.{u}}
  (g' : X' ⟶ projectiveSpaceOverRing n R) (f' : X' ⟶ Y') (g : Y' ⟶ Spec R)
  (sq : IsPullback g' f' ((projectiveSpaceOverRing n R) ↘ (Spec R)) g)

/-- The top degree of `ofProjectiveSpace n R g' f' g sq` is `n`. -/
@[simp]
theorem ofProjectiveSpace_d : (ofProjectiveSpace n R g' f' g sq).d = n := rfl

/-- The morphism of `ofProjectiveSpace n R g' f' g sq` is the structure morphism of `ℙⁿ_R`. -/
@[simp]
theorem ofProjectiveSpace_f :
    (ofProjectiveSpace n R g' f' g sq).f = (projectiveSpaceOverRing n R) ↘ (Spec R) := rfl

/-- The base-changed morphism of `ofProjectiveSpace n R g' f' g sq` is `f'`. -/
@[simp]
theorem ofProjectiveSpace_f' : (ofProjectiveSpace n R g' f' g sq).f' = f' := rfl

end Projections

/-- For every base change `f'` of `ℙⁿ_R ⟶ Spec R`, the higher direct images of a quasi-coherent
module along `f'` vanish above `n`. -/
theorem isZero_rightDerivedPlus_pushforward_baseChange_projectiveSpace
    (n : ℕ) (R : CommRingCat.{u}) {X' Y' : Scheme.{u}}
    (g' : X' ⟶ projectiveSpaceOverRing n R) (f' : X' ⟶ Y') (g : Y' ⟶ Spec R)
    (sq : IsPullback g' f' ((projectiveSpaceOverRing n R) ↘ (Spec R)) g)
    (i : ℤ) (hi : (n : ℤ) < i) (F' : X'.Modules) [F'.IsQuasicoherent] :
    IsZero (((Scheme.Modules.pushforward f').rightDerivedPlus i).obj F') := by
  have : (show (ofProjectiveSpace n R g' f' g sq).X'.Modules from F').IsQuasicoherent :=
    inferInstanceAs F'.IsQuasicoherent
  exact TopDegreeBaseChange.isZero_rightDerivedPlus_pushforward_baseChange
    (ofProjectiveSpace n R g' f' g sq) i hi
    (show (ofProjectiveSpace n R g' f' g sq).X'.Modules from F')

end TopDegreeBaseChangeSituation

end DCAG.AlgebraicGeometry

end
