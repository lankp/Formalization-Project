/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/BoundedDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.Simplicial.ExtChangeOfUniverse
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Exactness
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.QuasiCoherentAdjoint
public import Preliminaries.DerivedCategories.BrownRepresentabilityShrinkHoms
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived
public import Preliminaries.DerivedCategories.ProjectiveHomologyCoproduct
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.ModuleDirectSums
public import SchemeTheory.Descent.QuasiCoherent.Effective

/-!
# Derived direct images commute with uniformly bounded direct sums

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes. For a family of objects
of `D(𝒪_X)` that all have cohomology in degrees `a` to `b` only, `Rf_*` commutes with the direct
sum. By truncation this reduces to a family of modules in one degree, where the higher direct images
commute with direct sums.

## Main definitions

* `DCAG.Duality.DerivedPushforward.singleCompDerivedPushforwardHomologyIso`:
  `H^m(Rf_*(F[-a])) ≅ R^{m-a}f_* F`.

## Main results

* `DCAG.Duality.DerivedPushforward.isIso_sigmaComparison_of_isGE_isLE`

## References

* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
* [Stacks Project, Tag 07TB](https://stacks.math.columbia.edu/tag/07TB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w u

namespace DCAG.Duality.DerivedPushforward

attribute [local instance]
  DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-! ### `H^m(Rf_*(F[-a])) ≅ R^{m-a}f_* F` -/

/-- For a module `F` in degree `a`, `H^m(Rf_* F) ≅ R^{m-a}f_* F`, naturally in `F`. -/
def singleCompDerivedPushforwardHomologyIso (a m : ℤ) (n : ℕ) (hn : m - a = n) :
    DerivedCategory.singleFunctor X.Modules a ⋙ DCAG.Duality.derivedPushforward f ⋙
        DerivedCategory.homologyFunctor Y.Modules m ≅
      (Scheme.Modules.pushforward f).rightDerived n :=
  DCAG.DerivedFunctor.singleShiftCompDerivedCompHomologyIsoRightDerived
    (Scheme.Modules.pushforward f) (DCAG.Duality.derivedPushforward f)
    ((DCAG.Duality.homotopyPushforward f).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)))
    DCAG.Cohomology.Localization.enoughKInjectives a m n hn

variable [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiSeparated f]

/-! ### The base case: a family placed in a single degree -/

/-- `isIso_sigmaComparison_comp_homology_singleFunctor` in the degrees `m ≥ a`. -/
private theorem isIso_sigmaComparison_comp_homology_singleFunctor_of_le
    (a m : ℤ) (hle : a ≤ m) {α : Type u} (M : α → X.Modules) :
    IsIso (sigmaComparison
      (DCAG.Duality.derivedPushforward f ⋙ DerivedCategory.homologyFunctor Y.Modules m)
      (fun j ↦ (DerivedCategory.singleFunctor X.Modules a).obj (M j))) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m - a = (n : ℤ) := ⟨(m - a).toNat, by lia⟩
  have hRn : PreservesColimitsOfShape (Discrete α)
      ((Scheme.Modules.pushforward f).rightDerived n) :=
    DCAG.AlgebraicGeometry.HigherDirectImage.preservesColimitsOfShape_discrete_rightDerived
      f n α
  have hcomp : PreservesColimitsOfShape (Discrete α)
      (DerivedCategory.singleFunctor X.Modules a ⋙ DCAG.Duality.derivedPushforward f ⋙
        DerivedCategory.homologyFunctor Y.Modules m) :=
    (preservesColimitsOfShape_iff_of_natIso
      (singleCompDerivedPushforwardHomologyIso f a m n hn)).2 hRn
  have h₂ : IsIso (sigmaComparison (DerivedCategory.singleFunctor X.Modules a) M) :=
    isIso_sigmaComparison_of_preservesColimit _ M
      (DerivedCategory.preservesColimitsOfShape_discrete_singleFunctor α a).preservesColimit
  have h₁ : IsIso (sigmaComparison (DerivedCategory.singleFunctor X.Modules a ⋙
      (DCAG.Duality.derivedPushforward f ⋙
        DerivedCategory.homologyFunctor Y.Modules m)) M) :=
    isIso_sigmaComparison_of_preservesColimit _ M hcomp.preservesColimit
  rw [sigmaComparison_comp] at h₁
  exact IsIso.of_isIso_comp_right _
    ((DCAG.Duality.derivedPushforward f ⋙
      DerivedCategory.homologyFunctor Y.Modules m).map
        (sigmaComparison (DerivedCategory.singleFunctor X.Modules a) M))

/-- For a family of modules in degree `a`, `H^m(Rf_* -)` commutes with the direct sum. -/
theorem isIso_sigmaComparison_comp_homology_singleFunctor
    (a m : ℤ) {α : Type u} (M : α → X.Modules) :
    IsIso (sigmaComparison
      (DCAG.Duality.derivedPushforward f ⋙ DerivedCategory.homologyFunctor Y.Modules m)
      (fun j ↦ (DerivedCategory.singleFunctor X.Modules a).obj (M j))) := by
  rcases le_or_gt a m with hle | hlt
  · exact isIso_sigmaComparison_comp_homology_singleFunctor_of_le f a m hle M
  · have hzero : ∀ (E : DerivedCategory X.Modules), E.IsGE a →
        IsZero ((DCAG.Duality.derivedPushforward f ⋙
          DerivedCategory.homologyFunctor Y.Modules m).obj E) := fun E _ ↦ by
      have hge : ((DCAG.Duality.derivedPushforward f).obj E).IsGE a :=
        DCAG.DerivedFunctor.isGE_totalRightDerived_obj (Scheme.Modules.pushforward f) _ a
      exact DerivedCategory.isZero_of_isGE _ a m (by lia)
    refine IsZero.isIso ?_ (hzero _ ?_) _
    · exact DCAG.Duality.isZero_sigmaObj _ fun j ↦ hzero _ inferInstance
    · exact DCAG.Duality.isGE_sigmaObj X.Modules _ a fun _ ↦ inferInstance

/-- For a family of modules in degree `a`, `Rf_*` commutes with the direct sum. -/
theorem isIso_sigmaComparison_singleFunctor_obj (a : ℤ) {α : Type u} (M : α → X.Modules) :
    IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f)
      (fun j ↦ (DerivedCategory.singleFunctor X.Modules a).obj (M j))) := by
  rw [DerivedCategory.isIso_iff]
  intro m
  refine isIso_map_sigmaComparison_of_isIso_comp _ _ _
    (isIso_sigmaComparison_comp_homology_singleFunctor f a m M) ?_
  exact isIso_sigmaComparison_of_preservesColimit _ _
    (DCAG.Duality.preservesColimitsOfShape_derivedHomologyFunctor Y.Modules m).preservesColimit

/-- For a family of objects with cohomology in degree `a` only, `Rf_*` commutes with the direct sum.
-/
theorem isIso_sigmaComparison_of_isGE_isLE_self (a : ℤ) {α : Type u}
    (E : α → DerivedCategory X.Modules)
    (hge : ∀ j, (E j).IsGE a) (hle : ∀ j, (E j).IsLE a) :
    IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f) E) := by
  have hex : ∀ j, ∃ N : X.Modules,
      Nonempty (E j ≅ (DerivedCategory.singleFunctor X.Modules a).obj N) := by
    intro j
    have := hge j
    have := hle j
    exact DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (E j) a
  choose N hN using hex
  have hpres : PreservesColimit
      (Discrete.functor fun j ↦ (DerivedCategory.singleFunctor X.Modules a).obj (N j))
      (DCAG.Duality.derivedPushforward f) :=
    preservesColimit_discreteFunctor_of_isIso_sigmaComparison _ _
      (isIso_sigmaComparison_singleFunctor_obj f a N)
  have hdiag : (Discrete.functor fun j ↦ (DerivedCategory.singleFunctor X.Modules a).obj (N j))
      ≅ Discrete.functor E :=
    Discrete.natIso fun i ↦ ((hN i.as).some).symm
  exact isIso_sigmaComparison_of_preservesColimit _ E
    (preservesColimit_of_iso_diagram (DCAG.Duality.derivedPushforward f) hdiag)

/-! ### The dévissage -/

/-- For a family of objects with cohomology in degrees `a` to `b` only, where `b - a ≤ k`, `Rf_*`
commutes with the direct sum. -/
theorem isIso_sigmaComparison_of_isGE_isLE_aux {α : Type u} :
    ∀ (k : ℕ) (a b : ℤ), b - a ≤ (k : ℤ) →
      ∀ E : α → DerivedCategory X.Modules, (∀ j, (E j).IsGE a) → (∀ j, (E j).IsLE b) →
      IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f) E) := by
  intro k
  induction k with
  | zero =>
      intro a b hba E hge hle
      refine isIso_sigmaComparison_of_isGE_isLE_self f a E hge fun j ↦ ?_
      have := hle j
      exact DerivedCategory.TStructure.t.isLE_of_le (E j) b a (by lia)
  | succ k ih =>
      intro a b hba E hge hle
      have h₁ : IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f)
          fun j ↦ (DerivedCategory.TStructure.t.truncLE a).obj (E j)) := by
        refine isIso_sigmaComparison_of_isGE_isLE_self f a _ (fun j ↦ ?_) (fun _ ↦ ?_)
        · have := hge j
          infer_instance
        · infer_instance
      have h₃ : IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f)
          fun j ↦ (DerivedCategory.TStructure.t.truncGT a).obj (E j)) := by
        refine ih (a + 1) b (by lia) _ (fun _ ↦ ?_) (fun j ↦ ?_)
        · infer_instance
        · have := hle j
          infer_instance
      exact isIso_sigmaComparison_of_distTriang (DCAG.Duality.derivedPushforward f)
        (fun j ↦ (DerivedCategory.TStructure.t.truncLEι a).app (E j))
        (fun j ↦ (DerivedCategory.TStructure.t.truncGTπ a).app (E j))
        (fun j ↦ (DerivedCategory.TStructure.t.truncGTδLE a).app (E j))
        (fun j ↦ DerivedCategory.TStructure.t.triangleLEGT_distinguished a (E j))
        h₁ h₃

/-- For a family of objects with cohomology in degrees `a` to `b` only, `Rf_*` commutes with the
direct sum. -/
theorem isIso_sigmaComparison_of_isGE_isLE {α : Type u} (a b : ℤ)
    (E : α → DerivedCategory X.Modules) (hge : ∀ j, (E j).IsGE a) (hle : ∀ j, (E j).IsLE b) :
    IsIso (sigmaComparison (DCAG.Duality.derivedPushforward f) E) :=
  isIso_sigmaComparison_of_isGE_isLE_aux f (b - a).toNat a b (by lia) E hge hle

end DCAG.Duality.DerivedPushforward

end
