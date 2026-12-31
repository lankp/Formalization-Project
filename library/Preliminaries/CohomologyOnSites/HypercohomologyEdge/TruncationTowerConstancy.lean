/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/TruncationTowerConstancy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationTower
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphism
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.SingleObject
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness

/-!
# Hypercohomology of the truncation tower

Let `(C, O)` be a ringed site, `U` an object of `C` and `K` an object of the unbounded derived
category of `O`-modules whose cohomology sheaves have no higher cohomology over `U`. Then
`H^j(U, τ_{≥ -(n + 1)}K) ⟶ H^j(U, τ_{≥ -n}K)` is an isomorphism if `-j ≤ n`.

## Main definitions

* `DCAG.Cohomology.HypercohomologyEdge.derivedSectionsUnit`: the unit of the right derived functor
  `RΓ(U, -)`.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.isIso_homologyMap_derivedSections_truncGETower_map`: this
  statement.

## References

* [Stacks Project, Tag 0BKZ](https://stacks.math.columbia.edu/tag/0BKZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

namespace DCAG.Cohomology.HypercohomologyEdge

universe u v wRing wModule g

attribute [local instance] HasDerivedCategory.standard

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{wRing})
  [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  [IsGrothendieckAbelian.{g} (SheafOfModules.{wModule} O)]
  [EnoughInjectives (SheafOfModules.{wModule} O)]

attribute [local instance] evaluation_additive

/-- The unit of `RΓ(U, -)` as the right derived functor of the sections over `U`. -/
abbrev derivedSectionsUnit (U : C) :
    homotopySections O U ⟶ DerivedCategory.Qh ⋙ derivedSections O U :=
  (homotopySections O U).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ))

omit [EnoughInjectives (SheafOfModules.{wModule} O)] in
/-- The functor `RΓ(U, -)` is triangulated, for a suitable commutation with shifts. -/
lemma exists_isTriangulated_derivedSections (U : C) :
    ∃ _ : (derivedSections O U).CommShift ℤ, (derivedSections O U).IsTriangulated :=
  ⟨Functor.IsRightDerivedFunctor.commShift _ (derivedSectionsUnit O U)
    (HomotopyCategory.quasiIso (SheafOfModules.{wModule} O) (ComplexShape.up ℤ)) ℤ,
    DCAG.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor
      DCAG.Cohomology.Localization.enoughKInjectives _ _ (derivedSectionsUnit O U)⟩

/-- If the cohomology sheaf `H^a(K)` has no higher cohomology over `U`, then
`RΓ(U, τ_{< a + 1}(τ_{≥ a}K))` has no cohomology outside degree `a`. -/
lemma isZero_homology_derivedSections_truncLTGE (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O)) (a b : ℤ) (hb : a + 1 = b)
    (hK : ∀ p : ℕ, 0 < p →
      IsZero (((SheafOfModules.evaluation O (.op U)).rightDerived p).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) a).obj K)))
    (i : ℤ) (hi : i ≠ a) :
    IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{wModule} (O.obj.obj (.op U))) i).obj
      ((derivedSections O U).obj
        ((DerivedCategory.TStructure.t.truncLTGE a b).obj K))) := by
  subst hb
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact DCAG.DerivedFunctor.isZero_homology_totalRightDerived_obj
      (SheafOfModules.evaluation O (.op U)) _ a i hlt
  · obtain ⟨e⟩ := DCAG.TruncationLevel.nonempty_iso_singleFunctor_truncLTGE a K
    exact IsZero.of_iso
      (DCAG.DerivedFunctor.isZero_homologyTotalRightDerived_single_of_rightDerived_isZero
        (SheafOfModules.evaluation O (.op U)) (derivedSections O U) (derivedSectionsUnit O U)
        DCAG.Cohomology.Localization.enoughKInjectives _ hK a i hgt)
      ((DerivedCategory.homologyFunctor
        (ModuleCat.{wModule} (O.obj.obj (.op U))) i).mapIso ((derivedSections O U).mapIso e))

/-- If the cohomology sheaf `H^a(K)` has no higher cohomology over `U`, then
`τ_{≥ a}K ⟶ τ_{≥ a + 1}K` induces an isomorphism on `H^j(U, -)` for every `j > a`. -/
theorem isIso_homologyMap_derivedSections_natTransTruncGEOfLE (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O)) (a b : ℤ) (hb : a + 1 = b)
    (hab : a ≤ b)
    (hK : ∀ p : ℕ, 0 < p →
      IsZero (((SheafOfModules.evaluation O (.op U)).rightDerived p).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) a).obj K)))
    (j : ℤ) (haj : a < j) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{wModule} (O.obj.obj (.op U))) j).map
      ((derivedSections O U).map
        ((DerivedCategory.TStructure.t.natTransTruncGEOfLE a b hab).app K))) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_derivedSections O U
  obtain ⟨δ, hδ⟩ := DCAG.TruncationLevel.exists_distTriang_truncGE
    DerivedCategory.TStructure.t a b hab K
  exact DerivedCategory.isIso_homologyMap_mor₂ _
    ((derivedSections O U).map_distinguished _ hδ) j
    (isZero_homology_derivedSections_truncLTGE O U K a b hb hK j (by lia))
    (isZero_homology_derivedSections_truncLTGE O U K a b hb hK (j + 1) (by lia))

/-- If the cohomology sheaves of `K` have no higher cohomology over `U`, then the transition map
`τ_{≥ -(n + 1)}K ⟶ τ_{≥ -n}K` induces an isomorphism on `H^j(U, -)` if `-j ≤ n`. -/
theorem isIso_homologyMap_derivedSections_truncGETower_map (U : C)
    (K : DerivedCategory (SheafOfModules.{wModule} O))
    (hK : ∀ (q : ℤ) (p : ℕ), 0 < p →
      IsZero (((SheafOfModules.evaluation O (.op U)).rightDerived p).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q).obj K)))
    (j : ℤ) (n : ℕ) (hn : -j ≤ (n : ℤ)) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{wModule} (O.obj.obj (.op U))) j).map
      ((derivedSections O U).map
        ((DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) K).map
          (homOfLE (Nat.le_succ n)).op))) := by
  rw [DCAG.DerivedLimit.truncGETower_map_homOfLE_succ]
  exact isIso_homologyMap_derivedSections_natTransTruncGEOfLE O U K
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by lia) (by lia)
    (hK _) j (by lia)

end DCAG.Cohomology.HypercohomologyEdge

end
