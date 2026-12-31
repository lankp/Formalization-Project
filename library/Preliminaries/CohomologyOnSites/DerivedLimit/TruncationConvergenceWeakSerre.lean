/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/TruncationConvergenceWeakSerre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationTowerConvergence
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory

/-!
# Convergence of the truncation tower for a weak Serre subcategory

In the situation of Laszlo and Olsson, let `E` be an object of `D(O)` with cohomology in the weak
Serre subcategory `A`.

## Main results

* `DCAG.Cohomology.isIso_to_isDerivedLimit_truncGETower_of_derivedCategoryB`: `E` is the derived
  limit of its truncations `τ_{≥ -n} E`.
* `DCAG.Cohomology.hasProduct_truncGETower_of_enoughInjectives`: the truncations of an object have
  a product in the derived category.

## References

* [Stacks Project, Tag 0D6S](https://stacks.math.columbia.edu/tag/0D6S)
* [Stacks Project, Tag 0D6R](https://stacks.math.columbia.edu/tag/0D6R)
* [Stacks Project, Tag 0BK7](https://stacks.math.columbia.edu/tag/0BK7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u wRing wModule

namespace DCAG.Cohomology

attribute [local instance] HasDerivedCategory.standard

/-- Let `A` be an abelian category with countable products and enough injectives.  The truncations
`τ_{≥ -n} E` of an object of `D(A)` have a product. -/
theorem hasProduct_truncGETower_of_enoughInjectives {A : Type*} [Category* A] [Abelian A]
    [HasProductsOfShape ℕ A] [EnoughInjectives A] [HasDerivedCategory A]
    (E : DerivedCategory A) :
    HasProduct fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower A E).obj ⟨n⟩ :=
  (DerivedCategory.exists_isDerivedLimit_of_forall_isGE (DCAG.DerivedLimit.truncGETower A E)
    fun n ↦ ⟨-(n : ℤ), inferInstanceAs
      (((DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj E).IsGE (-(n : ℤ)))⟩).choose

/-- In the situation of Laszlo and Olsson the truncations `τ_{≥ -n} E` of an object of `D(O)` have a
product. -/
instance hasProduct_truncGETower_olssonLaszlo
    (S : OlssonLaszloSituation.{v, u, wRing, wModule})
    (E : DerivedCategory (SheafOfModules.{wModule} S.O)) :
    HasProduct fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} S.O) E).obj ⟨n⟩ :=
  hasProduct_truncGETower_of_enoughInjectives E

/-- In the situation of Laszlo and Olsson let `E` be an object of `D(O)` whose cohomology sheaves
lie in the weak Serre subcategory `A`.  Then the canonical map from `E` to every derived limit of
its truncations `τ_{≥ -n} E` is an isomorphism. -/
@[stacks 0D6S]
theorem isIso_to_isDerivedLimit_truncGETower_of_derivedCategoryB
    (S : OlssonLaszloSituation.{v, u, wRing, wModule})
    (E : DerivedCategory (SheafOfModules.{wModule} S.O))
    (hE : DerivedCategoryB.derivedCategoryB S.A E)
    (L : DerivedCategory (SheafOfModules.{wModule} S.O))
    (q : L ⟶ ∏ᶜ fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} S.O) E).obj ⟨n⟩)
    (hL : ∃ δ :
      (∏ᶜ fun n : ℕ ↦
        (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} S.O) E).obj ⟨n⟩) ⟶
          L⟦(1 : ℤ)⟧,
      Triangle.mk q (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦
          (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} S.O) E).obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦
            (DCAG.DerivedLimit.truncGETower
              (SheafOfModules.{wModule} S.O) E).obj ⟨n⟩) (n + 1) ≫
            (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} S.O) E).map
              (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang (DerivedCategory (SheafOfModules.{wModule} S.O)))
    (c : E ⟶ L)
    (hc : ∀ n : ℕ, c ≫ q ≫ Pi.π
      (fun n : ℕ ↦
        (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} S.O) E).obj ⟨n⟩) n =
      (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) :
    IsIso c := by
  obtain ⟨δ, hL⟩ := hL
  exact isIso_to_isDerivedLimit_truncationGETower S.O E S.B S.basis_cover
    (fun V hV _ ↦ S.degreeBound V hV) (fun V hV ↦ (S.coverings V hV).cov)
    (fun V hV ↦ (S.coverings V hV).isCover) (fun V hV ↦ (S.coverings V hV).cofinal)
    (fun V hV 𝒰 h𝒰 i p m hm ↦ S.vanishing V hV 𝒰 h𝒰 i p hm _ (hE (m - (p : ℤ)))) L c q δ hL hc

end DCAG.Cohomology
