/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/TruncationTowerBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.TruncationTowerAnyModel

/-!
# Quasi-coherent cohomology and derived limits of truncations

## Main results

* `DCAG.TruncationTower.exists_isDerivedLimit_truncGETower_of_isQuasicoherent`: an object with
  quasi-coherent cohomology on a scheme is a derived limit of its truncations, with the truncation
  morphisms as projections.

## References

* [Stacks Project, Tag 08D3](https://stacks.math.columbia.edu/tag/08D3)
-/

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated AlgebraicGeometry DerivedCategory
open DCAG.DerivedLimit

universe v u

namespace DCAG.TruncationTower

/-- Let `E` be an object of `D(𝒪_X)` with quasi-coherent cohomology whose truncations `τ_{≥ -n} E`
have a product.  Then there is a distinguished triangle `E ⟶ ∏ τ_{≥ -n} E ⟶ ∏ τ_{≥ -n} E ⟶ E⟦1⟧`
which presents `E` as their derived limit, and the components of the first morphism are the
truncation morphisms. -/
theorem exists_isDerivedLimit_truncGETower_of_isQuasicoherent
    (X : Scheme.{u}) (E : DerivedCategory X.Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsQuasicoherent)
    [HasProduct fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩] :
    ∃ (p : E ⟶ ∏ᶜ fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩)
      (δ : (∏ᶜ fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk p (Pi.lift fun n : ℕ ↦
          Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n -
            Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) (n + 1) ≫
              (truncGETower X.Modules E).map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang (DerivedCategory X.Modules) ∧
        ∀ n : ℕ, p ≫ Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n =
          (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E := by
  obtain ⟨L, q, δ, hT⟩ := exists_isDerivedLimit (truncGETower X.Modules E)
  let u : E ⟶ ∏ᶜ fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩ :=
    Pi.lift fun n : ℕ ↦ (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E
  have hu (n : ℕ) : u ≫ Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n =
      (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E := Pi.lift_comp_π _ n
  have hu0 : u ≫ (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) (n + 1) ≫
          (truncGETower X.Modules E).map (homOfLE (Nat.le_succ n)).op) = 0 := by
    refine Pi.hom_ext _ _ fun n ↦ ?_
    rw [Category.assoc, Pi.lift_comp_π, Preadditive.comp_sub, hu n, ← Category.assoc, hu (n + 1),
      truncGETower_map_homOfLE_succ, zero_comp]
    exact sub_eq_zero_of_eq (TStructure.t.π_natTransTruncGEOfLE_app _ _ _ E).symm
  obtain ⟨c, hc0⟩ := Triangle.coyoneda_exact₂ _ hT u hu0
  dsimp only [Triangle.mk_mor₁] at hc0
  have hc (n : ℕ) : c ≫ q ≫ Pi.π (fun n : ℕ ↦ (truncGETower X.Modules E).obj ⟨n⟩) n =
      (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E := by
    rw [← Category.assoc, ← hc0]
    exact hu n
  have hiso : IsIso c :=
    isIso_to_isDerivedLimit_truncGETower_of_isQuasicoherent X E hE L c q δ hT hc
  refine ⟨c ≫ q, δ ≫ (inv c)⟦(1 : ℤ)⟧', ?_, fun n ↦ (Category.assoc c q _).trans (hc n)⟩
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (asIso c) (Iso.refl _) (Iso.refl _)
    (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)
  · dsimp only [Triangle.mk_mor₃, Iso.refl_hom, asIso_hom]
    rw [Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]

end DCAG.TruncationTower

end
