/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/TruncationConvergenceAcyclicCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationTowerConvergence
public import Preliminaries.SitesAndSheaves.WeaklyContractible

/-!
# Convergence of the truncation tower on acyclic objects

Let `(C, O)` be a site with a sheaf of rings and `E` an object of `D(O)`.

## Main results

* `DCAG.Cohomology.AcyclicCover.isIso_to_isDerivedLimit_truncGETower_of_acyclic`: `E` is the derived
  limit of its truncations `τ_{≥ -n} E` if its cohomology sheaves have no higher cohomology on
  enough objects of `C`.

## References

* [Stacks Project, Tag 0D6P](https://stacks.math.columbia.edu/tag/0D6P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Cohomology.HypercohomologyEdge

namespace DCAG.Cohomology.AcyclicCover

universe u v wRing wModule

attribute [local instance] HasDerivedCategory.standard evaluation_additive

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- If the site has enough objects of a class `B`, then every object has a covering by members of
`B`, indexed in the universe of the site. -/
lemma exists_preZeroHypercover_of_hasEnoughObjects {B : ObjectProperty C}
    (hB : J.HasEnoughObjects B) (U : C) :
    ∃ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i) := by
  obtain ⟨I, Ui, f, hf, hBi⟩ := hB U
  refine ⟨PreZeroHypercover.reindex ⟨I, Ui, f⟩ (Equiv.ulift (α := I)), ?_, fun i ↦ hBi _⟩
  rwa [PreZeroHypercover.sieve₀_reindex]

variable (O : Sheaf J RingCat.{wRing})
  [HasSheafify J AddCommGrpCat.{wModule}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  [EnoughInjectives (SheafOfModules.{wModule} O)]

/-- Let `E` be an object of `D(O)` whose cohomology sheaves have no higher cohomology on the objects
of a class `B`, of which the site has enough.  Then the canonical map from `E` to every derived
limit of its truncations `τ_{≥ -n} E` is an isomorphism.  This is [Stacks, Tag 0D6P] for
`d = 0`. -/
theorem isIso_to_isDerivedLimit_truncGETower_of_acyclic
    (E : DerivedCategory (SheafOfModules.{wModule} O))
    (B : ObjectProperty C)
    (hB : J.HasEnoughObjects B)
    (hvan : ∀ V : C, B V → ∀ p : ℕ, 0 < p → ∀ q : ℤ,
      IsZero (((SheafOfModules.evaluation O (.op V)).rightDerived p).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{wModule} O) q).obj E)))
    [HasProduct fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩]
    (L : DerivedCategory (SheafOfModules.{wModule} O))
    (c : E ⟶ L)
    (p : L ⟶ ∏ᶜ fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩)
    (δ : (∏ᶜ fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧)
    (hL : Triangle.mk p (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦
        (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦
          (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) (n + 1) ≫
          (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).map
            (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang (DerivedCategory (SheafOfModules.{wModule} O)))
    (hc : ∀ n : ℕ, c ≫ p ≫
      Pi.π (fun n : ℕ ↦
        (DCAG.DerivedLimit.truncGETower (SheafOfModules.{wModule} O) E).obj ⟨n⟩) n =
        (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) :
    IsIso c := by
  let S := CofinalCoveringSystem.ofSet B (exists_preZeroHypercover_of_hasEnoughObjects hB)
  exact isIso_to_isDerivedLimit_truncationGETower O E B
    (exists_preZeroHypercover_of_hasEnoughObjects hB) (fun _ _ _ ↦ 0) (fun V _ ↦ (S V).cov)
    (fun V _ ↦ (S V).isCover) (fun V _ ↦ (S V).cofinal)
    (fun V _ 𝒰 h𝒰 i r m hm ↦ hvan (𝒰.X i) (h𝒰.2 i) r (by exact_mod_cast hm) _) L c p δ hL hc

end DCAG.Cohomology.AcyclicCover
