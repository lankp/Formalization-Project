/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/TruncationConvergenceUnderBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationTowerConvergence

/-!
# Convergence of the truncation tower under a uniform bound

Let `(C, O)` be a site with a sheaf of rings and `E` an object of `D(O)`.

## Main results

* `DCAG.Cohomology.isIso_to_isDerivedLimit_truncGETower_of_cohomology_vanishing`: `E` is the derived
  limit of its truncations `τ_{≥ -n} E` if the cohomology of its cohomology sheaves vanishes above a
  uniform bound on enough objects of `C`.

## References

* [Stacks Project, Tag 0D6P](https://stacks.math.columbia.edu/tag/0D6P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace DCAG.Cohomology

attribute [local instance] HasDerivedCategory.standard

/-- Let `E` be an object of `D(O)`.  Suppose that every object of the site has a covering by members
of a class `B`, and that `H^p(V, H^q(E)) = 0` for `V ∈ B`, `p > d` and `q < 0`.  Then the canonical
map from `E` to every derived limit of its truncations `τ_{≥ -n} E` is an isomorphism.  This is
[Stacks, Tag 0D6P]. -/
theorem isIso_to_isDerivedLimit_truncGETower_of_cohomology_vanishing
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    (O : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [EnoughInjectives (SheafOfModules.{u} O)]
    (E : DerivedCategory (SheafOfModules.{u} O))
    (d : ℤ) (hd : 0 ≤ d) (B : Set C)
    (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{u} U,
      𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i))
    (hvan : ∀ (V : C), B V → ∀ (p : ℕ), d < (p : ℤ) → ∀ (q : ℤ), q < 0 →
      IsZero (moduleCohomology O V p
        ((DerivedCategory.homologyFunctor (SheafOfModules.{u} O) q).obj E)))
    (L : DerivedCategory (SheafOfModules.{u} O))
    [HasProduct fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} O) E).obj ⟨n⟩]
    (p : L ⟶ ∏ᶜ fun n : ℕ ↦
      (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} O) E).obj ⟨n⟩)
    (hL : ∃ δ :
      (∏ᶜ fun n : ℕ ↦
        (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} O) E).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧,
      Triangle.mk p (Pi.lift fun n : ℕ ↦
        Pi.π (fun n : ℕ ↦
          (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} O) E).obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦
            (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} O) E).obj ⟨n⟩) (n + 1) ≫
            (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} O) E).map
              (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang
          (DerivedCategory (SheafOfModules.{u} O)))
    (c : E ⟶ L)
    (hc : ∀ n : ℕ, c ≫ p ≫ Pi.π
      (fun n : ℕ ↦
        (DCAG.DerivedLimit.truncGETower (SheafOfModules.{u} O) E).obj ⟨n⟩) n =
      (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) :
    IsIso c := by
  obtain ⟨δ, hL⟩ := hL
  let S := CofinalCoveringSystem.ofSet B hB
  exact isIso_to_isDerivedLimit_truncationGETower O E B hB (fun _ _ m ↦ d + max 0 m)
    (fun V _ ↦ (S V).cov) (fun V _ ↦ (S V).isCover) (fun V _ ↦ (S V).cofinal)
    (fun V _ 𝒰 h𝒰 i p m hm ↦ hvan _ (h𝒰.2 i) p (by lia) _ (by lia)) L c p δ hL hc

end DCAG.Cohomology
