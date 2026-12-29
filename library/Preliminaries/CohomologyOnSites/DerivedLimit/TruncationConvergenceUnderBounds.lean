/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/TruncationConvergenceUnderBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationTowerConvergence
import Preliminaries.Tags.StacksAttribute

/-!
# Convergence of the truncation tower

Let `(C, O)` be a ringed site and `E` an object of `D(O)`.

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

/-- If every object has a covering by members of `B`, every covering is refined by a covering
by members of `B`. -/
private theorem exists_covering_in_set_hom {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {B : Set C}
    (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{u} U, 𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i))
    {V : C} {𝒰 : PreZeroHypercover.{u} V} (h𝒰 : 𝒰.sieve₀ ∈ J V) :
    ∃ 𝒱 : PreZeroHypercover.{u} V, (𝒱.sieve₀ ∈ J V ∧ ∀ i, B (𝒱.X i)) ∧ Nonempty (𝒱.Hom 𝒰) := by
  choose F hF using fun i : 𝒰.I₀ => hB (𝒰.X i)
  refine ⟨𝒰.bind F, ⟨?_, ?_⟩, ⟨?_⟩⟩
  · have hbind : Sieve.generate
        (Presieve.bindOfArrows 𝒰.X 𝒰.f (fun i => (F i).presieve₀)) ∈ J V :=
      J.bindOfArrows h𝒰 (fun i => by
        simpa [PreZeroHypercover.presieve₀] using (hF i).1)
    simpa [PreZeroHypercover.bind, PreZeroHypercover.sieve₀,
      Presieve.bindOfArrows_ofArrows] using hbind
  · exact fun ij => (hF ij.1).2 ij.2
  · exact ⟨(fun ij => ij.1), (fun ij => (F ij.1).f ij.2), by intro ij; rfl⟩

end DCAG.Cohomology

end

-- ===== merged from DCAG.Ch21.Sec23.TruncationConvergenceUniformBound =====

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace DCAG.Cohomology

attribute [local instance] HasDerivedCategory.standard

/-- Uniform boundedness of the cohomology of the negative cohomology sheaves on a locally
covering class of objects implies that the canonical map to every derived limit of the lower
truncation tower is an isomorphism.

This is the content of [Stacks, Tag 0D6P], but it is not the registration of that tag: the four
class hypotheses below are not hypotheses of the source, and they are avoidable.  The tag is
carried by
`DCAG.Cohomology.UniformBound.isIso_to_isDerivedLimit_truncGETower_of_vanishing_uniform`,
which discharges all four by taking the module universe large enough to contain the site and the
structure rings.  This single-universe form is kept for the consumers that are already stated at
it. -/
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
  classical
  rcases hL with ⟨δ, hL⟩
  exact isIso_to_isDerivedLimit_truncationGETower
    O E B hB (fun _ _ m => d + max 0 m)
    (fun V _ => {𝒰 | 𝒰.sieve₀ ∈ J V ∧ ∀ i, B (𝒰.X i)})
    (by intro V hV 𝒰 h𝒰; exact h𝒰.1)
    (fun _ _ _ h𝒰 => exists_covering_in_set_hom hB h𝒰)
    (by intro V hV 𝒰 h𝒰 i p m hm; exact hvan _ (h𝒰.2 i) p (by omega) _ (by omega))
    L c p δ hL hc

end DCAG.Cohomology

end
