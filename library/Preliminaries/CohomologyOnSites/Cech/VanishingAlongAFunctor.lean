/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Cech/VanishingAlongAFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongAFunctor
public import Preliminaries.CohomologyOnSites.Cech.VanishingOnCofinalCoverings

/-!
# Vanishing of the cohomology of a restriction along a functor of sites

Let `u : C ⥤ D` be a continuous functor of sites and `F` a sheaf of abelian groups on `D`. If the
Čech cohomology of `F` vanishes in positive degrees for the images of a cofinal system of coverings
of `C`, then the cohomology of the restriction of `F` along `u` vanishes in positive degrees.

## Main results

* `DCAG.CechSite.sheafCohomology_isZero_of_cechCohomology_isZero_of_functor_of_enoughInjectives`

## References

* [Stacks Project, Tag 03F9](https://stacks.math.columbia.edu/tag/03F9)
* [Stacks Project, Tag 0D6X](https://stacks.math.columbia.edu/tag/0D6X)
-/

@[expose] public section

universe w v v₂ u u₂ x

namespace DCAG.CechSite

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type u} [Category.{max v w} C]
  {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [HasSheafify J AddCommGrpCat.{max v w}]
  [HasExt.{x} (Sheaf J AddCommGrpCat.{max v w})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{max v w})]
  (u : C ⥤ D) [u.IsContinuous J K]
  (B : Set C)
  (Cov : ∀ U : C, Set { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U })
  (hProducts : ∀ {U : C}
    (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }),
    E ∈ Cov U → ∀ (p : ℕ) (i : Fin (p + 1) → E.1.I₀),
      HasProduct (fun a ↦ Over.mk (E.1.f (i a))))
  (hImageProducts : ∀ {U : C}
    (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }),
    E ∈ Cov U → ∀ (p : ℕ) (i : Fin (p + 1) → (E.1.map u).I₀),
      HasProduct (fun a ↦ Over.mk ((E.1.map u).f (i a))))

/-- Let `u : C ⥤ D` be a continuous functor of sites. Choose coverings of `C` as in
`sheafCohomology_isZero_of_cechCohomology_isZero_of_enoughInjectives` whose fibre products are
preserved by `u`. If the Čech cohomology of a sheaf `F` on `D` for the images of the chosen
coverings vanishes in positive degrees, then so does the cohomology of the restriction of `F` along
`u` over each object of `B`. -/
theorem sheafCohomology_isZero_of_cechCohomology_isZero_of_functor_of_enoughInjectives
    (hCovObjects : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U),
      U ∈ B ∧ (∀ i, E.1.X i ∈ B) ∧
        ∀ (p : ℕ) (i : Fin (p + 1) → E.1.I₀),
          letI : ∀ (q : ℕ) (j : Fin (q + 1) → E.1.I₀),
            HasProduct (fun a ↦ Over.mk (E.1.f (j a))) := hProducts E hE
          (∏ᶜ (fun a ↦ Over.mk (E.1.f (i a)))).left ∈ B)
    (hCovCofinal : ∀ U ∈ B, ∀ R ∈ J U,
      ∃ (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }),
        E ∈ Cov U ∧ E.1.sieve₀ ≤ R)
    (hComparison : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U)
      (p : ℕ) (i : Fin (p + 1) → E.1.I₀),
        letI : ∀ (q : ℕ) (j : Fin (q + 1) → E.1.I₀),
          HasProduct (fun a ↦ Over.mk (E.1.f (j a))) := hProducts E hE
        letI : ∀ (q : ℕ) (j : Fin (q + 1) → (E.1.map u).I₀),
          HasProduct (fun a ↦ Over.mk ((E.1.map u).f (j a))) := hImageProducts E hE
        IsIso (cechProductMapOfFunctor u E.1 p i))
    (F : Sheaf K AddCommGrpCat.{max v w})
    (hCech : ∀ {U : C}
      (E : { E : PreZeroHypercover.{w} U // E.sieve₀ ∈ J U }) (hE : E ∈ Cov U)
      (p : ℕ), 0 < p →
        letI : ∀ (q : ℕ) (j : Fin (q + 1) → (E.1.map u).I₀),
          HasProduct (fun a ↦ Over.mk ((E.1.map u).f (j a))) := hImageProducts E hE
        IsZero (cechCohomology (E.1.map u) F.obj p))
    (U : C) (hU : U ∈ B) (p : ℕ) (hp : 0 < p) :
    IsZero (Sheaf.H' ((u.sheafPushforwardContinuous AddCommGrpCat.{max v w} J K).obj F)
      p U) := by
  refine sheafCohomology_isZero_of_cechCohomology_isZero_of_enoughInjectives J B Cov
    hProducts hCovObjects hCovCofinal
    ((u.sheafPushforwardContinuous AddCommGrpCat.{max v w} J K).obj F) ?_ U hU p hp
  intro V E hE q hq
  let := hProducts E hE
  let := hImageProducts E hE
  exact cechCohomology_isZero_of_isZero_of_functor u E.1 F.obj
    (fun n i ↦ hComparison E hE n i) q (hCech E hE q hq)

end DCAG.CechSite
