/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/CoherentCohomologyEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentCohomologyVanishing
public import Preliminaries.CohomologyOnSites.Localization.RestrictionKInjectiveEssentiallySmall
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CoherentModules
public import Preliminaries.CohomologyOnSites.PseudoCoherent.CohomologyBoundedAbove

/-!
# Pseudo-coherence on a Noetherian algebraic space is coherent cohomology

Let `S` be a scheme, let `F` be a Noetherian algebraic space over `S` and let `E` be an object
of `D_QCoh(𝒪_F)`. Stacks 08IK asserts, for every `m ∈ ℤ`, the equivalence of

1. `Hⁱ(E)` is coherent for `i ≥ m` and zero for `i ≫ 0`, and
2. `E` is `m`-pseudo-coherent,

and deduces that `E` is pseudo-coherent if and only if it is an object of `D⁻_Coh(𝒪_F)`.

## Main results

* `AlgebraicGeometry.Space.isPseudoCoherentFrom_of_isCoherentOnSite_homology_of_isBoundedAbove`:
over a locally Noetherian algebraic space, an object of `D(𝒪_F)` which is bounded above and has
coherent `Hⁱ` for `i ≥ m` is `m`-pseudo-coherent, which is (1) ⇒ (2).
* `AlgebraicGeometry.Space.isPseudoCoherent_iff_of_isNoetherian`: the final statement, that such an
  object is pseudo-coherent exactly when it lies in `D⁻_Coh(𝒪_F)`.

## References

* [Stacks Project, Tag 08IK](https://stacks.math.columbia.edu/tag/08IK)
* [Stacks Project, Tag 08E8](https://stacks.math.columbia.edu/tag/08E8)
* [Stacks Project, Tag 064T](https://stacks.math.columbia.edu/tag/064T)
* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
* [Stacks Project, Tag 071X](https://stacks.math.columbia.edu/tag/071X)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
* [Stacks Project, Tag 08FU](https://stacks.math.columbia.edu/tag/08FU)
* [Stacks Project, Tag 08FV](https://stacks.math.columbia.edu/tag/08FV)
* [Stacks Project, Tag 09V8](https://stacks.math.columbia.edu/tag/09V8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- **The implication (1) ⇒ (2) of Stacks 08IK.** Let `F` be a locally Noetherian algebraic space
over `S` and let `E` be an object of `D(𝒪_F)` whose cohomology vanishes in all sufficiently large
degrees and is coherent in every degree `i ≥ m`. Then `E` is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_of_isCoherentOnSite_homology_of_isBoundedAbove
    (hN : HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (E : DerivedCategory (Modules.{u, u} B S hS F hF)) (m : ℤ)
    (hcoh : ∀ i : ℤ, m ≤ i → SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).obj E))
    (hb : DerivedCategoryB.IsBoundedAbove E) :
    (smallEtaleRingedSite B S hS F hF).IsPseudoCoherentFrom E m := by
  have := Fact.mk hN
  obtain ⟨b, hb⟩ := hb
  exact RingedSite.isPseudoCoherentFrom_of_homology_of_boundedAbove _ E m b hb
    fun i hi ↦
      RingedSite.isPseudoCoherentFrom_singleFunctor_zero_of_isCoherentOnSite.{u + 1, u, u} _
        (isCoherent_structureSheaf B S hS F hF).toIsCoherentOnSite _ (hcoh i hi) (m - i)

/-- **Stacks 08IK, the final statement.** Let `S` be a scheme, let `F` be a Noetherian algebraic
space over `S` and let `E` be an object of `D_QCoh(𝒪_F)`. Then `E` is pseudo-coherent if and only if
it is an object of `D⁻_Coh(𝒪_F)`: its cohomology vanishes in all sufficiently large degrees and is
coherent in every degree. -/
theorem isPseudoCoherent_iff_of_isNoetherian (hFN : IsNoetherian B S hS F)
    (E : DerivedCategory (Modules.{u, u} B S hS F hF))
    (_hE : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))) E) :
    (smallEtaleRingedSite B S hS F hF).IsPseudoCoherent E ↔
      (DerivedCategoryB.IsBoundedAbove E ∧
        ∀ i : ℤ, SheafOfModules.IsCoherentOnSite
          ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).obj E)) := by
  refine ⟨isCoherentOnSite_homology_and_isBoundedAbove_of_isPseudoCoherent_of_isNoetherian
    B S hS F hF hFN E, fun ⟨hb, hcoh⟩ ↦ ?_⟩
  have h : ∀ m : ℤ, (smallEtaleRingedSite B S hS F hF).IsPseudoCoherentFrom E m := fun m ↦
    isPseudoCoherentFrom_of_isCoherentOnSite_homology_of_isBoundedAbove B S hS F hF hFN.2.2 E m
      (fun i _ ↦ hcoh i) hb
  obtain ⟨P, _, ⟨e⟩⟩ := h 0
  exact ⟨P, fun n ↦ RingedSite.isPseudoCoherentComplexFrom_of_iso _ E n (h n) P e, ⟨e⟩⟩

end AlgebraicGeometry.Space

end
