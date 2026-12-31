/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/CoherentCohomologyVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsPseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentCohomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleSliceConservativity
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.ZeroLocality
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherent objects on a Noetherian algebraic space

Let `S` be a scheme, `F` a Noetherian algebraic space over `S` and `E` an object of `D_QCoh(𝒪_F)`.
If `E` is `m`-pseudo-coherent, then `Hⁱ(E)` is coherent for `i ≥ m` and zero for `i ≫ 0`, which is
(2) ⇒ (1) of Stacks 08IK.  A pseudo-coherent object of `D(𝒪_F)` lies in `D⁻_Coh(𝒪_F)`.

## Main results

* `Space.isCoherentOnSite_homology_and_isBoundedAbove_of_isPseudoCoherentFrom_of_isNoetherian`:
  over a Noetherian algebraic space, an `m`-pseudo-coherent object `E` of `D_QCoh(𝒪_F)` has
  `Hⁱ(E)` coherent for `i ≥ m` and `Hⁱ(E) = 0` for `i ≫ 0`.
* `Space.isCoherentOnSite_homology_and_isBoundedAbove_of_isPseudoCoherent_of_isNoetherian`:
  a pseudo-coherent object of `D(𝒪_F)` over a Noetherian algebraic space lies in `D⁻_Coh(𝒪_F)`.

## References

* [Stacks Project, Tag 08IK](https://stacks.math.columbia.edu/tag/08IK)
* [Stacks Project, Tag 08JL](https://stacks.math.columbia.edu/tag/08JL)
* [Stacks Project, Tag 03EA](https://stacks.math.columbia.edu/tag/03EA)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

attribute [local instance high] modules_over_abelian

/-- Let `S` be a scheme, let `F` be a Noetherian algebraic space over `S` and let `E` be an
object of `D_QCoh(𝒪_F)`.  If `E` is `m`-pseudo-coherent then `Hⁱ(E)` is coherent for every
`i ≥ m` and `Hⁱ(E)` vanishes for `i ≫ 0`. -/
@[stacks 08IK "(2) gives (1)"]
theorem isCoherentOnSite_homology_and_isBoundedAbove_of_isPseudoCoherentFrom_of_isNoetherian
    (hFN : IsNoetherian B S hS F)
    (E : DerivedCategory (Modules.{u, u} B S hS F hF)) (m : ℤ)
    (hE : (smallEtaleRingedSite B S hS F hF).IsPseudoCoherentFrom E m)
    (hqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, u} B S hS F hF) i).obj E).IsQuasicoherentOnSite) :
    (∀ i : ℤ, m ≤ i → SheafOfModules.IsCoherentOnSite
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).obj E)) ∧
      DerivedCategoryB.IsBoundedAbove E :=
  ⟨fun i hi ↦
      isCoherentOnSite_homology_of_isPseudoCoherentFrom B S hS F hF hFN.2.2 E m i hE hi (hqc i),
    exists_isZero_homology_of_isPseudoCoherentFrom B S hS ⟨F, hF⟩ hFN.1 E m hE⟩

/-- Let `S` be a scheme, let `F` be a Noetherian algebraic space over `S` and let `E` be a
pseudo-coherent object of `D(𝒪_F)`.  Then `E` is an object of `D⁻_Coh(𝒪_F)`: its cohomology
vanishes in all sufficiently large degrees and is coherent in every degree. -/
@[stacks 08IK "pseudo-coherent gives D⁻_Coh"]
theorem isCoherentOnSite_homology_and_isBoundedAbove_of_isPseudoCoherent_of_isNoetherian
    (hFN : IsNoetherian B S hS F)
    (E : DerivedCategory (Modules.{u, u} B S hS F hF))
    (hE : (smallEtaleRingedSite B S hS F hF).IsPseudoCoherent E) :
    DerivedCategoryB.IsBoundedAbove E ∧
      ∀ i : ℤ, SheafOfModules.IsCoherentOnSite
        ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) i).obj E) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hE
  refine ⟨exists_isZero_homology_of_isPseudoCoherentFrom B S hS ⟨F, hF⟩ hFN.1 E 0
      ⟨K, hK 0, ⟨e⟩⟩, fun i ↦ ?_⟩
  exact (isCoherentOnSite_homology_and_isBoundedAbove_of_isPseudoCoherentFrom_of_isNoetherian
    B S hS F hF hFN E i ⟨K, hK i, ⟨e⟩⟩
    (derivedCategoryB_of_isPseudoCoherent B S hS F hF E ⟨K, hK, ⟨e⟩⟩)).1 i le_rfl

end AlgebraicGeometry.Space

end
