/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/ProperDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.MoreOnMorphisms.Perfect.Morphism
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.TorDimensionOpenBase
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherence of the derived direct image of a perfect complex

Let `f : X ⟶ S` be a perfect proper morphism to a Noetherian scheme and `E` a perfect object of
`D(𝒪_X)`.  Then `Rf_*E` is pseudo-coherent.  See also [Stacks, Tag 0B6G].

## Main results

The names are in the namespace `DCAG.AlgebraicGeometry.PerfectProperDirectImage`.

* `isCoherent_homology_and_bounds_of_isPerfect`: `E` is bounded with coherent cohomology.
* `isPseudoCoherent_derivedPushforward_of_isPerfect`: `Rf_*E` is pseudo-coherent.

## References

* [Stacks Project, Tag 0B6G](https://stacks.math.columbia.edu/tag/0B6G)
* [Stacks Project, Tag 0FXU](https://stacks.math.columbia.edu/tag/0FXU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ProperSupportCoherent

universe u

namespace DCAG.AlgebraicGeometry.PerfectProperDirectImage

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Let `f : X ⟶ S` be quasi-compact and locally of finite type with `S` Noetherian.  A perfect
object of `D(𝒪_X)` is bounded with coherent cohomology.  See also [Stacks, Tag 0FXU] and
[SGA 6, 0, 3.1]. -/
theorem isCoherent_homology_and_bounds_of_isPerfect [IsNoetherian S] [LocallyOfFiniteType f]
    [QuasiCompact f] (E : DerivedCategory X.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E) :
    (∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent) ∧
      ∃ a b : ℤ, E.IsGE a ∧ E.IsLE b := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  obtain ⟨⟨⟨a, hlo⟩, ⟨b, hhi⟩⟩, hcoh⟩ :=
    DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect X E hE
  exact ⟨hcoh, a, b, (DerivedCategory.isGE_iff E a).2 hlo, (DerivedCategory.isLE_iff E b).2 hhi⟩

/-- **`Rf_*E` is pseudo-coherent** for a perfect proper morphism `f : X ⟶ S` to a Noetherian
scheme and a perfect object `E` of `D(𝒪_X)`.  See also [Stacks, Tag 0B6G], [SGA 6, 0, 3.1] and
[SGA 6, XIV, 2.2]. -/
theorem isPseudoCoherent_derivedPushforward_of_isPerfect [IsNoetherian S]
    [AlgebraicGeometry.Perfect f] [IsProper f] (E : DerivedCategory X.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E) :
    AlgebraicGeometry.RingedSpace.IsPseudoCoherent (X := S.toRingedSpace)
      ((derivedPushforwardModules f).obj E) := by
  obtain ⟨hcoh, a, b, hGE, hLE⟩ := isCoherent_homology_and_bounds_of_isPerfect f E hE
  have hproper : ∀ T : Closeds X, IsProperOver f T := fun T ↦ by
    change IsProper ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ f)
    infer_instance
  exact isPseudoCoherent_derivedPushforward_of_isProperOver_supp f E hcoh
    (fun _ ↦ hproper _) a b hGE hLE

end DCAG.AlgebraicGeometry.PerfectProperDirectImage

end
