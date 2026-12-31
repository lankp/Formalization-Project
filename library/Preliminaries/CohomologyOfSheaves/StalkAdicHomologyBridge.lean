/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StalkAdicHomologyBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Mathlib.RingTheory.Finiteness.Quotient
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Mathlib.Tactic
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteFreeTensor
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
public import Preliminaries.MoreOnAlgebra.RightKanExtension
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# The cohomology of a stalk on a scheme

Let `z` be a point of a scheme `W` and `K` an object of `D(𝒪_W)`. The stalk functor at `z` is exact,
so the cohomology of the stalk `K_z` in `D(𝒪_{W,z})` is the stalk of the cohomology sheaf of `K`.
Hence it vanishes in a degree in which that sheaf vanishes. If `𝒪_{W,z}` is Noetherian, `K_z` is
pseudo-coherent when the cohomology sheaves of `K` vanish in large degrees and have finite stalks
at `z`.

## Main results

* `AlgebraicGeometry.isZero_homology_derivedStalk_of_isZero_homology`: the stalk at `z` of a
  vanishing cohomology sheaf vanishes.
* `AlgebraicGeometry.isPseudoCoherent_derivedStalk_of_finite_stalk_homology`: the criterion for
  pseudo-coherence.

## Implementation notes

The derived categories are those of `HasDerivedCategory.standard`, for which
`DCAG.PseudoCoherence.IsPseudoCoherent` is defined.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {W : Scheme.{u}} (z : W)

/-- **The stalk of a vanishing cohomology sheaf vanishes.** If the `i`-th cohomology sheaf of an
object `X` of `D(𝒪_W)` is zero, then the `i`-th homology of its stalk `X_z` over `𝒪_{W,z}` is
zero. -/
theorem isZero_homology_derivedStalk_of_isZero_homology
    (X : DerivedCategory W.Modules) (i : ℤ)
    (hX : IsZero ((DerivedCategory.homologyFunctor W.Modules i).obj X)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (W.presheaf.stalk z)) i).obj
      ((derivedStalkFunctor z).obj X)) :=
  (Functor.map_isZero (DCAG.ModuleSkyscraper.modulesStalkFunctor W z) hX).of_iso
    (((DCAG.ModuleSkyscraper.modulesStalkFunctor W z).mapDerivedCategoryHomologyIso i).app X)

/-- **Pseudo-coherence of a stalk from finiteness of the stalks of the cohomology sheaves.** If
the cohomology sheaves of `K` vanish in all large degrees and each has a finite stalk at `z`
over the Noetherian ring `𝒪_{W,z}`, then `K_z` is a pseudo-coherent object of
`D(𝒪_{W,z})`. -/
theorem isPseudoCoherent_derivedStalk_of_finite_stalk_homology
    [IsNoetherianRing (W.presheaf.stalk z)] (K : DerivedCategory W.Modules)
    (hbdd : ∃ b : ℤ, ∀ i : ℤ, b < i →
      IsZero ((DerivedCategory.homologyFunctor W.Modules i).obj K))
    (hfin : ∀ i : ℤ, Module.Finite (W.presheaf.stalk z)
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor W z).obj
        ((DerivedCategory.homologyFunctor W.Modules i).obj K))) :
    DCAG.PseudoCoherence.IsPseudoCoherent ((derivedStalkFunctor z).obj K) := by
  refine ((DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    ((derivedStalkFunctor z).obj K) 0 (W.presheaf.stalk z)).2.1).mpr ⟨?_, fun i => ?_⟩
  · obtain ⟨b, hb⟩ := hbdd
    exact ⟨b, fun i hi => isZero_homology_derivedStalk_of_isZero_homology z K i (hb i hi)⟩
  · have : Module.Finite (W.presheaf.stalk z)
        ((DerivedCategory.homologyFunctor W.Modules i ⋙
          DCAG.ModuleSkyscraper.modulesStalkFunctor W z).obj K) := hfin i
    exact Module.Finite.equiv
      (((DCAG.ModuleSkyscraper.modulesStalkFunctor W z).mapDerivedCategoryHomologyIso
        i).app K).toLinearEquiv.symm

end AlgebraicGeometry

end
