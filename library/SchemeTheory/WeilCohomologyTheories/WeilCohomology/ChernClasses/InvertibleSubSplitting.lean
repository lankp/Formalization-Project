/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/WeilCohomology/ChernClasses/InvertibleSubSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.FundamentalGroup.DualSectionsInfinitesimal
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.StalkTensorRing
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualFiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.DualShortExact
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelConstantRank
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.KernelLocallyFree
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank
public import Mathlib.RingTheory.PowerSeries.Inverse
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SplittingPrinciple
public import SchemeTheory.ChowHomologyAndChernClasses.ChernClassArbitraryRank.RankLoci
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.WeilCohomologyTheories.WeilCohomology.ChernClasses.SourceChernSetup
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.SubbundleZeroScheme
public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Splitting an invertible submodule off by passing to the projective bundle of the dual

In the standing situation of Stacks Section 45.12, Tag 0FI5's proof of the Whitney formula in
arbitrary rank begins: *"it suffices to check this after pulling back by the morphism
`𝐏(ℰ^∨) → X`. Thus we may assume we have an invertible submodule `ℒ ⊂ ℰ` such that both `ℰ/ℒ`
and `ℱ/ℒ` are finite locally free."* This file **proves that sentence**.

## Main results

* `DCAG.WeilCohomology.isFiniteLocallyFreeOfRank_X₂_of_shortExact`: the middle term of a short
  exact sequence whose outer terms have constant ranks has constant rank, as soon as it is finite
  locally free.

## The argument

Let `0 ⟶ ℰ ⟶ ℱ ⟶ 𝒢 ⟶ 0` be short exact with `ℰ` of rank `r + 2`, `ℱ` of rank `b` and `𝒢` of
rank `c`.

`𝐏(ℰ^∨)` is the projective bundle of the dual, which exists as an object of `𝒞` by clause (3)(a)
— the field `ChernSetup.bundleDatum` — because `ℰ^∨` is again finite locally free of rank `r + 2`
(`DCAG.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_dualSheaf`). Injectivity of
`p^*` on `A` is **not** assumed: it is `ChernSetup.injective_pull_proj`, a consequence of the
projective bundle formula, which is condition (4).

On `P = 𝐏(ℰ^∨)` the tautological sequence is `0 ⟶ 𝓖 ⟶ p^*(ℰ^∨) ⟶ 𝒪_P(1) ⟶ 0` with `𝓖` of rank
`r + 1`. Dualizing it gives `0 ⟶ 𝒪_P(1)^∨ ⟶ (p^*(ℰ^∨))^∨ ⟶ 𝓖^∨ ⟶ 0`, and
`(p^*(ℰ^∨))^∨ ≅ p^*ℰ`: pullback commutes with the dual of a finite locally free module
(`DCAG.FundamentalGroup.pullbackDualSheafIso`) and a finite locally free module is reflexive
(`DCAG.FundamentalGroup.ExtendedEtale.isReflexive_of_isFiniteLocallyFree'`). So `ℒ := 𝒪_P(1)^∨`
is an invertible submodule of `p^*ℰ` with `ℰ' := 𝓖^∨` as quotient, of rank `r + 1`.

For `ℱ` the same module is used. Dualizing the given sequence on `X` and pulling back along the
flat `p` gives `0 ⟶ p^*(𝒢^∨) ⟶ p^*(ℱ^∨) ⟶ p^*(ℰ^∨) ⟶ 0`, so the composite
`φ : p^*(ℱ^∨) ⟶ p^*(ℰ^∨) ⟶ 𝒪_P(1)` is an epimorphism onto an invertible module, and
`𝒦 := ker φ` is finite locally free
(`DCAG.ProjectiveBundleSplitting.isFiniteLocallyFree_kernel_of_epi_isInvertible`). Dualizing
`0 ⟶ 𝒦 ⟶ p^*(ℱ^∨) ⟶ 𝒪_P(1) ⟶ 0` exhibits the *same* `ℒ` inside `p^*ℱ` with quotient
`ℱ' := 𝒦^∨`; so `ℱ/ℒ` is obtained as the dual of a **kernel** and never as a cokernel, which is
what makes its local freeness available.

Finally `𝒦` is the kernel of a composite, so `CategoryTheory.shortExact_kernelComp` gives
`0 ⟶ p^*(𝒢^∨) ⟶ 𝒦 ⟶ 𝓖 ⟶ 0`; dualizing that is `0 ⟶ ℰ' ⟶ ℱ' ⟶ p^*𝒢 ⟶ 0`, the third sequence.

## Why the ranks are constant

The source states this step for modules of constant rank, and so does this file. The field of
`ChernSituation` that it replaces asked only that `ℱ` and `𝒢` be finite locally free while still
demanding a *constant* rank of `ℱ/ℒ`, and that is not satisfiable: over an `X` with two open and
closed pieces on which `ℱ` has ranks `5` and `17` the quotient has ranks `4` and `16`, and one
cannot escape by choosing `p` to meet one piece only, because condition (2) makes
`A(X) = A(U) × A(V)` and so destroys injectivity of `p^*`. A field that cannot be inhabited makes
every theorem over it vacuous, which is worse than an unproved hypothesis because no check of the
axioms used detects it. The sole consumer,
`DCAG.WeilCohomology.ChernSituation.chernSeries_mul_of_shortExact`, has all three ranks
constant in hand, so nothing downstream is lost.

## References

* [Stacks Project, Tag 0FI5](https://stacks.math.columbia.edu/tag/0FI5)
* [Stacks Project, Tag 0FI4](https://stacks.math.columbia.edu/tag/0FI4)
* [Stacks Project, Tag 0FV8](https://stacks.math.columbia.edu/tag/0FV8)
* [Stacks Project, Tag 02N4](https://stacks.math.columbia.edu/tag/02N4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u v v₁ w

namespace DCAG.WeilCohomology

/-! ### The constant rank of the middle term of a short exact sequence -/

/-- **The middle term of a short exact sequence whose outer terms have constant ranks has
constant rank**, as soon as it is finite locally free.

A finite locally free module has some constant rank near every point; restricting the sequence to
such an open is a flat pullback and so keeps it short exact, and rank additivity at the point the
open was chosen around pins that rank to `r₁ + r₃`. The conclusion then glues over the cover, so
no point of the scheme is assumed. -/
@[sga "6 I 6.0" "(ii), special case"]
theorem isFiniteLocallyFreeOfRank_X₂_of_shortExact {P : Scheme.{u}} (Z : ShortComplex P.Modules)
    (hZ : Z.ShortExact) (r₁ r₃ : ℕ)
    (h1 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} Z.X₁ r₁)
    (h3 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} Z.X₃ r₃)
    (h2 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} Z.X₂) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} Z.X₂ (r₁ + r₃) := by
  have := h1
  have := h3
  choose U hxU m hm using fun x : P =>
    DCAG.ProjectiveBundleSplitting.exists_isFiniteLocallyFreeOfRank_restrict Z.X₂ h2 x
  refine (Scheme.Modules.isFiniteLocallyFreeOfRank_iff Z.X₂ (r₁ + r₃)).mp ?_
  refine Scheme.Modules.isFiniteLocallyFreeOfRank_of_iSup_eq_top U ?_ fun x => ?_
  · exact eq_top_iff.mpr fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hxU y⟩
  · have hmx : m x = r₁ + r₃ := by
      have hZU : (Z.map (Scheme.Modules.pullback (U x).ι)).ShortExact :=
        shortExact_map_pullback (U x).ι Z hZ
      have i1 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
          (Z.map (Scheme.Modules.pullback (U x).ι)).X₁ r₁ :=
        AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback (U x).ι Z.X₁ r₁
      have i3 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
          (Z.map (Scheme.Modules.pullback (U x).ι)).X₃ r₃ :=
        AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback (U x).ι Z.X₃ r₃
      have i2 : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
          (Z.map (Scheme.Modules.pullback (U x).ι)).X₂ (m x) :=
        AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u, u, u}
          ((Scheme.Modules.restrictFunctorIsoPullback (U x).ι).app Z.X₂) (hm x)
      exact AlgebraicGeometry.SheafOfModules.rank_add_of_shortExact
        (Z.map (Scheme.Modules.pullback (U x).ι)) hZU r₁ (m x) r₃ ⟨x, hxU x⟩
    exact (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mpr (hmx ▸ hm x)

end DCAG.WeilCohomology

end
