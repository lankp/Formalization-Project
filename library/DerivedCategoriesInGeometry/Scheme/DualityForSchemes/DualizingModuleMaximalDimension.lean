/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DualizingModuleMaximalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.CodimensionOneDivisor.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedHomologyRange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.DimensionFunctionIsCatenary
import Preliminaries.Tags.StacksAttribute

/-!
# The degree of a dualizing module is minus the maximal value of the dimension function

Let `X` be a locally Noetherian scheme with a dualizing complex `ω_X^•` and let `n` be the least
cohomological degree in which `ω_X^•` has nonvanishing cohomology, so that the dualizing module
of [Stacks, Section 48.22] is `ω_X = H^n(ω_X^•)`. The source states this twice over: `n` is that
least degree, and "in other words, `-n` is the maximal value of the dimension function associated
to `ω_X^•`", the function `δ` of [Stacks, Tag 0AWF]. This file proves that the two descriptions
agree, in the form `IsGreatest (Set.range δ) (-n)`, with
`δ = DCAG.Duality.associatedShiftFunction`.

## Main results

* `DCAG.Duality.isDualizingModuleOf_iff` — **[Stacks, Tag 0AWH]**, the definition:
  `ω_X = H^n(ω_X^•)` with `n` the least degree in which `ω_X^•` has nonzero cohomology.
* `DCAG.Duality.exists_isNormalizedDualizingComplex_stalk_homology` — the stalk at `x` of
  `H^i(K)` is `H^{i + δ(x)}` of a normalized dualizing complex over `𝒪_{X,x}`.

## The proof

Everything is read off the derived stalks of `K`, which by [Stacks, Tag 0AWF]
(`DCAG.Duality.isUniversallyCatenary_and_isDimensionFunction_associatedShiftFunction`) become
normalized dualizing complexes `L_x` over `𝒪_{X,x}` after the shift by `-δ(x)`, with `δ` a
dimension function. The stalk functor is exact, so the stalk of `H^i(K)` is `H^{i + δ(x)}(L_x)`.
Write `d = dim 𝒪_{X,x}`.

*`δ(x) ≤ -n` at every point.* The canonical module `H^{-d}(L_x)` is nonzero ([Stacks, Tag 0A7V]),
so `H^{-δ(x) - d}(K)` is not the zero sheaf, and `n ≤ -δ(x) - d ≤ -δ(x)`.

*`-n` is attained.* `H^n(K)` is nonzero, so it has a nonzero stalk at some `x`, and the degree
bound of [Stacks, Tag 0A7U] gives `δ(x) + d ≥ -n`. Since `d` is the codimension of
`closure {x}`, there is a chain of irreducible closed subsets of length `d` out of `closure {x}`,
along which the dimension function rises by at least one at each step ([Stacks, Tag 02IA]); at
the generic point `ξ` of its top `δ(ξ) ≥ δ(x) + d ≥ -n`.

## References

* [Stacks Project, Tag 0AWH](https://stacks.math.columbia.edu/tag/0AWH)
* [Stacks Project, Tag 0AWF](https://stacks.math.columbia.edu/tag/0AWF)
* [Stacks Project, Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)
* [Stacks Project, Tag 0A7V](https://stacks.math.columbia.edu/tag/0A7V)
* [Stacks Project, Tag 02IA](https://stacks.math.columbia.edu/tag/02IA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TopologicalSpace.IrreducibleCloseds (closureSingleton coe_closureSingleton)
open DCAG.AlgebraicGeometry.CodimensionOneDivisor
open scoped ZeroObject

attribute [local instance] HasDerivedCategory.standard

universe u w

namespace DCAG.Duality

/-- The local rings of a locally Noetherian scheme have finite Krull dimension: it is a natural
number. -/
theorem exists_natCast_ringKrullDim_stalk {X : Scheme.{u}} [IsLocallyNoetherian X] (x : X) :
    ∃ d : ℕ, ringKrullDim (X.presheaf.stalk x) = (d : WithBot ℕ∞) := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1
    (Ideal.height_ne_top_of_isPrime (I := IsLocalRing.maximalIdeal (X.presheaf.stalk x)))
  refine ⟨d, ?_⟩
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hd]
  rfl

/-- **The stalks of the cohomology sheaves of a dualizing complex.** At a point `x`, the stalk of
`H^i(K)` is `H^{i + δ(x)}` of a normalized dualizing complex over `𝒪_{X,x}`, where
`δ = associatedShiftFunction K` is the function of [Stacks, Tag 0AWF]: the normalized complex is
the shifted derived stalk `ω^•_{X,x}⟦-δ(x)⟧`, and the stalk functor is exact, so it commutes with
cohomology. -/
theorem exists_isNormalizedDualizingComplex_stalk_homology {X : Scheme.{u}}
    [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) (x : X) :
    ∃ L : DerivedCategory (ModuleCat.{u} (X.presheaf.stalk x)),
      Dualizing.IsNormalizedDualizingComplex.{u, u} L ∧ ∀ i : ℤ,
        Nonempty ((modulesStalkFunctor x).obj
          ((DerivedCategory.homologyFunctor X.Modules i).obj K) ≅
          (DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x))
            (i + associatedShiftFunction K x)).obj L) := by
  obtain ⟨-, hnorm, -⟩ :=
    isUniversallyCatenary_and_isDimensionFunction_associatedShiftFunction hK
  let E := DerivedCategory.Q.objPreimage K
  have hE : Nonempty (DerivedCategory.Q.obj E ≅ K) := ⟨DerivedCategory.Q.objObjPreimageIso K⟩
  exact ⟨(derivedStalkOfComplex x E)⟦-associatedShiftFunction K x⟧, (hnorm x E hE _).mpr rfl,
    fun i => ⟨(((modulesStalkFunctor x).mapDerivedCategoryHomologyIso i).app K).symm ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso
        ((modulesStalkFunctor x).mapDerivedCategory.mapIso hE.some.symm ≪≫
          (modulesStalkFunctor x).mapDerivedCategoryFactors.app E) ≪≫
      (((DerivedCategory.homologyFunctor _ 0).shiftIso (-associatedShiftFunction K x)
        (i + associatedShiftFunction K x) i (by omega)).app _).symm⟩⟩

private theorem not_isZero_iff_nontrivial {A : Type u} [CommRing A] (M : ModuleCat.{u} A) :
    ¬ IsZero M ↔ Nontrivial M := by
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]

/-- **The canonical module is a stalk of a cohomology sheaf.** If `dim 𝒪_{X,x} = d`, the stalk at
`x` of `H^{-d - δ(x)}(K)` is the canonical module of `𝒪_{X,x}` ([Stacks, Tag 0A7V]), which is
nonzero. -/
theorem not_isZero_stalk_homology_of_isDualizingComplex {X : Scheme.{u}}
    [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) (x : X) (d : ℕ)
    (hd : ringKrullDim (X.presheaf.stalk x) = (d : WithBot ℕ∞)) :
    ¬ IsZero ((modulesStalkFunctor x).obj ((DerivedCategory.homologyFunctor X.Modules
      (-(d : ℤ) - associatedShiftFunction K x)).obj K)) := by
  obtain ⟨L, hL, hiso⟩ := exists_isNormalizedDualizingComplex_stalk_homology hK x
  obtain ⟨φ⟩ := hiso (-(d : ℤ) - associatedShiftFunction K x)
  rw [sub_add_cancel] at φ
  exact fun hz => (not_isZero_iff_nontrivial _).mpr
    (Dualizing.nontrivial_homology_neg_ringKrullDim _ hL d hd) (hz.of_iso φ.symm)

end DCAG.Duality

end
