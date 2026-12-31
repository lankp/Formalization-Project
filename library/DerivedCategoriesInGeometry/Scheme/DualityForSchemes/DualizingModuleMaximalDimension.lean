/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DualizingModuleMaximalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedHomologyRange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.Divisors.CodimensionOneDivisor.Basic

/-!
# The stalks of the cohomology sheaves of a dualizing complex

Let `X` be a locally Noetherian scheme with a dualizing complex `K` and let `δ` be the dimension
function associated to it ([Stacks, Tag 0AWF]). The stalks of the `Hⁱ(K)` are the cohomology modules
of normalized dualizing complexes over the local rings, shifted by `δ`.

## Main results

* `DCAG.Duality.exists_isNormalizedDualizingComplex_stalk_homology`: the stalk at `x` of `H^i(K)` is
  `H^{i + δ(x)}` of a normalized dualizing complex over `𝒪_{X,x}`.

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
  exact ⟨d, IsLocalRing.maximalIdeal_height_eq_ringKrullDim.symm.trans
    (congrArg WithBot.some hd.symm)⟩

/-- The stalks of the cohomology sheaves of a dualizing complex. At a point `x`, the stalk of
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
    fun i ↦ ⟨(((modulesStalkFunctor x).mapDerivedCategoryHomologyIso i).app K).symm ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso
        ((modulesStalkFunctor x).mapDerivedCategory.mapIso hE.some.symm ≪≫
          (modulesStalkFunctor x).mapDerivedCategoryFactors.app E) ≪≫
      (((DerivedCategory.homologyFunctor _ 0).shiftIso (-associatedShiftFunction K x)
        (i + associatedShiftFunction K x) i (by lia)).app _).symm⟩⟩

private theorem not_isZero_iff_nontrivial {A : Type u} [CommRing A] (M : ModuleCat.{u} A) :
    ¬ IsZero M ↔ Nontrivial M := by
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]

/-- The canonical module is a stalk of a cohomology sheaf. If `dim 𝒪_{X,x} = d`, the stalk at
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
  exact fun hz ↦ (not_isZero_iff_nontrivial _).mpr
    (Dualizing.nontrivial_homology_neg_ringKrullDim _ hL d hd) (hz.of_iso φ.symm)

end DCAG.Duality
