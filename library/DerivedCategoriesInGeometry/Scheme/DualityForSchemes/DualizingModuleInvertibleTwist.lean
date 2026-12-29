/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DualizingModuleInvertibleTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AlgebraicGeometry.Duality.DualizingComplexUniqueness
public import Preliminaries.CohomologyOfSheaves.InvertibleDerivedConnected
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatHomologyComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
import Preliminaries.Tags.StacksAttribute

/-!
# The dualizing complex is not unique, and the dualizing module is unique up to a twist

The second warning of [Stacks, Section 48.22] (the section tag [Stacks, Tag 0AWH]) is that "the
dualizing complex isn't unique; the dualizing module is only unique up to tensoring by an
invertible module". This file proves both halves for `DCAG.Duality.IsDualizingModuleOf`.

* *Non-uniqueness of the complex.* A shift `K⟦k⟧` of a dualizing complex is a dualizing complex,
  not isomorphic to `K` when `k ≠ 0`, and its dualizing module is the dualizing module of `K`,
  realized in degree `n - k`: `DCAG.Duality.IsDualizingModuleOf.shift`.
* *Uniqueness of the module up to a twist.* On a connected locally Noetherian scheme, any two
  dualizing modules `ω` (of `K`) and `ω'` (of `K'`) satisfy `ω' ≅ ω ⊗_{𝒪_X} ℒ` for an invertible
  `𝒪_X`-module `ℒ`: `DCAG.Duality.IsDualizingModuleOf.exists_isInvertibleModule_iso_sheafTensor`.
  Given the complex, the module is determined outright:
  `DCAG.Duality.IsDualizingModuleOf.unique`.

## The proof

By [Stacks, Tag 0ATP] (`DCAG.Duality.exists_isInvertible_tensor_iso_of_isDualizingComplex`)
`K' ≅ K ⊗^𝐋 L` for an invertible object `L` of `D(𝒪_X)`. The stalks of `𝒪_X` are local rings, so
by [Stacks, Tag 0FPG] and connectedness `L ≅ ℒ[-m]` for one integer `m` and one invertible module
`ℒ` (`DCAG.Cohomology.InvertibleDerived.exists_isInvertibleModule_iso_singleFunctor`). The
shift passes out of the derived tensor product, and `ℒ[0]` is K-flat, so
`H^j(K') ≅ H^{j-m}(K) ⊗ ℒ` (`DCAG.Duality.homologyTensorSingleIso`). Tensoring by `ℒ` is an
equivalence, so it reflects the zero object; the least nonvanishing degrees therefore satisfy
`n' = n + m`, and in that degree the comparison is `ω' ≅ ω ⊗ ℒ`.

## Why `X` is connected

The source states the warning for a Noetherian scheme, and as a statement about two arbitrary
dualizing modules it needs `X` connected. On `X = Spec k ⊔ Spec k`, with `K = 𝒪_X` and `K'` equal
to `𝒪_X` on the first point and to `𝒪_X[1]` on the second, both are dualizing complexes; the least
nonvanishing degree of `K` is `0` with `ω = 𝒪_X`, and that of `K'` is `-1` with `ω'` the structure
sheaf of the second point alone, which is not `ω ⊗ ℒ = ℒ` for any invertible `ℒ`, since `ℒ` has
full support. The source's own Tag 0AWK, on the coherence and support of `ω_X`, also takes `X`
connected.

## Models of the derived category

`DCAG.Duality.IsDualizingModuleOf` takes `D(𝒪_X)` as an instance argument, while [Stacks, Tag
0ATP] is stated at `HasDerivedCategory.standard`. The two are compared through a representative
complex: `DCAG.Duality.isDualizingComplex_Q_of_isDualizingComplex_Q` shows that being a
dualizing complex does not depend on the model, and the cohomology sheaves of the same complex are
the same in both, so the main statement holds at every model.

## References

* [Stacks Project, Tag 0AWH](https://stacks.math.columbia.edu/tag/0AWH)
* [Stacks Project, Tag 0ATP](https://stacks.math.columbia.edu/tag/0ATP)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u w w'

namespace DCAG.Duality

section Model

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- The image of `Q E` under restriction to an open `U`, in any model of the derived category,
is the image of the restricted complex. -/
private def restrictMapDerivedCategoryQIso.{v} (h : HasDerivedCategory.{v} X.Modules)
    (U : X.Opens) [HasDerivedCategory U.toScheme.Modules] (E : CochainComplex X.Modules ℤ) :
    (@Functor.mapDerivedCategory _ _ _ h _ _ _ _ (Scheme.Modules.restrictFunctor U.ι)
        _ _ _).obj ((@DerivedCategory.Q _ _ _ h).obj E) ≅
      DerivedCategory.Q.obj (((Scheme.Modules.restrictFunctor U.ι).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E) :=
  let := h
  (Functor.mapDerivedCategoryFactors (Scheme.Modules.restrictFunctor U.ι)).app E

/-- **Being a dualizing complex does not depend on the model of `D(𝒪_X)`.** If a complex `E`
of `𝒪_X`-modules is a dualizing complex in one model of the derived category, it is one in any
other: the restriction to an affine open of its image is, in both models, the image of the
restricted complex. -/
theorem isDualizingComplex_Q_of_isDualizingComplex_Q (h₁ : HasDerivedCategory.{w} X.Modules)
    (h₂ : HasDerivedCategory.{w'} X.Modules) (E : CochainComplex X.Modules ℤ)
    (hE : @IsDualizingComplex X _ h₁ ((@DerivedCategory.Q _ _ _ h₁).obj E)) :
    @IsDualizingComplex X _ h₂ ((@DerivedCategory.Q _ _ _ h₂).obj E) := by
  intro U hU
  obtain ⟨ω, hω, ⟨e⟩⟩ := hE U hU
  let := HasDerivedCategory.standard U.toScheme.Modules
  refine ⟨ω, hω, ⟨?_ ≪≫ e⟩⟩
  exact restrictMapDerivedCategoryQIso h₂ U E ≪≫ (restrictMapDerivedCategoryQIso h₁ U E).symm

end Model

section Uniqueness

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- A shift of a dualizing complex on a locally Noetherian scheme is a dualizing complex, for any
model of the derived category. `DCAG.Duality.isDualizingComplex_shift` is the same statement at
`HasDerivedCategory.standard`. -/
theorem IsDualizingComplex.shift [HasDerivedCategory.{w} X.Modules]
    {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K) (k : ℤ) :
    IsDualizingComplex (K⟦k⟧) := by
  intro U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω, ⟨e⟩⟩ := hK U hU
  exact ⟨ω⟦k⟧, Dualizing.isDualizingComplex_shift ω hω k,
    ⟨((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.commShiftIso k).app K ≪≫
      (shiftFunctor _ k).mapIso e ≪≫
      (((tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom)
        |>.mapDerivedCategory.commShiftIso k).app ω).symm⟩⟩

end Uniqueness

end DCAG.Duality

end
