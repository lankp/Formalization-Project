/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/DualizingModuleOverFieldNagata.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.Duality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.ProperOverLocalBase
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekChartModels
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NormalizedExistenceNagata
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NormalizedProper
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedSingleSelfField

/-!
# The dualizing module of a scheme of finite type over a field

Let `X` be a scheme of finite type over a field `k` with structure morphism `f : X ⟶ Spec(k)`,
for the upper shriek functors of Nagata compactifications. Following [Stacks, Tag 0AWJ]:

* `ω_X^•` is the dualizing complex normalized relative to `k[0]`
  (`DCAG.Duality.normalizedDualizingComplex` at `k[0]`, which is a dualizing complex on
  `Spec(k)`); it is a dualizing complex, unique up to unique isomorphism;
* `ω_X = H^{-dim(X)}(ω_X^•)` is the dualizing module of `X`
  (`DCAG.Duality.dualizingModuleOfCompactifications` at the Nagata compactifications);
* if `X` is separated over `k`, then `ω_X^• = f^! 𝒪_{Spec(k)}`, with `f^!` the upper shriek functor
  of [Stacks, Tag 0A9Y] at any compactification of `f`;
* if `X` is proper over `k`, this is a special case of [Stacks, Tag 0AWI]: `ω_X^• = a(𝒪_{Spec(k)})`
  for `a` the right adjoint of `Rf_*`, `ω_X` is the relative dualizing module of that example, and
  `ω_X` is a coherent dualizing module.

## Implementation notes

Equidimensionality of `X`, the standing hypothesis of the example, is not needed for any of these
statements, so it is dropped.

## References

* [Stacks Project, Tag 0AWJ](https://stacks.math.columbia.edu/tag/0AWJ)
* [Stacks Project, Tag 0AWI](https://stacks.math.columbia.edu/tag/0AWI)
* [Stacks Project, Tag 0AUE](https://stacks.math.columbia.edu/tag/0AUE)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  [LocallyOfFiniteType p] [QuasiCompact p]

/-- **[Stacks, Tag 0AWJ], the complex `ω_X^•`.** For `X` of finite type over a field `k`, the
dualizing complex `ω_X^•` normalized relative to `k[0]` (`k[0]` being a dualizing complex on
`Spec(k)`) is a dualizing complex, and it is unique up to unique isomorphism: any complex
normalized relative to `k[0]` is isomorphic to it by exactly one isomorphism compatible with
the normalizations. -/
@[stacks 0AWJ "omega_X^bullet, the dualizing complex normalized relative to k[0]"]
theorem isDualizingComplex_normalizedDualizingComplex_of_field :
    haveI := (isFiniteTypeOverNoetherian_of_field p).source_noetherian
    IsDualizingComplex (normalizedDualizingComplex (isFiniteTypeOverNoetherian_of_field p)
        (derivedStructureSheafPlus (Spec (.of k)))
        (isDualizingComplex_derivedStructureSheafPlus_of_field k)).complex.obj.obj ∧
    ∀ 𝒦 : NormalizedOnOpens UpperShriek.nagata (isFiniteTypeOverNoetherian_of_field p)
        (derivedStructureSheafPlus (Spec (.of k))),
      ∃! e : (normalizedDualizingComplex (isFiniteTypeOverNoetherian_of_field p)
          (derivedStructureSheafPlus (Spec (.of k)))
          (isDualizingComplex_derivedStructureSheafPlus_of_field k)).complex ≅ 𝒦.complex,
        ∀ (W : X.Opens) (hW : IsShriekable (W.ι ≫ p)),
          (UpperShriek.nagata.shriek W.ι
              ((isFiniteTypeOverNoetherian_of_field p).isShriekable_ι W)).mapIso e ≪≫
            𝒦.localIso W hW =
          (normalizedDualizingComplex (isFiniteTypeOverNoetherian_of_field p)
            (derivedStructureSheafPlus (Spec (.of k)))
            (isDualizingComplex_derivedStructureSheafPlus_of_field k)).localIso W hW :=
  ⟨NormalizedOnOpens.isDualizingComplex_ofCompactifications nagataCompactification
      (isDualizingComplex_derivedStructureSheafPlus_of_field k) _,
    fun 𝒦 => NormalizedOnOpens.existsUnique_iso_ofCompactifications nagataCompactification
      (isDualizingComplex_derivedStructureSheafPlus_of_field k) _ 𝒦⟩

end DCAG.Duality

end
