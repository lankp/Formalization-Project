/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/DualizingComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingModule

/-!
# Duality for proper schemes over a field

Let `X` be a proper scheme over a field `k`, with structure morphism `f : X ⟶ Spec k`. The
dualizing complex of [Stacks, Tag 0FVV] is `ω_X^• = a(𝒪_{Spec k})`, the value on `𝒪_{Spec k}[0]` of
the right adjoint `a` of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_{Spec k})` ([Stacks, Tag 0A9E]):
`DCAG.Duality.relativeDualizingComplex f _ (derivedStructureSheaf (Spec k))`. Its cohomology
sheaf `ω_X = H^{-dim X}(ω_X^•)` is `DCAG.Duality.relativeDualizingModule`.

## Main results

The numbered parts of [Stacks, Tag 0FVV]:

* `DCAG.Duality.isDualizingComplex_relativeDualizingComplex_of_isProper` — `ω_X^•` is a dualizing
  complex (the existence assertion).
* `DCAG.Duality.relativeDualizingModule_of_isProper` — part (2).
* `DCAG.Duality.topologicalKrullDim_supp_homology_le_of_isProper` — part (3).
* `DCAG.Duality.exists_nontrivial_stalk_homology_iff_depth_le_of_isProper` — part (4).
* Part (5) is `DCAG.Duality.dualityEquiv` and its companions
  (`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/ProperOverField/Duality.lean`).
* `DCAG.Duality.dualizingModuleHomEquivOfIsProper` and its naturality — part (6).

## Implementation notes

The parts are deduced, as in the source, from two facts about `ω_X^•`: it is a dualizing complex,
and its derived stalks at the closed points are normalized dualizing complexes. Both are read off
the affine chart description of `f^!𝒪_{Spec k}` ([Stacks, Tag 0BV2],
`DCAG.Duality.upperShriekStructureSheafCharts`) by the ring-level [Stacks, Tag 0BZL] and
[Stacks, Tag 0E9N]; the dimension function of `ω_X^•` then vanishes at closed points, hence is
`x ↦ dim(closure {x})`, and [Stacks, Tag 0AWN]'s argument gives parts (1)–(3), while
[Stacks, Tag 0AWR] gives part (4). Part (6) is part (5) at `F[0]` together with part (1).

The stalk `H^i(ω_{X,x}^•)` of part (4) is written as the stalk at `x` of the cohomology sheaf
`H^i(ω_X^•)`; the stalk functor is exact, so the two agree. "`H^i ⊕ … ⊕ H^0` is nonzero" is
written as the existence of a nonzero summand.

## References

* [Stacks Project, Tag 0FVV](https://stacks.math.columbia.edu/tag/0FVV)
* [Stacks Project, Tag 0AWN](https://stacks.math.columbia.edu/tag/0AWN)
* [Stacks Project, Tag 0BV2](https://stacks.math.columbia.edu/tag/0BV2)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- A scheme proper over a field is Noetherian. -/
private theorem isNoetherian_of_isProper_over_field (f : X ⟶ Spec (.of k)) [IsProper f] :
    IsNoetherian X :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  {}

/-- **[Stacks, Tag 0FVV], existence.** For `X` proper over a field `k`, the complex
`ω_X^• = a(𝒪_{Spec k})` is a dualizing complex on `X`. -/
@[stacks 0FVV "existence: ω_X^• = a(O_{Spec k}) is a dualizing complex"]
theorem isDualizingComplex_relativeDualizingComplex_of_isProper :
    letI := LocallyOfFiniteType.isLocallyNoetherian f
    IsDualizingComplex (relativeDualizingComplex f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj :=
  have := isNoetherian_of_isProper_over_field f
  ProperOverField.isDualizingComplex_of_charts (ProperOverField.hasCharts f)

/-- **[Stacks, Tag 0FVV], part (2).** `ω_X = H^{-dim X}(ω_X^•)` is a coherent module with property
`(S₂)` whose support is the union of the irreducible components of dimension `dim X`. -/
@[stacks 0FVV "part (2): ω_X is a coherent (S₂)-module supported on the components of dimension \
dim X"]
theorem relativeDualizingModule_of_isProper :
    (relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).IsCoherent ∧
    SheafHasPropertySk X (relativeDualizingModule f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) 2 ∧
    _root_.SheafOfModules.supp (relativeDualizingModule f
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) =
      ⋃₀ {C ∈ irreducibleComponents X | topologicalKrullDim C = topologicalKrullDim X} :=
  have := isNoetherian_of_isProper_over_field f
  (ProperOverField.vanishing_and_support_of_charts (ProperOverField.hasCharts f)).2.2

/-- The cohomology sheaves of `ω_X^•` vanish below degree `-dim X` (part (1)). -/
theorem isZero_homology_of_lt_of_isProper :
    ∀ j < -(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ),
      Limits.IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj
        (relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
          (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))).obj) :=
  have := isNoetherian_of_isProper_over_field f
  ProperOverField.isZero_homology_of_lt_of_charts (ProperOverField.hasCharts f)

/-- **[Stacks, Tag 0FVV], part (6).** For `F` quasi-coherent on `X` there is a `k`-linear
isomorphism `Hom_X(F, ω_X) ≅ Hom_k(H^{dim X}(X, F), k)`, natural in `F`
(`DCAG.Duality.dualizingModuleHomEquivOfIsProper_comp`). -/
@[stacks 0FVV "part (6): Hom(F, ω_X) = Hom_k(H^{dim X}(X, F), k) for F quasi-coherent"]
def dualizingModuleHomEquivOfIsProper (F : X.Modules) [F.IsQuasicoherent] :
    letI := Scheme.linearOver f
    (F ⟶ relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))) ≃ₗ[k]
      (cohomologyOverField k f F (ENat.toNat ((topologicalKrullDim X).getD 0)) →ₗ[k] k) :=
  dualizingModuleHomEquiv f (isZero_homology_of_lt_of_isProper f) F

end DCAG.Duality

end
