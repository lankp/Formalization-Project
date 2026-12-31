/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/QcqsRightAdjoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Exactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsPushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.QuasiCoherentAdjoint
public import Preliminaries.DerivedCategories.BrownRepresentabilityShrinkHoms
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.Descent.QuasiCoherent.Effective

/-!
# The right adjoint of the derived direct image

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes and `Y` quasi-compact. If
`D_QCoh(𝒪_X)` is compactly generated and `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` commutes with direct
sums, then `Rf_*` has a right adjoint, by Brown representability.

## Main definitions

* `DCAG.Duality.DerivedPushforward.qcqsRestrictedDerivedPushforward`: the functor `Rf_*` on
  `D_QCoh`.

## Main results

* `DCAG.Duality.DerivedPushforward.isLeftAdjoint_qcqsRestrictedDerivedPushforward`

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
-/

-- The locally small derived categories of `𝒪_X`-modules.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  CategoryTheory.Pretriangulated Opposite

universe u

namespace DCAG.Duality.DerivedPushforward

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.QuasiCompact f]
  [AlgebraicGeometry.QuasiSeparated f] [CompactSpace Y]

/-- The functor `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` for a quasi-compact and quasi-separated morphism
to a quasi-compact scheme. -/
abbrev qcqsRestrictedDerivedPushforward :
    DCAG.Duality.quasiCoherentDerivedCategory X ⥤ DCAG.Duality.quasiCoherentDerivedCategory Y :=
  DCAG.Duality.quasiCoherentDerivedPushforward f
    (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)

/-- If `D_QCoh(𝒪_X)` is compactly generated, then it has a family `E` of generators such that each
`Hom(E i, -)` commutes with direct sums. -/
private theorem exists_generatorFamily_of_isCompactlyGenerated
    (hX : IsCompactlyGenerated.{u} (DCAG.Duality.quasiCoherentDerivedCategory X)) :
    ∃ (ι : Type u) (E : ι → DCAG.Duality.quasiCoherentDerivedCategory X),
      (∀ (i : ι) (α : Type u),
        PreservesColimitsOfShape (Discrete α) (preadditiveCoyoneda.obj (op (E i)))) ∧
      ∀ K, ((ofObj E).shiftClosure ℤ).rightOrthogonal K → IsZero K := by
  obtain ⟨ι, E, hcompact, hgen⟩ := hX
  let : ∀ i : ι, IsCompactObject.{u} (E i) := hcompact
  exact ⟨ι, E, fun i α ↦ ObjectProperty.preservesColimitsOfShape_discrete_of_isCompactObject (E i)
    α,
    hgen⟩

omit [QuasiCompact f] [QuasiSeparated f] [CompactSpace ↥Y] in
/-- Suppose that `Rf_*` maps `D_QCoh(𝒪_X)` to `D_QCoh(𝒪_Y)` and commutes with direct sums there. If
`D_QCoh(𝒪_X)` is compactly generated, then `Rf_*` has a right adjoint. -/
theorem isLeftAdjoint_quasiCoherentDerivedPushforward_of_isCompactlyGenerated
    (hpush : ∀ (K : DCAG.Duality.quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((DCAG.Duality.derivedPushforward f).obj K.obj)).IsQuasicoherent)
    [∀ α : Type u, PreservesColimitsOfShape (Discrete α)
      (DCAG.Duality.quasiCoherentDerivedPushforward f hpush)]
    (hX : IsCompactlyGenerated.{u} (DCAG.Duality.quasiCoherentDerivedCategory X)) :
    (DCAG.Duality.quasiCoherentDerivedPushforward f hpush).IsLeftAdjoint := by
  obtain ⟨ι, E, h, hgen⟩ := exists_generatorFamily_of_isCompactlyGenerated hX
  have := h
  exact isLeftAdjoint_quasiCoherentDerivedPushforward_of_generatorFamily f hpush E hgen

/-- Let `f` be quasi-compact and quasi-separated and `Y` quasi-compact. If `Rf_*` commutes with
direct sums on `D_QCoh(𝒪_X)` and `D_QCoh(𝒪_X)` is compactly generated, then `Rf_*` has a right
adjoint. -/
theorem isLeftAdjoint_qcqsRestrictedDerivedPushforward
    [∀ α : Type u, PreservesColimitsOfShape (Discrete α) (qcqsRestrictedDerivedPushforward f)]
    (hX : IsCompactlyGenerated.{u} (DCAG.Duality.quasiCoherentDerivedCategory X)) :
    (qcqsRestrictedDerivedPushforward f).IsLeftAdjoint :=
  isLeftAdjoint_quasiCoherentDerivedPushforward_of_isCompactlyGenerated f _ hX

end DCAG.Duality.DerivedPushforward

end
