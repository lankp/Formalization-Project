/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/CoherentTracePairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImage
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.Duality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessUnconditional
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SingleQuasiCoherent

/-!
# The trace pairing of a coherent module on a proper scheme over a field

Let `X` be a proper scheme over a field `k`, with structure morphism `f : X ⟶ Spec k`, let
`ω_X^• = a(𝒪_{Spec k})` be as in [Stacks, Tag 0FVV] and `t : H⁰(X, ω_X^•) ⟶ k` the trace of
[Stacks, Tag 0FVW]. For a coherent `𝒪_X`-module `ℱ` the pairings
`⟨α, β⟩ = t(α(β))` of `Ext^i_X(ℱ, ω_X^•)` with `H^{-i}(X, ℱ)` are perfect pairings of finite
dimensional `k`-vector spaces ([Stacks, Tag 0FVX]): `ℱ[0]` lies in `D^b_Coh(𝒪_X)`, since coherent
modules form a weak Serre subcategory ([Stacks, Tag 01BY]), so this is the coherent case of
[Stacks, Tag 0FVW]. They are functorial: for `φ : ℱ ⟶ 𝒢`,
`⟨α ∘ φ, β⟩ = ⟨α, φ(β)⟩`, so that the map `Ext^i_X(𝒢, ω_X^•) ⟶ Ext^i_X(ℱ, ω_X^•)` induced by `φ`
is, via the pairings, the `k`-linear dual of `H^{-i}(X, ℱ) ⟶ H^{-i}(X, 𝒢)`; in this form the
statement holds for quasi-coherent `ℱ` and `𝒢`.

## Main results

* `DerivedCategoryB.derivedCategoryBBounded_singleFunctor_obj` — an object of a weak Serre
  subcategory, placed in degree zero, lies in `D^b_B`.

## References

* [Stacks Project, Tag 0FVX](https://stacks.math.columbia.edu/tag/0FVX)
* [Stacks Project, Tag 0FVW](https://stacks.math.columbia.edu/tag/0FVW)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe v w u

namespace DerivedCategoryB

open DerivedCategory WeakSerre

variable {A : Type w} [Category.{v} A] [Abelian A] [HasDerivedCategory A]

/-- **An object of a weak Serre subcategory, placed in degree zero, lies in `D^b_B`.** Its
cohomology is the object itself in degree zero and vanishes elsewhere. -/
theorem derivedCategoryBBounded_singleFunctor_obj (B : ObjectProperty A) (hB : IsWeakSerre B)
    (M : A) (hM : B M) :
    derivedCategoryBBounded B ((singleFunctor A 0).obj M) :=
  have h := derivedCategoryBPlus_singleFunctor_obj B hB M hM
  ⟨⟨h.1, 0, fun n hn ↦ isZero_of_isLE _ 0 n hn⟩, h.2⟩

end DerivedCategoryB
