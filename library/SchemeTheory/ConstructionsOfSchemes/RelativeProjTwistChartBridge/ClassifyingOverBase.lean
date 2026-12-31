/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjTwistChartBridge/ClassifyingOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistChartBridge.QuadrupleMorphism

/-!
# The morphism to the relative `Proj` given by a class of quadruples is a morphism over the base

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`. An element of `F(W)` has a morphism
`W ⟶ S` and gives a morphism from `W` to the relative `Proj` of `𝒜`. The second is a morphism over
`S`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism.F.classifyingMorphism_comp_toBase`: this
  statement.

## References

* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
* [Stacks Project, Tag 01O1](https://stacks.math.columbia.edu/tag/01O1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

open DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism

variable {S W : Scheme.{u}} (A : SheafGradedAlgebra.{u} S)

/-- The morphism from `W` to the relative `Proj` given by an element of `F(W)` is a morphism over
`S`. -/
theorem F.classifyingMorphism_comp_toBase (ξ : F (situationAlgebra A) W) :
    F.classifyingMorphism A ξ ≫ (relativeProj A).toBase = ξ.1 := by
  obtain ⟨f, q⟩ := ξ
  induction q using Quot.ind with
  | _ x =>
    obtain ⟨⟨d, hd⟩, P⟩ := x
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = (k : ℤ) := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
    have hk : 0 < k := by exact_mod_cast hd
    change F.classifyingMorphism A (F.mk f hd P) ≫ _ = _
    rw [F.classifyingMorphism,
      ← RelativeProjTwistChartBridge.thetaMorphism_eq_homEquiv_symm hk P]
    exact RelativeProjTwistChartBridge.thetaMorphism_comp_toBase hk P

/-- The morphism from `W` to the relative `Proj` that has an element of `F(W)` as its point is a
morphism over `S`. -/
theorem homEquiv_symm_toLim_comp_toBase (ξ : F (situationAlgebra A) W) :
    (relativeProjRepresentableByFunctor A).homEquiv.symm (F.toLim A ξ) ≫
        (relativeProj A).toBase =
      ξ.1 :=
  F.classifyingMorphism_comp_toBase A ξ

end DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism

end
