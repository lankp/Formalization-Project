/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineOpenCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartFdRepresentation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleAmalgamation

/-!
# The morphism from an open of `Proj 𝒜(U)` to `U` given by quadruples

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `U` an affine open of `S` and `d ≥ 1`.
The functor `F_d` for `𝒜|_U` is represented by the open `U_d` of `Proj 𝒜(U)`. The universal element
has a morphism `U_d ⟶ U`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartBaseHom`: this morphism.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartEquiv_symm_fst`: the element given by
  `φ : T ⟶ U_d` is an element over the composite `T ⟶ U_d ⟶ U`.

## References

* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}}

section Chart

variable (A : SheafGradedAlgebra S) (U : S.Opens) (hU : IsAffineOpen U) {k : ℕ} (hk : 0 < k)

/-- The morphism from the open `U_d` of `Proj 𝒜(U)` to `U` of the universal element of `F_d` for
`𝒜|_U`. -/
def Fd.chartBaseHom : (AlgebraicGeometry.Proj.degreeOpen (A.grading U) k).toScheme ⟶ U.toScheme :=
  ((Fd.chartEquiv A U hU hk
    (AlgebraicGeometry.Proj.degreeOpen (A.grading U) k).toScheme).symm (𝟙 _)).1

/-- The element given by a composite `T' ⟶ T ⟶ U_d` is the inverse image of the element given by
`T ⟶ U_d`. -/
private theorem Fd.chartEquiv_symm_comp {T T' : Scheme.{u}} (g : T' ⟶ T)
    (φ : T ⟶ (AlgebraicGeometry.Proj.degreeOpen (A.grading U) k).toScheme) :
    (Fd.chartEquiv A U hU hk T').symm (g ≫ φ)
      = Fd.pullback g ((Fd.chartEquiv A U hU hk T).symm φ) := by
  apply (Fd.chartEquiv A U hU hk T').injective
  rw [Equiv.apply_symm_apply, Fd.chartEquiv_pullback, Equiv.apply_symm_apply]

/-- The morphism to `U` of the element of `F_d(T)` given by `φ : T ⟶ U_d` is the composite of `φ`
with `U_d ⟶ U`. -/
theorem Fd.chartEquiv_symm_fst {T : Scheme.{u}}
    (φ : T ⟶ (AlgebraicGeometry.Proj.degreeOpen (A.grading U) k).toScheme) :
    ((Fd.chartEquiv A U hU hk T).symm φ).1 = φ ≫ Fd.chartBaseHom A U hU hk := by
  have key := Fd.chartEquiv_symm_comp A U hU hk φ (𝟙 _)
  rw [Category.comp_id] at key
  exact (congrArg Sigma.fst key).trans (Fd.pullback_fst _ _)

end Chart

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
