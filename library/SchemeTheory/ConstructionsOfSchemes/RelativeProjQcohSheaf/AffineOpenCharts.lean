/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineOpenCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartFdRepresentation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RepresentableOfCharts

/-!
# Tag 01NV: `F_d` is representable

Let `S` be a scheme, `𝒜` a quasi-coherent graded `𝒪_S`-algebra (Situation 01NN) and `d ≥ 1`.
[Stacks, Tag 01NV] says that the functor `F_d` of Section 01NS is representable by a scheme over
`S`, and the source proves it in four steps:

1. `F_d` is a sheaf on the big Zariski site;
2. `F_d` has a family of subfunctors which are representable by schemes, the charts;
3. those subfunctors cover `F_d`;
4. a Zariski sheaf covered by representable open subfunctors is representable.

Step (4) is Mathlib's [Stacks, Tag 01JJ]; step (1) is
`...RelativeProjQcohSheaf.Fd.isSheaf_functor`; and
`...RelativeProjQcohSheaf.Fd.exists_representableBy_functor_of_charts'` of
`library/SchemeTheory/ConstructionsOfSchemes/RelativeProjQcohSheaf/RepresentableOfCharts.lean`
reduces the
tag to steps (2) and (3), the charts `c`, `hc`, `hcover`.

This file constructs those charts. They are indexed by the affine opens of `S`: for an affine
open `U` the chart is `...RelativeProjQcohSheaf.Fd.affineOpenChart`, the morphism of presheaves

`Mor(−, U_d(Γ(U, 𝒜))) ⟶ Shrink (F_d(−))`

into the canonical small model, where `U_d(Γ(U, 𝒜))` is the absolute degree-`d` open of
Equation 27.12.0.1 inside `Proj Γ(U, 𝒜)` — the scheme that [Stacks, Tag 01NU] over the affine
base `U` represents `F_d` of `𝒜|_U` by. The conclusion is
`...RelativeProjQcohSheaf.Fd.isRepresentable_functor_of_pos` and its form over the base
`...Fd.exists_representableBy_functor_of_pos`.

## Implementation notes

A chart is the composite of three bijections, each natural in the test scheme:

* `...RelativeProjQcohSheaf.Fd.chartEquiv` of
  `library/SchemeTheory/ConstructionsOfSchemes/RelativeProjQcohSheaf/ChartFdRepresentation.lean`,
  which is
  [Stacks, Tag 01NU] for the restricted algebra `𝒜|_U` on the affine scheme `U`, read at the
  graded ring `Γ(U, 𝒜)` the chart of `U` uses;
* `...RelativeProjQcohSheaf.Fd.restrictPullbackEquiv` of
  `library/SchemeTheory/ConstructionsOfSchemes/RelativeProjQcohSheaf/AlgebraTransport.lean`, which
  compares the
  **restriction** spelling `𝒜|_U` of the algebra with the **inverse image** spelling of
  [Stacks, Tag 01NT];
* `...RelativeProjQcohSheaf.Fd.baseFibreEquiv` of
  `library/SchemeTheory/ConstructionsOfSchemes/RelativeProjQcohSheaf/BaseChangeFunctor.lean`, which
  is
  [Stacks, Tag 01NT]: `F_d` for the inverse image of `𝒜` along `U ⟶ S` is the fibre of `F_d` for
  `𝒜` over the morphisms into `U`.

Their composite `...RelativeProjQcohSheaf.Fd.chartUpEquiv` says that a morphism into the chart of
`U` is the same thing as a class of `F_d(T)` together with a factorization of its structure
morphism through `U`. That is exactly the statement that the chart is the **base change along
the structure morphism `F_d ⟶ h_S` of the open immersion `U ⟶ S`**, which is
`...RelativeProjQcohSheaf.Fd.isPullback_chartNat`, a pullback square of presheaves, and the two
properties the charts must have follow from it formally:

* `hc`, the relative representability of each chart by an open immersion, because
  `CategoryTheory.MorphismProperty.relative` is stable under base change and `U ⟶ S` is an open
  immersion;
* `hcover`, the joint local surjectivity, because the affine opens cover `S`, so a class in
  `F_d(T)` is in the image of the chart of `U` over the open `f⁻¹(U)` of `T`, `f` being its
  structure morphism, and those opens cover `T`.

Both are proved here for an arbitrary presheaf over `h_S` whose base changes to the members of
an open cover of `S` are given by pullback squares
(`...RelativeProjQcohSheaf.isOpenImmersion_presheaf_of_isPullback` and
`...RelativeProjQcohSheaf.isLocallySurjective_desc_of_isPullback`). The argument is the one of
`DCAG.RelativeSpecFunctorOfPoints.isRepresentable_of_representablePullbacks`, which concludes
representability from the same input but does not expose the charts.

## References

* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}}

/-! ### The chart of an affine open of the base -/

section Chart

variable (A : SheafGradedAlgebra S) (U : S.Opens) (hU : IsAffineOpen U) {k : ℕ} (hk : 0 < k)

/-- The morphism from the chart of `U` to `U`. -/
def Fd.chartBaseHom : (AlgebraicGeometry.Proj.degreeOpen (A.grading U) k).toScheme ⟶ U.toScheme :=
  ((Fd.chartEquiv A U hU hk
    (AlgebraicGeometry.Proj.degreeOpen (A.grading U) k).toScheme).symm (𝟙 _)).1

/-- The inverse of `Fd.chartEquiv` turns precomposition into pullback. -/
private theorem Fd.chartEquiv_symm_comp {T T' : Scheme.{u}} (g : T' ⟶ T)
    (φ : T ⟶ (AlgebraicGeometry.Proj.degreeOpen (A.grading U) k).toScheme) :
    (Fd.chartEquiv A U hU hk T').symm (g ≫ φ)
      = Fd.pullback g ((Fd.chartEquiv A U hU hk T).symm φ) := by
  apply (Fd.chartEquiv A U hU hk T').injective
  rw [Equiv.apply_symm_apply, Fd.chartEquiv_pullback, Equiv.apply_symm_apply]

/-- The structure morphism of the class a morphism into the chart of `U` stands for is that
morphism followed by `Fd.chartBaseHom`. This is the naturality of `Fd.chartEquiv` read at the
identity of the chart. -/
theorem Fd.chartEquiv_symm_fst {T : Scheme.{u}}
    (φ : T ⟶ (AlgebraicGeometry.Proj.degreeOpen (A.grading U) k).toScheme) :
    ((Fd.chartEquiv A U hU hk T).symm φ).1 = φ ≫ Fd.chartBaseHom A U hU hk := by
  have key := Fd.chartEquiv_symm_comp A U hU hk φ (𝟙 _)
  rw [Category.comp_id] at key
  rw [key, Fd.pullback_fst]
  rfl

end Chart

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
