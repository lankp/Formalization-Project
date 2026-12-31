/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberChartTestSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.DescentData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage

/-!
# The morphism to a fibre product given by a morphism of charts

Let `fᵢ : Yᵢ ⟶ X` be étale morphisms of algebraic spaces, `V` an étale chart of `Yᵢ`, `V'` one of
`Yⱼ`, and `k` a morphism from `V'` to `V` as charts of `X`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberChartMap`: the morphism `V' ⟶ Yᵢ`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberChartPair`: the morphism `V' ⟶ Yᵢ ×_X Yⱼ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- The morphism from the chart space of the source chart of a morphism of the site of the charts
of the members to the target member: the morphism of chart spaces that the morphism of charts of
`X` represents, followed by the structure morphism of the target chart. -/
def memberChartMap {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    chartSpace B S hS (Yi j) V' ⟶ Yi i :=
  chartMap B S hS X k ≫ chartToSpace B S hS (Yi i) V

/-- The morphism to `Yᵢ` given by a morphism of charts is étale. -/
theorem isEtale_memberChartMap {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    IsEtale B S hS (memberChartMap B S hS Yi f hf V V' k).hom :=
  isEtale_comp B S hS (isEtale_chartMap B S hS X k) (isEtale_chartToSpace B S hS (Yi i) V)

/-- The two morphisms from the algebraic space of `V'` have equal composites to `X`. -/
theorem memberChartMap_comp {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    memberChartMap B S hS Yi f hf V V' k ≫ f i =
      chartToSpace B S hS (Yi j) V' ≫ f j :=
  chartMap_comp_chartToSpace B S hS X k

/-- The morphism from the chart space of the source chart of a morphism of the site of the charts
of the members to the pairwise fibre product `Y i ×_X Y j`, whose two projections are the morphism
to the target member and the structure morphism of the source chart. -/
def memberChartPair {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    chartSpace B S hS (Yi j) V' ⟶ pair B S hS Yi f i j :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS (f i) (f j)).lift
    (memberChartMap B S hS Yi f hf V V' k) (chartToSpace B S hS (Yi j) V')
    (memberChartMap_comp B S hS Yi f hf V V' k)

/-- The first projection of the morphism to the pairwise fibre product is the morphism to the
target member. -/
theorem memberChartPair_fst {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    memberChartPair B S hS Yi f hf V V' k ≫ pairFst B S hS Yi f i j =
      memberChartMap B S hS Yi f hf V V' k :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS (f i) (f j)).lift_fst _ _ _

/-- The second projection of the morphism to the pairwise fibre product is the structure morphism
of the source chart. -/
theorem memberChartPair_snd {i j : I} (V : SmallEtale B S hS (Yi i).1)
    (V' : SmallEtale B S hS (Yi j).1)
    (k : (smallEtalePostcomp B S hS (f j) (hf j)).obj V' ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj V) :
    memberChartPair B S hS Yi f hf V V' k ≫ pairSnd B S hS Yi f i j =
      chartToSpace B S hS (Yi j) V' :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS (f i) (f j)).lift_snd _ _ _

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
