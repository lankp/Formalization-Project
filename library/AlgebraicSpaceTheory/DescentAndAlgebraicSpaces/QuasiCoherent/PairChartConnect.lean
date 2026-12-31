/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/PairChartConnect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.Canonical
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSitePresheaf
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The two charts of `X` given by a chart of a fibre product

Let `fᵢ : Yᵢ ⟶ X` be étale morphisms and `Z` an étale chart of `Yᵢ ×_X Yⱼ`. The two projections
give charts of `Yᵢ` and `Yⱼ`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.pairChartConnect`: the morphism between the two
  charts of `X` that these give.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberChartPair_pairChartConnect`: the morphism to
  `Yᵢ ×_X Yⱼ` given by it is the structure morphism of `Z`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- The composition of an endomorphism that is an identity with a morphism `c` is `c`. -/
theorem id_comp_of_eq_id {C₀ : Type*} [Category C₀] {A T : C₀} {m : A ⟶ A} (hm : m = 𝟙 A)
    (c : A ⟶ T) : m ≫ c = c :=
  (congrArg (fun q ↦ q ≫ c) hm).trans (Category.id_comp c)

/-- The structure morphism of a chart pushed forward along an étale morphism is the structure
morphism of the chart followed by that morphism. -/
theorem chartToSpace_smallEtalePostcomp {Z' Y : AlgebraicSpaces B S hS} (g : Z' ⟶ Y)
    (hg : IsEtale B S hS g.hom) (V : SmallEtale B S hS Z'.1) :
    chartToSpace B S hS Y ((smallEtalePostcomp B S hS g hg).obj V) =
      chartToSpace B S hS Z' V ≫ g :=
  ObjectProperty.hom_ext _ rfl

/-- The morphism between the charts of `X` given by the two projections of a chart of `Yᵢ ×_X Yⱼ`.
-/
def pairChartConnect {i j : I} (Z : SmallEtale B S hS (pair B S hS Yi f i j).1) :
    (smallEtalePostcomp B S hS (f j) (hf j)).obj
        ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
          (isEtale_pairSnd B S hS Yi f hf i j)).obj Z) ⟶
      (smallEtalePostcomp B S hS (f i) (hf i)).obj
        ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
          (isEtale_pairFst B S hS Yi f hf i j)).obj Z) :=
  ObjectProperty.homMk (CostructuredArrow.homMk (𝟙 _)
    ((SmallEtale.map_id_comp_eq yoneda _).trans
      ((Category.assoc Z.1.hom _ _).trans
        ((congrArg (fun q ↦ Z.1.hom ≫ q)
            (congrArg (fun m ↦ m.hom) (pair_condition B S hS Yi f i j))).trans
          (Category.assoc Z.1.hom _ _).symm))))

/-- The morphism of schemes of `pairChartConnect` is the identity. -/
theorem pairChartConnect_hom_left {i j : I}
    (Z : SmallEtale B S hS (pair B S hS Yi f i j).1) :
    (pairChartConnect B S hS Yi f hf Z).hom.left = 𝟙 _ :=
  rfl

/-- The morphism of algebraic spaces of `pairChartConnect` is the identity. -/
theorem chartMap_pairChartConnect {i j : I}
    (Z : SmallEtale B S hS (pair B S hS Yi f i j).1) :
    chartMap B S hS X (pairChartConnect B S hS Yi f hf Z) =
      𝟙 (chartSpace B S hS (pair B S hS Yi f i j) Z) :=
  ObjectProperty.hom_ext _
    ((congrArg (fun m ↦ yoneda.map m) (pairChartConnect_hom_left B S hS Yi f hf Z)).trans
      (yoneda.map_id _))

/-- The first projection of the structure morphism of a chart of `Yᵢ ×_X Yⱼ` is the morphism to
`Yᵢ` given by `pairChartConnect`. -/
theorem chartToSpace_comp_pairFst {i j : I} (Z : SmallEtale B S hS (pair B S hS Yi f i j).1) :
    chartToSpace B S hS (pair B S hS Yi f i j) Z ≫ pairFst B S hS Yi f i j =
      memberChartMap B S hS Yi f hf
        ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
          (isEtale_pairFst B S hS Yi f hf i j)).obj Z)
        ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
          (isEtale_pairSnd B S hS Yi f hf i j)).obj Z)
        (pairChartConnect B S hS Yi f hf Z) :=
  (chartToSpace_smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
        (isEtale_pairFst B S hS Yi f hf i j) Z).symm.trans
    (id_comp_of_eq_id (chartMap_pairChartConnect B S hS Yi f hf Z) _).symm

/-- The second projection of the structure morphism of a chart of `Yᵢ ×_X Yⱼ` is the morphism to
`Yⱼ` given by an identity. -/
theorem chartToSpace_comp_pairSnd {i j : I} (Z : SmallEtale B S hS (pair B S hS Yi f i j).1) :
    chartToSpace B S hS (pair B S hS Yi f i j) Z ≫ pairSnd B S hS Yi f i j =
      memberChartMap B S hS Yi f hf
        ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
          (isEtale_pairSnd B S hS Yi f hf i j)).obj Z)
        ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
          (isEtale_pairSnd B S hS Yi f hf i j)).obj Z)
        (𝟙 ((smallEtalePostcomp B S hS (f j) (hf j)).obj
          ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
            (isEtale_pairSnd B S hS Yi f hf i j)).obj Z))) :=
  (chartToSpace_smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
        (isEtale_pairSnd B S hS Yi f hf i j) Z).symm.trans
    (chartToSpace_eq_memberChartMap B S hS Yi f hf
      ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
        (isEtale_pairSnd B S hS Yi f hf i j)).obj Z) _ rfl)

/-- The morphism to `Yᵢ ×_X Yⱼ` given by `pairChartConnect` is the structure morphism of the chart.
-/
theorem memberChartPair_pairChartConnect {i j : I}
    (Z : SmallEtale B S hS (pair B S hS Yi f i j).1) :
    memberChartPair B S hS Yi f hf
        ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
          (isEtale_pairFst B S hS Yi f hf i j)).obj Z)
        ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
          (isEtale_pairSnd B S hS Yi f hf i j)).obj Z)
        (pairChartConnect B S hS Yi f hf Z) =
      chartToSpace B S hS (pair B S hS Yi f i j) Z :=
  (AlgebraicSpaces.isPullback_fiberProduct B S hS (f i) (f j)).hom_ext
    ((memberChartPair_fst B S hS Yi f hf
        ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
          (isEtale_pairFst B S hS Yi f hf i j)).obj Z)
        ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
          (isEtale_pairSnd B S hS Yi f hf i j)).obj Z)
        (pairChartConnect B S hS Yi f hf Z)).trans
      (chartToSpace_comp_pairFst B S hS Yi f hf Z).symm)
    ((memberChartPair_snd B S hS Yi f hf
        ((smallEtalePostcomp B S hS (pairFst B S hS Yi f i j)
          (isEtale_pairFst B S hS Yi f hf i j)).obj Z)
        ((smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
          (isEtale_pairSnd B S hS Yi f hf i j)).obj Z)
        (pairChartConnect B S hS Yi f hf Z)).trans
      (chartToSpace_smallEtalePostcomp B S hS (pairSnd B S hS Yi f i j)
        (isEtale_pairSnd B S hS Yi f hf i j) Z))

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
