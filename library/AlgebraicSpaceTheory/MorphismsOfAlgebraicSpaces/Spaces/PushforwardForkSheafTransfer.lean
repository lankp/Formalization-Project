/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardForkSheafTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePresentationForkTransports
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardSectionsEtaleRestriction

/-!
# The sheaf sequence of an étale presentation

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `U` a surjective étale chart of `X` and `R = U
×_X U`. Let `a : U ⟶ Y` and `b : R ⟶ Y` be the composites with `f`. For a sheaf of sets `G` on the
small étale site of `X`, the arrows `f_*G ⟶ a_*(G|_U) ⇉ b_*(G|_R)` given by restriction of sections
form a limiting fork.

## References

* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₂ u₂ v u

/-! ### Limiting forks of sheaves -/

namespace CategoryTheory.Sheaf

/-- A fork of sheaves is a limit if the fork of the underlying presheaves is a limit. -/
noncomputable def isLimitForkOfIsLimitForkHom {C : Type u} [Category.{v} C]
    {J : GrothendieckTopology C} {A : Type u₂} [Category.{v₂} A] {E F H : Sheaf J A}
    {ι : E ⟶ F} {φ ψ : F ⟶ H} (w : ι ≫ φ = ι ≫ ψ)
    (h : IsLimit (Fork.ofι ι.hom
      (show ι.hom ≫ φ.hom = ι.hom ≫ ψ.hom from congrArg (fun k : E ⟶ H ↦ k.hom) w))) :
    IsLimit (Fork.ofι ι w) :=
  isLimitOfReflects (sheafToPresheaf J A) ((isLimitMapConeForkEquiv _ w).symm h)

end CategoryTheory.Sheaf

/-! ### The fork of presheaves -/

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (G : Sheaf (SmallEtale.topology B S hS X.1) (Type u))

/-- The sections of the direct image of `G|_W` over `V` are the sections of `G` over the product of
`W` and `V ×_Y X`. -/
noncomputable def chartDirectImageSectionsIso (W : SmallEtale B S hS X.1) :
    ((smallEtaleDirectImage B S hS (((comparisonFunctor B S hS X).obj W).1.hom ≫ f)).obj
        ((smallEtaleSetRestriction B S hS ((comparisonFunctor B S hS X).obj W).1.hom
          ((comparisonFunctor B S hS X).obj W).2).obj G)).obj ≅
      (chartBaseChangeFunctor B S hS f).op ⋙
        ((prod.functor.obj ((comparisonFunctor B S hS X).obj W)).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj) :=
  directImageEtaleRestrictionSectionsIso B S hS ((comparisonFunctor B S hS X).obj W).1.hom
    ((comparisonFunctor B S hS X).obj W).2 f G

variable {U R : SmallEtale B S hS X.1}

/-- The restriction of the sections of `G` from `V ×_Y X` to its product with the chart `U`. -/
noncomputable abbrev chartForkIota (U : SmallEtale B S hS X.1) :
    ((smallEtaleDirectImage B S hS f).obj G).obj ⟶
      (chartBaseChangeFunctor B S hS f).op ⋙
        ((prod.functor.obj ((comparisonFunctor B S hS X).obj U)).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj) :=
  Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
    (Functor.whiskerRight
      (NatTrans.op ((prodComonad ((comparisonFunctor B S hS X).obj U)).ε))
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj :
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj ⟶
        (prod.functor.obj ((comparisonFunctor B S hS X).obj U)).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj)

/-- The restriction of the sections of `G` from the product of `V ×_Y X` with `U` to that with `R`,
along `t : R ⟶ U`. -/
noncomputable abbrev chartForkParallel (t : R ⟶ U) :
    (chartBaseChangeFunctor B S hS f).op ⋙
        ((prod.functor.obj ((comparisonFunctor B S hS X).obj U)).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj) ⟶
      (chartBaseChangeFunctor B S hS f).op ⋙
        ((prod.functor.obj ((comparisonFunctor B S hS X).obj R)).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj) :=
  Functor.whiskerLeft (chartBaseChangeFunctor B S hS f).op
    (Functor.whiskerRight
      (NatTrans.op (prod.functor.map ((comparisonFunctor B S hS X).map t)))
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj)

/-- The arrow `a_*(G|_U) ⟶ b_*(G|_R)` of a morphism of charts `t : R ⟶ U`, as a morphism of
presheaves. -/
noncomputable def chartDirectImageGeometricParallel (t : R ⟶ U) :
    ((smallEtaleDirectImage B S hS (((comparisonFunctor B S hS X).obj U).1.hom ≫ f)).obj
        ((smallEtaleSetRestriction B S hS ((comparisonFunctor B S hS X).obj U).1.hom
          ((comparisonFunctor B S hS X).obj U).2).obj G)).obj ⟶
      ((smallEtaleDirectImage B S hS (((comparisonFunctor B S hS X).obj R).1.hom ≫ f)).obj
        ((smallEtaleSetRestriction B S hS ((comparisonFunctor B S hS X).obj R).1.hom
          ((comparisonFunctor B S hS X).obj R).2).obj G)).obj :=
  directImageEtaleRestrictionParallel B S hS ((comparisonFunctor B S hS X).obj U).1.hom
    ((comparisonFunctor B S hS X).obj U).2 ((comparisonFunctor B S hS X).obj R).2
    ((comparisonFunctor B S hS X).map t).hom.left
    (Over.w ((comparisonFunctor B S hS X).map t).hom) f G

/-- The arrow `a_*(G|_U) ⟶ b_*(G|_R)` corresponds to the restriction of sections along `t : R ⟶ U`.
-/
theorem chartDirectImageSectionsIso_parallel (t : R ⟶ U) :
    chartDirectImageGeometricParallel B S hS f G t ≫
        (chartDirectImageSectionsIso B S hS f G R).hom =
      (chartDirectImageSectionsIso B S hS f G U).hom ≫ chartForkParallel B S hS f G t :=
  directImageEtaleRestrictionParallel_sectionsIso B S hS
    ((comparisonFunctor B S hS X).obj U).1.hom ((comparisonFunctor B S hS X).obj U).2
    ((comparisonFunctor B S hS X).obj R).2 ((comparisonFunctor B S hS X).map t).hom.left
    (Over.w ((comparisonFunctor B S hS X).map t).hom) f G

/-- The restriction of sections along `t : R ⟶ U` corresponds to the arrow `a_*(G|_U) ⟶ b_*(G|_R)`.
-/
theorem chartDirectImageSectionsIso_inv_parallel (t : R ⟶ U) :
    (chartDirectImageSectionsIso B S hS f G U).inv ≫
        chartDirectImageGeometricParallel B S hS f G t =
      chartForkParallel B S hS f G t ≫ (chartDirectImageSectionsIso B S hS f G R).inv :=
  (Iso.inv_comp_eq _).2
    (((Iso.eq_comp_inv _).2 (chartDirectImageSectionsIso_parallel B S hS f G t)).trans
      (Category.assoc _ _ _).symm)

/-- The arrow `f_*G ⟶ a_*(G|_U)` that restricts sections to the chart `U`, as a morphism of
presheaves. -/
noncomputable def chartDirectImageGeometricUnit (U : SmallEtale B S hS X.1) :
    ((smallEtaleDirectImage B S hS f).obj G).obj ⟶
      ((smallEtaleDirectImage B S hS (((comparisonFunctor B S hS X).obj U).1.hom ≫ f)).obj
        ((smallEtaleSetRestriction B S hS ((comparisonFunctor B S hS X).obj U).1.hom
          ((comparisonFunctor B S hS X).obj U).2).obj G)).obj :=
  chartForkIota B S hS f G U ≫ (chartDirectImageSectionsIso B S hS f G U).inv

/-- The composites of `f_*G ⟶ a_*(G|_U)` with the arrows of two morphisms of charts `R ⇉ U` agree,
as morphisms of presheaves. -/
theorem fork_condition_chartDirectImageGeometric (t s : R ⟶ U) :
    chartDirectImageGeometricUnit B S hS f G U ≫
        chartDirectImageGeometricParallel B S hS f G t =
      chartDirectImageGeometricUnit B S hS f G U ≫
        chartDirectImageGeometricParallel B S hS f G s := by
  have hu : chartDirectImageGeometricUnit B S hS f G U =
      chartForkIota B S hS f G U ≫ (chartDirectImageSectionsIso B S hS f G U).inv := rfl
  rw [hu, Category.assoc, Category.assoc, chartDirectImageSectionsIso_inv_parallel,
    chartDirectImageSectionsIso_inv_parallel, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun m ↦ m ≫ (chartDirectImageSectionsIso B S hS f G R).inv)
    (fork_condition_chartBaseChange B S hS f
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj G).obj t s)

/-- Let `U` be a surjective étale chart of `X` and `R = U ×_X U`. The fork of presheaves `f_*G ⟶
a_*(G|_U) ⇉ b_*(G|_R)` is a limit. -/
noncomputable def isLimitForkChartDirectImageGeometric (hU : IsSurjective B S hS U.1.hom)
    {t s : R ⟶ U}
    (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))) :
    IsLimit (Fork.ofι (chartDirectImageGeometricUnit B S hS f G U)
      (fork_condition_chartDirectImageGeometric B S hS f G t s)) :=
  isLimitForkOfMap (𝟭 _) _ (isLimitForkDirectImage B S hS f G hU hR)
    (chartDirectImageSectionsIso B S hS f G U).symm
    (chartDirectImageSectionsIso B S hS f G R).symm rfl
    (chartDirectImageSectionsIso_inv_parallel B S hS f G t)
    (chartDirectImageSectionsIso_inv_parallel B S hS f G s)
    (fork_condition_chartDirectImageGeometric B S hS f G t s)

/-! ### The fork of sheaves -/

/-- The arrow `f_*G ⟶ a_*(G|_U)` that restricts sections to the chart `U`, as a morphism of sheaves.
-/
noncomputable def sheafChartDirectImageUnit (U : SmallEtale B S hS X.1) :
    (smallEtaleDirectImage B S hS f).obj G ⟶
      (smallEtaleDirectImage B S hS (((comparisonFunctor B S hS X).obj U).1.hom ≫ f)).obj
        ((smallEtaleSetRestriction B S hS ((comparisonFunctor B S hS X).obj U).1.hom
          ((comparisonFunctor B S hS X).obj U).2).obj G) :=
  ObjectProperty.homMk (chartDirectImageGeometricUnit B S hS f G U)

/-- The arrow `a_*(G|_U) ⟶ b_*(G|_R)` of a morphism of charts `t : R ⟶ U`, as a morphism of sheaves.
-/
noncomputable def sheafChartDirectImageParallel (t : R ⟶ U) :
    (smallEtaleDirectImage B S hS (((comparisonFunctor B S hS X).obj U).1.hom ≫ f)).obj
        ((smallEtaleSetRestriction B S hS ((comparisonFunctor B S hS X).obj U).1.hom
          ((comparisonFunctor B S hS X).obj U).2).obj G) ⟶
      (smallEtaleDirectImage B S hS (((comparisonFunctor B S hS X).obj R).1.hom ≫ f)).obj
        ((smallEtaleSetRestriction B S hS ((comparisonFunctor B S hS X).obj R).1.hom
          ((comparisonFunctor B S hS X).obj R).2).obj G) :=
  ObjectProperty.homMk (chartDirectImageGeometricParallel B S hS f G t)

/-- The composites of `f_*G ⟶ a_*(G|_U)` with the arrows of two morphisms of charts `R ⇉ U` agree.
-/
theorem fork_condition_sheafChartDirectImage (t s : R ⟶ U) :
    sheafChartDirectImageUnit B S hS f G U ≫ sheafChartDirectImageParallel B S hS f G t =
      sheafChartDirectImageUnit B S hS f G U ≫ sheafChartDirectImageParallel B S hS f G s :=
  ObjectProperty.hom_ext _ (fork_condition_chartDirectImageGeometric B S hS f G t s)

/-- Let `U` be a surjective étale chart of `X` and `R = U ×_X U`. The fork of sheaves `f_*G ⟶
a_*(G|_U) ⇉ b_*(G|_R)` is a limit. -/
noncomputable def isLimitForkSheafDirectImage (hU : IsSurjective B S hS U.1.hom) {t s : R ⟶ U}
    (hR : IsPullback ((comparisonFunctor B S hS X).map t) ((comparisonFunctor B S hS X).map s)
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))
      ((SpacesEtale.isTerminalFinal B S hS X).from ((comparisonFunctor B S hS X).obj U))) :
    IsLimit (Fork.ofι (sheafChartDirectImageUnit B S hS f G U)
      (fork_condition_sheafChartDirectImage B S hS f G t s)) :=
  Sheaf.isLimitForkOfIsLimitForkHom _
    (isLimitForkChartDirectImageGeometric B S hS f G hU hR)

end AlgebraicGeometry.Space

end
