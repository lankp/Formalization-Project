/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricEvaluationRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricEvaluation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange

/-!
# Evaluation at a geometric point and representable morphisms

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces and `x̄` a geometric point of `X`.
The evaluation of germs at `f(x̄)` is the evaluation at `x̄` of their images in `𝒪_{X, x̄}`.

## References

* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : X ⟶ Y` be a representable morphism and `x̄` a geometric point of `X`. The composite of
the map `𝒪_{Y, f(x̄)} → 𝒪_{X, x̄}` with the evaluation at `x̄` is the evaluation at `f(x̄)`. -/
theorem geometricEval_comp_of_relativelyRepresentable
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (x : GeometricPoint B S hS X.1)
    {φ : ↥(etaleLocalRing B S hS Y.1 (geometricPointMap f.hom x)) →+*
      ↥(etaleLocalRing B S hS X.1 x)}
    (hφ : IsEtaleLocalRingMap f.hom x φ) :
    (geometricEval B S hS X.1 x).comp φ =
      geometricEval B S hS Y.1 (geometricPointMap f.hom x) := by
  -- the triangle on the germ over a pointed chart `N` of `Y`, through the base change `X ×_Y N`
  have key : ∀ (N : SmallEtaleNeighborhood (geometricPointMap f.hom x))
      (a : (structurePresheaf B S hS Y.1).obj (op N.chart)),
      geometricEval B S hS X.1 x
          (φ (etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) (op N) a)) =
        geometricEval B S hS Y.1 (geometricPointMap f.hom x)
          (etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) (op N) a) := by
    intro N a
    refine geometricEval_isEtaleLocalRingMap_germ B S hS X.1 f.hom x hφ
      ((SmallEtaleNeighborhood.baseChange B S hS f hf x).obj N) N
      (hf.snd N.chart.1.hom) (hf.w N.chart.1.hom) ?_ a
    exact congrArg Subtype.val (smallBaseChangeFiberMap_smallBaseChangeFiberInv B S hS f hf x
      N.chart ⟨N.point, N.point_comp⟩)
  -- the two evaluations as morphisms out of the colimit, compared on the cocone components
  have hmor : CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
        ((geometricEval B S hS X.1 x).comp φ)) =
      colimit.desc _ (geometricEvalCocone B S hS Y.1 (geometricPointMap f.hom x)) := by
    refine colimit.hom_ext fun N ↦ ?_
    refine Eq.trans ?_ (colimit.ι_desc
      (geometricEvalCocone B S hS Y.1 (geometricPointMap f.hom x)) N).symm
    refine CommRingCat.hom_ext (RingHom.ext fun z ↦ ULift.ext ?_)
    change geometricEval B S hS X.1 x
        (φ (etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) (op N.unop) z.down)) =
      geometricEvalApp B S hS Y.1 N.unop z.down
    exact (key N.unop z.down).trans
      (geometricEval_etaleLocalRingGerm B S hS Y.1 (geometricPointMap f.hom x) N.unop z.down)
  refine RingHom.ext fun t ↦ ?_
  exact congrArg ULift.down (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hmor) t)

/-- Let `g : U ⟶ W` be a morphism of schemes and `ū` a geometric point of `U`. The composite of the
map `𝒪_{W, g(ū)} → 𝒪_{U, ū}` with the evaluation at `ū` is the evaluation at `g(ū)`. -/
theorem geometricEval_comp_yoneda {U₀ W₀ : BigFppfOver B S hS} (g : U₀ ⟶ W₀)
    (ubar : GeometricPoint B S hS (yoneda.obj U₀))
    {φ : ↥(etaleLocalRing B S hS (yoneda.obj W₀) (geometricPointMap (yoneda.map g) ubar)) →+*
      ↥(etaleLocalRing B S hS (yoneda.obj U₀) ubar)}
    (hφ : IsEtaleLocalRingMap (yoneda.map g) ubar φ) :
    (geometricEval B S hS (yoneda.obj U₀) ubar).comp φ =
      geometricEval B S hS (yoneda.obj W₀) (geometricPointMap (yoneda.map g) ubar) :=
  geometricEval_comp_of_relativelyRepresentable B S hS
    (X := ⟨yoneda.obj U₀, isAlgebraicSpace_yoneda B S hS U₀⟩)
    (Y := ⟨yoneda.obj W₀, isAlgebraicSpace_yoneda B S hS W₀⟩)
    (ObjectProperty.homMk (yoneda.map g)) (relativelyRepresentable_yoneda_map B S hS g) ubar hφ

end AlgebraicGeometry.Space

end
