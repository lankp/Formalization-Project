/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallBaseChangeOverMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The base change of a morphism over an algebraic space to an étale chart

Let $f \colon Y \to Z$ be a morphism of algebraic spaces over $X$, both representable over $X$, and
$V$ an étale chart of $X$. Then $f$ induces a morphism of schemes $Y \times_X V \to Z \times_X V$.

## Main definitions

* `AlgebraicGeometry.Space.smallBaseChangeOverMap`: this morphism.

## Main results

* `AlgebraicGeometry.Space.eq_smallBaseChangeOverMap`: it is determined by its composites with the
  two projections.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : AlgebraicSpaces B S hS}

/-- For a morphism $V \to W$ of étale charts, the base change $X \times_Y V \to X \times_Y W$ is
compatible with the projections to $X$. -/
theorem smallBaseChange_map_fst {Xx Yy : AlgebraicSpaces B S hS} (f : Xx ⟶ Yy)
    (hf : yoneda.relativelyRepresentable f.hom) {V W : SmallEtale B S hS Yy.1} (k : V ⟶ W) :
    yoneda.map ((smallBaseChange B S hS f hf).map k).hom.left ≫ hf.fst W.obj.hom =
      hf.fst V.obj.hom :=
  hf.lift_fst _ _ _

variable {Y Z : Over X}

/-- The composites $Y \times_X V \to Y \to Z \to X$ and $Y \times_X V \to V \to X$ agree. -/
theorem smallBaseChangeOverMap_cond (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom) (V : SmallEtale B S hS X.1) :
    (hY.fst V.obj.hom ≫ f.left.hom) ≫ Z.hom.hom =
      yoneda.map (hY.snd V.obj.hom) ≫ V.obj.hom := by
  have hw : f.left.hom ≫ Z.hom.hom = Y.hom.hom :=
    congrArg (fun k : Y.left ⟶ X ↦ k.hom) (Over.w f)
  rw [Category.assoc, hw]
  exact hY.w V.obj.hom

/-- The morphism $Y \times_X V \to Z \times_X V$ induced by a morphism $Y \to Z$ over $X$. -/
def smallBaseChangeOverMap (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom) (V : SmallEtale B S hS X.1) :
    hY.pullback V.obj.hom ⟶ hZ.pullback V.obj.hom :=
  hZ.lift (hY.fst V.obj.hom ≫ f.left.hom) (hY.snd V.obj.hom)
    (smallBaseChangeOverMap_cond B S hS f hY V)

/-- The morphism $Y \times_X V \to Z \times_X V$ is compatible with the projections to $V$. -/
@[simp]
theorem smallBaseChangeOverMap_snd (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom) (V : SmallEtale B S hS X.1) :
    smallBaseChangeOverMap B S hS f hY hZ V ≫ hZ.snd V.obj.hom = hY.snd V.obj.hom :=
  hZ.lift_snd _ _ _

/-- The morphism $Y \times_X V \to Z \times_X V$ is compatible with $f$ under the projections to $Y$
and $Z$. -/
@[simp]
theorem yoneda_map_smallBaseChangeOverMap_fst (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom) (V : SmallEtale B S hS X.1) :
    yoneda.map (smallBaseChangeOverMap B S hS f hY hZ V) ≫ hZ.fst V.obj.hom =
      hY.fst V.obj.hom ≫ f.left.hom :=
  hZ.lift_fst _ _ _

/-- The morphism $Y \times_X V \to Z \times_X V$ is determined by its compatibility with the
projections. -/
theorem eq_smallBaseChangeOverMap (f : Y ⟶ Z)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom) (V : SmallEtale B S hS X.1)
    (g : hY.pullback V.obj.hom ⟶ hZ.pullback V.obj.hom)
    (hfst : yoneda.map g ≫ hZ.fst V.obj.hom = hY.fst V.obj.hom ≫ f.left.hom)
    (hsnd : g ≫ hZ.snd V.obj.hom = hY.snd V.obj.hom) :
    g = smallBaseChangeOverMap B S hS f hY hZ V :=
  hZ.hom_ext (hfst.trans (yoneda_map_smallBaseChangeOverMap_fst B S hS f hY hZ V).symm)
    (hsnd.trans (smallBaseChangeOverMap_snd B S hS f hY hZ V).symm)

end AlgebraicGeometry.Space
