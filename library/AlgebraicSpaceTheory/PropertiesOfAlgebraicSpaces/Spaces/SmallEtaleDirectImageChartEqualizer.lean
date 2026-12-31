/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDirectImageChartEqualizer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ForkOfTypes
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleCounitFork
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Sections of the direct image of a sheaf of sets as an equalizer

Let $f \colon X \to Y$ be a morphism of algebraic spaces, $P$ a sheaf of sets on the small étale
site of $X$ and $V$ an étale chart of $Y$. For an étale chart $W$ of $X$ which covers $X \times_Y
V$, the set $(f_*P)(V)$ is the equalizer of the two maps from $P(W)$ to $P(W \times_{X \times_Y V}
W)$.

## Main definitions

* `CategoryTheory.Functor.equalizerSubtypeEquivOfIso`: isomorphic functors have the same equalizers.
* `AlgebraicGeometry.Space.smallEtaleDirectImageChartEqualizerEquiv`: the description of $(f_*P)(V)$
  as an equalizer.

## Main results

* `AlgebraicGeometry.Space.exists_smallEtaleDirectImageChartEqualizerEquiv`: there are charts for
  which $(f_*P)(V)$ is such an equalizer.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03H7](https://stacks.math.columbia.edu/tag/03H7)
* [Stacks Project, Tag 075M](https://stacks.math.columbia.edu/tag/075M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v v' w u

namespace CategoryTheory.Functor

variable {J : Type v} [Category.{v'} J] {F G : J ⥤ Type w}

/-- An isomorphism of functors to sets identifies the equalizers of the images of two parallel
arrows. -/
def equalizerSubtypeEquivOfIso (e : F ≅ G) {a b : J} (f g : a ⟶ b) :
    {x : F.obj a // F.map f x = F.map g x} ≃ {y : G.obj a // G.map f y = G.map g y} :=
  Equiv.subtypeEquiv (e.app a).toEquiv fun x ↦ by
    rw [show (e.app a).toEquiv x = e.hom.app a x from rfl, ← NatTrans.naturality_apply,
      ← NatTrans.naturality_apply]
    exact ((e.app b).toEquiv.apply_eq_iff_eq).symm

end CategoryTheory.Functor

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The restriction to the small étale site of the sheaf on the spaces-étale site which corresponds
to $P$ is $P$. -/
noncomputable def smallEtaleDirectImagePresentationIso
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) :
    (comparisonFunctor B S hS X).op ⋙
        ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj ≅ P.obj :=
  (sheafToPresheaf (SmallEtale.topology B S hS X.1) (Type u)).mapIso
    ((smallEtaleComparisonRestriction B S hS X).asEquivalence.counitIso.app P)

/-- For $W' = W \times_U W$ with projections $a$ and $b$ to an étale chart $W \to U$, the two
restrictions of a section over $U$ to $W'$ agree. -/
theorem smallEtaleDirectImageChartEqualizer_fork_comm
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    {U : SpacesEtale B S hS X} {W W' : SmallEtale B S hS X.1} {a b : W' ⟶ W}
    {g : (comparisonFunctor B S hS X).obj W ⟶ U}
    (hpb : IsPullback ((comparisonFunctor B S hS X).map a)
      ((comparisonFunctor B S hS X).map b) g g) :
    ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map g.op ≫
        ((comparisonFunctor B S hS X).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj).map a.op =
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map g.op ≫
        ((comparisonFunctor B S hS X).op ⋙
          ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj).map
            b.op := by
  change ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map g.op ≫
        ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map
          ((comparisonFunctor B S hS X).map a).op =
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map g.op ≫
        ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj.map
          ((comparisonFunctor B S hS X).map b).op
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hpb.w]

/-- If an étale chart $W$ covers $X \times_Y V$ and $W' = W \times_{X \times_Y V} W$, then
$(f_*P)(V)$ is the equalizer of the two maps from $P(W)$ to $P(W')$. -/
noncomputable def smallEtaleDirectImageChartEqualizerEquiv (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y.1)
    {W W' : SmallEtale B S hS X.1} {a b : W' ⟶ W}
    {g : (comparisonFunctor B S hS X).obj W ⟶ chartBaseChange B S hS f V}
    (hg : SpacesEtale.IsCovering B S hS X
      ⟨chartBaseChange B S hS f V, PreZeroHypercover.singleton.{u + 1} g⟩)
    (hpb : IsPullback ((comparisonFunctor B S hS X).map a)
      ((comparisonFunctor B S hS X).map b) g g) :
    ((smallEtaleDirectImage B S hS f).obj P).obj.obj (op V) ≃
      {y : P.obj.obj (op W) // P.obj.map a.op y = P.obj.map b.op y} :=
  (Fork.IsLimit.ptEquivSubtype (isLimitForkOfEtaleChartCovering B S hS X
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).obj
      ((smallEtaleComparisonRestriction B S hS X).asEquivalence.inverse.obj P).property hg hpb
      (smallEtaleDirectImageChartEqualizer_fork_comm B S hS P hpb))).trans
    (Functor.equalizerSubtypeEquivOfIso
      (smallEtaleDirectImagePresentationIso B S hS P) a.op b.op)

/-- If an étale chart $W$ of $X$ covers $X \times_Y V$, then $(f_*P)(V)$ is the equalizer of two
maps from $P(W)$ to $P(W')$ for an étale chart $W'$. -/
theorem exists_smallEtaleDirectImageChartEqualizerEquiv_of_presentation (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y.1)
    {W : SmallEtale B S hS X.1}
    (g : (comparisonFunctor B S hS X).obj W ⟶ chartBaseChange B S hS f V)
    (hg : SpacesEtale.IsCovering B S hS X
      ⟨chartBaseChange B S hS f V, PreZeroHypercover.singleton.{u + 1} g⟩) :
    ∃ (W' : SmallEtale B S hS X.1) (a b : W' ⟶ W),
      Nonempty (((smallEtaleDirectImage B S hS f).obj P).obj.obj (op V) ≃
        {y : P.obj.obj (op W) // P.obj.map a.op y = P.obj.map b.op y}) := by
  obtain ⟨W', a, b, hpb⟩ :=
    exists_etaleChart_isPullback_self B S hS X (chartBaseChange B S hS f V) W g
  exact ⟨W', a, b, ⟨smallEtaleDirectImageChartEqualizerEquiv B S hS f P V hg hpb⟩⟩

/-- For an étale chart $V$ of $Y$, the set $(f_*P)(V)$ is the equalizer of two maps from $P(W)$ to
$P(W')$ for étale charts $W$ and $W'$ of $X$ ([Stacks, Tag 03H7]). -/
@[stacks 03H7 "for the direct image on the small étale sites"]
theorem exists_smallEtaleDirectImageChartEqualizerEquiv (f : X ⟶ Y)
    (P : Sheaf (SmallEtale.topology B S hS X.1) (Type u)) (V : SmallEtale B S hS Y.1) :
    ∃ (W W' : SmallEtale B S hS X.1) (a b : W' ⟶ W),
      Nonempty (((smallEtaleDirectImage B S hS f).obj P).obj.obj (op V) ≃
        {y : P.obj.obj (op W) // P.obj.map a.op y = P.obj.map b.op y}) := by
  obtain ⟨W, g, -, -, hg⟩ :=
    exists_etaleChart_singleton_covering B S hS X (chartBaseChange B S hS f V)
  exact ⟨W, exists_smallEtaleDirectImageChartEqualizerEquiv_of_presentation B S hS f P V g hg⟩

end AlgebraicGeometry.Space
