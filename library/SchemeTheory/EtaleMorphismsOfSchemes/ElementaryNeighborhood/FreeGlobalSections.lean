/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhood/FreeGlobalSections05KY.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood

/-!
# Morphisms of étale neighbourhoods and base change

Let `f : X ⟶ S` be a morphism of schemes and `x` a point of `X`.

## Main definitions

* `AlgebraicGeometry.EtaleNeighborhood.liftBaseChange`: let `W` be an étale neighbourhood of
  `(S, f x)` and `Y` one of `(X, x)`, with a morphism `Y ⟶ W` over `f`; this is the morphism
  `Y ⟶ X ×_S W`.

## Main results

* `AlgebraicGeometry.EtaleNeighborhood.liftBaseChange_fst`: the composite of `liftBaseChange` with
  the first projection is the structure morphism of `Y`.
* `AlgebraicGeometry.EtaleNeighborhood.liftBaseChange_snd`: the composite of `liftBaseChange` with
  the second projection is `h`.
* `AlgebraicGeometry.EtaleNeighborhood.locallyOfFinitePresentation_of_liftBaseChange`: if `f` is
  locally of finite presentation, then so is `h : Y ⟶ W`.

## References

* [Stacks Project, Tag 05KY](https://stacks.math.columbia.edu/tag/05KY)
* [Stacks Project, Tag 05ID](https://stacks.math.columbia.edu/tag/05ID)
* [Stacks Project, Tag 0593](https://stacks.math.columbia.edu/tag/0593)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S)

namespace EtaleNeighborhood

variable {x : X} (W : EtaleNeighborhood S (f x)) (Y : EtaleNeighborhood X x)
  (h : Y.scheme ⟶ W.scheme) (hover : h ≫ W.toBase = Y.toBase ≫ f)

/-- Let `W` be an étale neighbourhood of `(S, f x)` and `Y` one of `(X, x)`, with a morphism `Y ⟶ W`
over `f`. This is the morphism `Y ⟶ X ×_S W`. -/
def liftBaseChange : Y.scheme ⟶ pullback f W.toBase :=
  pullback.lift Y.toBase h hover.symm

/-- The composite of `liftBaseChange` with the first projection is the structure morphism of `Y`. -/
@[simp]
lemma liftBaseChange_fst : liftBaseChange f W Y h hover ≫ pullback.fst f W.toBase = Y.toBase :=
  pullback.lift_fst _ _ _

/-- The composite of `liftBaseChange` with the second projection is `h`. -/
@[simp]
lemma liftBaseChange_snd : liftBaseChange f W Y h hover ≫ pullback.snd f W.toBase = h :=
  pullback.lift_snd _ _ _

/-- The morphism `liftBaseChange` is étale. -/
instance : Etale (liftBaseChange f W Y h hover) := by
  refine MorphismProperty.HasOfPostcompProperty.of_postcomp
    (W' := @Etale) _ (pullback.fst f W.toBase) inferInstance ?_
  rw [liftBaseChange_fst]
  infer_instance

include hover in
/-- If `f` is locally of finite presentation, then so is `h : Y ⟶ W`. -/
lemma locallyOfFinitePresentation_of_liftBaseChange [LocallyOfFinitePresentation f] :
    LocallyOfFinitePresentation h := by
  rw [← liftBaseChange_snd f W Y h hover]
  exact MorphismProperty.comp_mem (@LocallyOfFinitePresentation) _ _ inferInstance inferInstance

end EtaleNeighborhood

end AlgebraicGeometry
