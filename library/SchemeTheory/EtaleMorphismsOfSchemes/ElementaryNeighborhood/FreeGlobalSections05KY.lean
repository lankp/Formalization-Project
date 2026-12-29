/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhood/FreeGlobalSections05KY.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import Preliminaries.CommutativeAlgebra.Module.Kaplansky

/-!
# Free global sections on an étale neighbourhood over the local ring of the base

Stacks 05KY asserts, for a morphism `f : X ⟶ S` locally of finite presentation and a
quasi-coherent module `F` of finite type on `X` which is flat over `S` at a point `x`, the
existence of an *elementary* étale neighbourhood `U` of `(S, f x)` together with a pointed affine
scheme `X'` over `Spec 𝒪_{U, u}` which is étale over `X ×_S Spec 𝒪_{U, u}`, on which the pullback
of `F` is of finite presentation and has *free* global sections over `𝒪_{U, u}`.

This file carries out the passage from the shape in which Stacks 05ID delivers its conclusion —
compatible elementary étale neighbourhoods `U` of `(S, f x)` and `Y` of `(X, x)`, both affine,
with a morphism `h : Y ⟶ U` over `f`, and projective global sections over `Γ(U, ⊤)` — to the
shape Stacks 05KY asserts, where the base has been replaced by the spectrum of the local ring
`𝒪_{U, u}`. The scheme `X'` is the base change `Y ×_U Spec 𝒪_{U, u}`, and every clause of
Stacks 05KY's conclusion except the projectivity of the global sections is derived here.

## Main definitions

* `AlgebraicGeometry.EtaleNeighborhood.liftBaseChange` is the comparison morphism
  `Y ⟶ X ×_S W` attached to an étale neighbourhood `Y` of `(X, x)` lying over an étale
  neighbourhood `W` of `(S, f x)`.

## Implementation notes

`AlgebraicGeometry.EtaleNeighborhood.liftBaseChange` is étale by étale cancellation
(`CategoryTheory.MorphismProperty.HasOfPostcompProperty`, available for `Etale` over `Etale`):
its composite with the first projection of `X ×_S U` is the étale structure morphism of `Y`, and
that first projection is étale as a base change of the structure morphism of `U`. Étaleness of
the morphism to `X ×_S Spec 𝒪_{U, u}` is then obtained by rewriting that morphism as a base
change of `liftBaseChange` along the two pasting isomorphisms
`CategoryTheory.Limits.pullbackRightPullbackFstIso` and
`CategoryTheory.Limits.pullbackLeftPullbackSndIso`; no diagonal or separatedness argument is
needed, and the identification is checked clause by clause with
`CategoryTheory.Limits.pullback.hom_ext`.

The residue field clause uses that `AlgebraicGeometry.Scheme.fromSpecStalk` is surjective on
stalks, a property stable under base change, and that a morphism surjective on stalks induces an
isomorphism of residue fields. Note that the structure morphism of an elementary étale
neighbourhood does *not* induce an isomorphism of local rings, so this clause cannot be obtained
by identifying `𝒪_{U, u}` with `𝒪_{S, f x}`.

Local finite presentation of `h` is read off the factorization
`h = liftBaseChange ≫ (X ×_S W ⟶ W)`:
both factors are locally of finite presentation, the first because it is étale and the second
because it is a base change of `f`. This avoids the cancellation property for local finite
presentation, which is not available.

The one clause left as the hypothesis `hID` is projectivity of the global sections over
`𝒪_{U, u}`; it is the conclusion of Stacks 05ID (generalized from finitely presented to finite
type modules by Stacks 05I5) transported along the base change, and it is turned into freeness
here by Stacks 0593.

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

section Localize

namespace EtaleNeighborhood

variable {x : X} (W : EtaleNeighborhood S (f x)) (Y : EtaleNeighborhood X x)
  (h : Y.scheme ⟶ W.scheme) (hover : h ≫ W.toBase = Y.toBase ≫ f)

/-- The comparison morphism from an étale neighbourhood `Y` of `(X, x)` which lies over an étale
neighbourhood `W` of `(S, f x)` to the base change `X ×_S W`. -/
def liftBaseChange : Y.scheme ⟶ pullback f W.toBase :=
  pullback.lift Y.toBase h hover.symm

/-- The comparison morphism `liftBaseChange` composed with the first projection of `X ×_S W` is the
structure morphism of `Y`. -/
@[simp]
lemma liftBaseChange_fst : liftBaseChange f W Y h hover ≫ pullback.fst f W.toBase = Y.toBase :=
  pullback.lift_fst _ _ _

/-- The comparison morphism `liftBaseChange` composed with the second projection of `X ×_S W` is
`h`. -/
@[simp]
lemma liftBaseChange_snd : liftBaseChange f W Y h hover ≫ pullback.snd f W.toBase = h :=
  pullback.lift_snd _ _ _

/-- The comparison morphism to `X ×_S W` is étale. -/
instance : Etale (liftBaseChange f W Y h hover) := by
  refine MorphismProperty.HasOfPostcompProperty.of_postcomp
    (W' := @Etale) _ (pullback.fst f W.toBase) inferInstance ?_
  rw [liftBaseChange_fst]
  infer_instance

include hover in
/-- A morphism which factors through the comparison morphism to `X ×_S W` is locally of finite
presentation. -/
lemma locallyOfFinitePresentation_of_liftBaseChange [LocallyOfFinitePresentation f] :
    LocallyOfFinitePresentation h := by
  rw [← liftBaseChange_snd f W Y h hover]
  exact MorphismProperty.comp_mem (@LocallyOfFinitePresentation) _ _ inferInstance inferInstance

end EtaleNeighborhood

end Localize

end AlgebraicGeometry

end
