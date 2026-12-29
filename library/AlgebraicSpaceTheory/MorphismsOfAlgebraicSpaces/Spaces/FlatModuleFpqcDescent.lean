/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleFpqcDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePullbackPermanence
public import Preliminaries.Tags.StacksAttribute

/-!
# Flatness of a module over the base descends along an fpqc covering

Let `{f i : X i ⟶ Y}` be an fpqc covering of algebraic spaces over a scheme `S`, let
`g : Y ⟶ Z` be a morphism and let `G` be a quasi-coherent `𝒪_Y`-module.  If every inverse image
`f i ^* G` is flat over `Z` along `f i ≫ g`, then `G` is flat over `Z`.  This is Morphisms of
Spaces, Lemma 05VY, read along a jointly surjective flat family instead of a single surjective
flat morphism: the pointwise clause (1) of that lemma applies at every point of every member,
and the members cover the points of `Y`.

The second statement is the composition clause of Stacks 05VX read globally: a module flat over
`Y` is flat over `Z` along a flat morphism `Y ⟶ Z`.

## Main results

* `AlgebraicGeometry.Space.isFlatOver_comp_of_isFlat`: flatness over `Y` composes with a flat
  morphism `Y ⟶ Z`.

## References

* [Stacks Project, Tag 05VY](https://stacks.math.columbia.edu/tag/05VY)
* [Stacks Project, Tag 05VX](https://stacks.math.columbia.edu/tag/05VX)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Flatness over the base composes with a flat morphism** (Stacks 05VX, part (1), at every
point).  A quasi-coherent `𝒪_X`-module flat over `Y` is flat over `Z` along `f ≫ g` when
`g : Y ⟶ Z` is flat. -/
theorem isFlatOver_comp_of_isFlat {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite]
    (hF : IsFlatOver B S hS X.2 f.hom F) (hg : IsFlat B S hS g.hom) :
    IsFlatOver B S hS X.2 (f ≫ g).hom F := by
  rw [isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS f F] at hF
  rw [isFlatOver_iff_forall_isFlatOverAtGeometricPoint B S hS (f ≫ g) F]
  exact fun xbar => isFlatOverAtGeometricPoint_comp B S hS f g F xbar (hF xbar)
    (isFlatAt_of_isFlat B S hS g.hom hg _)

end AlgebraicGeometry.Space

end
