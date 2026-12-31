/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/UniversalHomeomorphism/Defs/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Preliminaries.Tags.StacksAttribute

/-!
# Universal homeomorphisms of schemes

A morphism of schemes is a *universal homeomorphism* if every base change of it is a homeomorphism
of the underlying topological spaces.

## Main definitions

* `AlgebraicGeometry.UniversalHomeomorphism`: a morphism is a universal homeomorphism.

## Main results

* `AlgebraicGeometry.universalHomeomorphism_comp`: composites of universal homeomorphisms are
  universal homeomorphisms.

## References

* [Stacks Project, Tag 04DD](https://stacks.math.columbia.edu/tag/04DD)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- **Stacks 04DD.** A morphism of schemes is a *universal homeomorphism* if every base change of it
is a homeomorphism of the underlying topological spaces. -/
@[mk_iff, stacks 04DD, ega "IV 2.4.2" "universal homeomorphism", sga "4 VIII 1.4"]
class UniversalHomeomorphism {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  /-- Every base change of `f` is a homeomorphism on the underlying topological spaces. -/
  universally_isHomeomorph : (topologically @IsHomeomorph).universally f

open CategoryTheory in
/-- The composite of universal homeomorphisms is a universal homeomorphism. -/
theorem universalHomeomorphism_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : UniversalHomeomorphism f) (hg : UniversalHomeomorphism g) :
    UniversalHomeomorphism (f ≫ g) := by
  have := topologically_isStableUnderComposition (P := @IsHomeomorph)
    (fun _ _ hf hg => hg.comp hf)
  exact ⟨MorphismProperty.comp_mem _ f g hf.1 hg.1⟩

end AlgebraicGeometry

end
