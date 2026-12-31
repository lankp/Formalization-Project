/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/UnramifiedTopological/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal

/-!
# Sections of unramified morphisms

## Main results

* `AlgebraicGeometry.Unramified.section_isOpenImmersion`: a section of an unramified morphism is an
  open immersion.

## References

* [Stacks Project, Tag 024T](https://stacks.math.columbia.edu/tag/024T)
* [Stacks Project, Tag 024U](https://stacks.math.columbia.edu/tag/024U)
* [Stacks Project, Tag 024V](https://stacks.math.columbia.edu/tag/024V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Unramified

/-- A section of an unramified morphism is an open immersion. -/
@[stacks 024T "part (1)"]
lemma section_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Unramified f] (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    IsOpenImmersion s := by
  have hdiag : @Unramified ≤ (@IsOpenImmersion : MorphismProperty Scheme).diagonal := by
    intro A B g hg
    change IsOpenImmersion (pullback.diagonal g)
    let : Unramified g := hg
    infer_instance
  let : MorphismProperty.HasOfPostcompProperty IsOpenImmersion @Unramified :=
    (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal).2 hdiag
  exact MorphismProperty.of_postcomp (W := IsOpenImmersion) (W' := @Unramified)
    s f inferInstance (by rw [hs]; exact MorphismProperty.id_mem IsOpenImmersion Y)

end AlgebraicGeometry.Unramified
