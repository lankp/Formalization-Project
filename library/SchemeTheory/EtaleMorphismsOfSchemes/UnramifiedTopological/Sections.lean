/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/UnramifiedTopological/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Topology.Connected.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal

/-!
# Sections of separated unramified morphisms

A section of an unramified morphism is an open immersion and a section of a separated morphism is
a closed immersion, so a section of a morphism which is both unramified and separated is an open
and closed immersion; in particular its image is open and closed.

If the target is connected, a section of a separated unramified morphism identifies the target
with a connected component of the source. Sections correspond canonically to the components on
which the morphism is an isomorphism, and two sections meeting at a point are equal. As a
consequence, two morphisms from a connected scheme to a separated unramified scheme over a base
agree as soon as they agree at one point, together with the induced maps of residue fields
there.

## Main results

* `AlgebraicGeometry.Unramified.section_isOpenImmersion`: a section of an unramified morphism is
  an open immersion.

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
public lemma section_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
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

end
