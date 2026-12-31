/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/NagataFormalism.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Formalism
public import SchemeTheory.MoreOnFlatness.NagataCompactification.Basic

/-!
# The upper shriek formalism of Nagata compactifications

Every separated morphism of finite type `f : X ⟶ Y` with Noetherian target has a compactification
by Nagata's theorem [Stacks, Tag 0F41]. Choosing one for every such `f` gives the canonical
instance `DCAG.Duality.UpperShriek.nagata` of the upper shriek formalism
`DCAG.Duality.UpperShriek.ofCompactifications`, which is `DCAG.Duality.UpperShriek.ofNagata` at
that input.

## Main definitions

* `DCAG.Duality.hasCompactification_of_isShriekable`: a shriekable morphism has a compactification.
* `DCAG.Duality.nagataCompactification`: a chosen compactification of each shriekable morphism.
* `DCAG.Duality.UpperShriek.nagata`: the upper shriek formalism on `D⁺_QCoh` of these
  compactifications.

## References

* [Stacks Project, Tag 0A9Y](https://stacks.math.columbia.edu/tag/0A9Y)
* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0ATY](https://stacks.math.columbia.edu/tag/0ATY)
* [Stacks Project, Tag 0F41](https://stacks.math.columbia.edu/tag/0F41)
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

/-- Nagata compactification for shriekable morphisms [Stacks, Tag 0F41]: a separated morphism of
finite type with Noetherian target factors as a quasi-compact open immersion followed by a proper
morphism. -/
@[sga "4 XVII 3.2.3" "(iii), special case",
  sga "4½ Arcata 4.5.1" "more general",
  sga "7 XIII 2.1.6"]
theorem hasCompactification_of_isShriekable {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsShriekable f) : HasCompactification f :=
  have := hf.target_noetherian
  have := hf.isSeparated
  have := hf.locallyOfFiniteType
  have := hf.quasiCompact
  hasCompactification_of_compactSpace_quasiSeparatedSpace f

/-- A chosen compactification of a shriekable morphism, from Nagata's theorem [Stacks, Tag 0F41]. -/
@[sga "4½ Arcata 4.5.1"]
def nagataCompactification {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : IsShriekable f) :
    CompactificationOf (Over.mk f) :=
  (hasCompactification_of_isShriekable hf).choose

namespace UpperShriek

/-- The upper shriek formalism of Nagata compactifications: the functors `f^!` of [Stacks, Tag 0A9Y]
on `D⁺_QCoh` for every shriekable `f`, with their comparisons ([Stacks, Tag 0ATX],
[Stacks, Tag 0ATY]), at the compactifications `nagataCompactification`. -/
abbrev nagata : UpperShriek fun X : Scheme.{u} ↦ quasiCoherentDerivedCategoryPlusOfModel X :=
  ofCompactifications nagataCompactification

end UpperShriek

end DCAG.Duality
