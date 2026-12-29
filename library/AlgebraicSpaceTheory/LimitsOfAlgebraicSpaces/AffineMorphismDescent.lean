/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/AffineMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineMorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineStageSiteSmall
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.BaseChangeLimitsConvention
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismProperties

/-!
# Affineness of a morphism descends to a stage of a limit of bases, under the chapter's convention

In Situation 70.6.1 of the source (tag 084W), carried by
`AlgebraicGeometry.Space.MorphismDescentSituation`, Lemma 70.6.3 (tag 084Y) says that if the
base change `f : X ⟶ Y` of `f₀` to the limit `B` is affine, then the base change
`f_i : X_i ⟶ Y_i` to some stage `B_i` is affine.

The source's proof: choose an affine scheme `V₀` and a surjective étale morphism `V₀ ⟶ Y₀`, and
set `V_i = V₀ ×_{Y₀} Y_i` and `V = V₀ ×_{Y₀} Y`. Since `f` is affine, `V ×_Y X` is affine; it is
the limit of the `V_i ×_{Y_i} X_i`, so by Stacks 07SQ some `V_i ×_{Y_i} X_i` is affine, and then
`f_i` is affine by Stacks 03WG.

The chapter works under the convention of its Section 70.2 (tag 07SD) that every ring considered
has its spectrum in the big fppf site. For the system of bases this is
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`, and it is the one hypothesis of the
results here beyond those of the situation; the source's two appeals to other lemmas, Stacks
07SF for the affineness of `B ⟶ B₀` and Stacks 07SQ for the system `V_i ×_{Y_i} X_i`, are made
under it.

## Main results

All in the namespace `AlgebraicGeometry.Space.MorphismDescentSituation`:

* `siteContainsBaseChangeLimits_stagesBaseChangeSystem`: the convention holds for every system
  `B_i ×_{B₀} T`, in particular for `V_i ×_{Y_i} X_i`.

## Implementation notes

*Why the convention is needed.* It cannot be dropped from the statement. Let `k` be a prime
field, let `K` be a field extension of `k` whose cardinality is at least the size cutoff of the
site, written as the directed union of its subfields `K_i` finitely generated over `k`, and let
`B_i = Spec K_i`, `B₀ = Y₀ = Spec k`, `X₀ = ℙ¹_k` and `f₀` the structure morphism. A morphism
from a nonempty scheme of the site to `Spec K` would embed `K` in the ring of functions of a
nonempty affine open of that scheme, which is smaller than the cutoff; so the limit of the `B_i`
in presheaves on the site is represented by the empty scheme, `f` is an isomorphism and hence
affine, and yet no `f_i : ℙ¹_{K_i} ⟶ Spec K_i` is affine. This system satisfies every
hypothesis of the situation and fails the convention: the limit of the `B_i` is `Spec K`, which
is not in the site.

*Which fibre product.* `B_i ×_{B₀} (X₀ ×_{Y₀} V₀)` and `V_i ×_{Y_i} X_i` are the same object, the
limit of `B_i ⟶ B₀ ⟵ X₀ ⟶ Y₀ ⟵ V₀`. The first spelling is the one in which the stages form the
descent situation
`AlgebraicGeometry.Space.MorphismDescentSituation.stagesBaseChangeDescentSituation` that Stacks
07SQ is applied to, so it is the one used.

## References

* [Stacks Project, Tag 084Y](https://stacks.math.columbia.edu/tag/084Y)
* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
* [Stacks Project, Tag 07SD](https://stacks.math.columbia.edu/tag/07SD)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 07SQ](https://stacks.math.columbia.edu/tag/07SQ)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.MorphismDescentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS hZ I)

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` of presheaves on the big fppf site is slow
/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance hasPullbacks_presheaf_AffineMorphismDescent :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Pullbacks of presheaves on the big fppf site, found directly from `HasPullbacks`. -/
local instance (priority := high) hasPullback_presheaf_AffineMorphismDescent
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- **The chapter's convention passes to the system `B_i ×_{B₀} T`**, the restriction of the
system of bases to the stages at or beyond the distinguished one, base changed along
`t : T ⟶ B₀`. -/
theorem siteContainsBaseChangeLimits_stagesBaseChangeSystem
    (hconv : SiteContainsBaseChangeLimits B S hS D.base)
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (t : T ⟶ D.base.obj (op D.initial)) :
    SiteContainsBaseChangeLimits B S hS (D.stagesBaseChangeSystem t) :=
  (hconv.comp_subtypeGe D.initial).baseChangeOverSystem (stagesBaseToInitial D) t

end AlgebraicGeometry.Space.MorphismDescentSituation
