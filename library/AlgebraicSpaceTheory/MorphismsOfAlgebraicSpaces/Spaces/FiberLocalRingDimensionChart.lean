/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiberLocalRingDimensionChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionChart

/-!
# Reading the dimension of the local ring of a fibre off a single étale chart

The first of the three invariants of Stacks 04NM, the dimension of the local ring of the fibre
at a point of a morphism of algebraic spaces, is defined in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/RelativeDimensionAtPoint.lean` as
the condition that the
germ property of Tag 04NJ hold in *every* pointed pair of étale charts at the point. This file
turns that quantifier into a numerical equation read off one chart, exactly as
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/RelativeDimensionChart.lean` does
for the relative
dimension of Tag 04NL.

## Main results

* `AlgebraicGeometry.MorphismOfGerms.ringKrullDim_stalk_fiber_eq_of_agreeNear`: the Krull
  dimension of the local ring of the fibre of a representative at the distinguished point
  depends only on the germ of that representative, and
  `AlgebraicGeometry.hasFiberLocalRingDimension_iff_of_rep`,
  `AlgebraicGeometry.hasFiberLocalRingDimension_ofSchemeHom_iff` read the property of Tag 04NJ
  off an arbitrary, respectively the canonical, representative.

## Implementation notes

The square lemma `AlgebraicGeometry.ringKrullDim_stalk_fiber_eq_of_etale_square` is imported
from `library/SchemeTheory/Descent/Germs/FiberLocalRingDimension.lean`. Its proof is
the composite of two facts about the morphism of fibres induced by the square: it is étale
(Tag 04NI, `AlgebraicGeometry.etale_fiberMap`), and an étale morphism preserves the Krull
dimension of local rings (Tag 04N8, `AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale`).

`AlgebraicGeometry.HasFiberLocalRingDimension` is an existential over representatives of the
germ, so reading it off one representative needs invariance under
`AlgebraicGeometry.MorphismOfGerms.Representative.AgreeNear`; that is the square lemma applied
twice, with the inclusion of a common smaller neighbourhood as the étale vertical arrow on the
source and the identity on the target.

Chart independence at the level of the space is Tag 04NC
(`AlgebraicGeometry.Space.chart_property_iff_of_pointedCharts`), which needs no
algebraic-space hypothesis; the hypotheses `hF` and `hG` appear only because they are recorded
in the definition of `AlgebraicGeometry.Space.HasFiberLocalRingDimension`, following the source.
The second equation indexes the point of the space by a point of the source chart through the
comparison bijection `AlgebraicGeometry.Space.pointsEquivScheme` of Tag 03BX clause (1); this is
the form a localisation argument on a chart consumes. The pointed chart built from a
field-valued point of the source chart is
`AlgebraicGeometry.Space.EtaleChartAtPoint.ofFieldValuedPoint`, reused from the Tag 04NL file.

## References

* [Stacks Project, Tag 04N8](https://stacks.math.columbia.edu/tag/04N8)
* [Stacks Project, Tag 04NC](https://stacks.math.columbia.edu/tag/04NC)
* [Stacks Project, Tag 04NI](https://stacks.math.columbia.edu/tag/04NI)
* [Stacks Project, Tag 04NJ](https://stacks.math.columbia.edu/tag/04NJ)
* [Stacks Project, Tag 04NM](https://stacks.math.columbia.edu/tag/04NM)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Precomposing with an étale morphism does not change the Krull dimension of the local ring of
the fibre. -/
private theorem ringKrullDim_stalk_fiber_comp_etale {X' X Y : Scheme.{u}} (g : X' ⟶ X) [Etale g]
    (f : X ⟶ Y) (x' : X') :
    ringKrullDim (((g ≫ f).fiber ((g ≫ f) x')).presheaf.stalk ((g ≫ f).asFiber x')) =
      ringKrullDim ((f.fiber (f (g x'))).presheaf.stalk (f.asFiber (g x'))) :=
  ringKrullDim_stalk_fiber_eq_of_etale_square (g ≫ f) g (𝟙 Y) f (by simp) x'

namespace MorphismOfGerms

/-- The Krull dimension of the local ring of the fibre of a representative of a morphism of
germs at the distinguished point depends only on the morphism of germs: two representatives
which agree near the distinguished point give the same value. -/
public theorem ringKrullDim_stalk_fiber_eq_of_agreeNear {X Y : GermOfScheme.{u}}
    (r s : Representative X Y) (hrs : r.AgreeNear s) :
    ringKrullDim ((r.hom.fiber (r.hom ⟨X.point, r.mem_source⟩)).presheaf.stalk
        (r.hom.asFiber ⟨X.point, r.mem_source⟩)) =
      ringKrullDim ((s.hom.fiber (s.hom ⟨X.point, s.mem_source⟩)).presheaf.stalk
        (s.hom.asFiber ⟨X.point, s.mem_source⟩)) := by
  obtain ⟨W, hxW, hWr, hWs, heq⟩ := hrs
  have key (t : Representative X Y) (hWt : W ≤ t.source) :
      ringKrullDim
          (((X.scheme.homOfLE hWt ≫ t.hom).fiber
            ((X.scheme.homOfLE hWt ≫ t.hom) ⟨X.point, hxW⟩)).presheaf.stalk
            ((X.scheme.homOfLE hWt ≫ t.hom).asFiber ⟨X.point, hxW⟩)) =
        ringKrullDim ((t.hom.fiber (t.hom ⟨X.point, t.mem_source⟩)).presheaf.stalk
          (t.hom.asFiber ⟨X.point, t.mem_source⟩)) := by
    have hetale : Etale (X.scheme.homOfLE hWt) :=
      HasRingHomProperty.of_isOpenImmersion RingHom.Etale.containsIdentities
    have hpt : X.scheme.homOfLE hWt ⟨X.point, hxW⟩ = ⟨X.point, t.mem_source⟩ :=
      Subtype.ext (by simp)
    rw [ringKrullDim_stalk_fiber_comp_etale (X.scheme.homOfLE hWt) t.hom ⟨X.point, hxW⟩, hpt]
  rw [← key r hWr, ← key s hWs, heq]

end MorphismOfGerms

/-- The property of Tag 04NJ read off an arbitrary representative: the local ring of the fibre
of a morphism of germs at the distinguished point has dimension `d` exactly when the one of a
chosen representative does. -/
public theorem hasFiberLocalRingDimension_iff_of_rep {X Y : GermOfScheme.{u}} (d : ℕ∞)
    {f : MorphismOfGerms X Y} (r : MorphismOfGerms.Representative X Y)
    (hr : MorphismOfGerms.mk r = f) :
    HasFiberLocalRingDimension d f ↔
      ringKrullDim ((r.hom.fiber (r.hom ⟨X.point, r.mem_source⟩)).presheaf.stalk
        (r.hom.asFiber ⟨X.point, r.mem_source⟩)) = (d : WithBot ℕ∞) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ ⟨r, hr, hd⟩⟩
  obtain ⟨s, hs, hsd⟩ := hd
  exact (MorphismOfGerms.ringKrullDim_stalk_fiber_eq_of_agreeNear s r
    (MorphismOfGerms.mk_eq_mk_iff.mp (hs.trans hr.symm))).symm.trans hsd

/-- The property of Tag 04NJ for the germ morphism induced by a morphism of schemes at a point
is the equation on the Krull dimension of the local ring of the fibre of that morphism of
schemes. -/
public theorem hasFiberLocalRingDimension_ofSchemeHom_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (d : ℕ∞) :
    HasFiberLocalRingDimension d (MorphismOfGerms.ofSchemeHom f x) ↔
      ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) = (d : WithBot ℕ∞) := by
  have hpt : X.topIso.hom (⟨x, by simp⟩ : (⊤ : X.Opens)) = x := by simp
  have hrep : MorphismOfGerms.mk
      ({ source := ⊤
         mem_source := by simp
         hom := X.topIso.hom ≫ f
         map_point := by change f x = f x; rfl } :
        MorphismOfGerms.Representative ⟨X, x⟩ ⟨Y, f x⟩) =
      MorphismOfGerms.ofSchemeHom f x := rfl
  rw [hasFiberLocalRingDimension_iff_of_rep d _ hrep,
    ringKrullDim_stalk_fiber_comp_etale X.topIso.hom f (⟨x, by simp⟩ : (⊤ : X.Opens)), hpt]

end AlgebraicGeometry

end
