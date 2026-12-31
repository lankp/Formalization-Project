/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiberLocalRingDimensionChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionChart
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.Descent.Germ.OfSchemeHom
public import SchemeTheory.Descent.Germs.FiberLocalRingDimension

/-!
# The local ring of the fibre at a point of a chart

The Krull dimension of the local ring of the fibre, at a point of a morphism of schemes, depends
only on the germ of the morphism. So the dimension of the local ring of the fibre of a morphism of
algebraic spaces at a point, defined by all pairs of étale charts, is read off one pair.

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

/-- Two representatives of a morphism of germs that agree near the distinguished point have, at this
point, local rings of the fibre of the same Krull dimension. -/
theorem ringKrullDim_stalk_fiber_eq_of_agreeNear {X Y : GermOfScheme.{u}}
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

/-- A morphism of germs has a local ring of the fibre of dimension `d` if and only if one given
representative has. -/
theorem hasFiberLocalRingDimension_iff_of_rep {X Y : GermOfScheme.{u}} (d : ℕ∞)
    {f : MorphismOfGerms X Y} (r : MorphismOfGerms.Representative X Y)
    (hr : MorphismOfGerms.mk r = f) :
    HasFiberLocalRingDimension d f ↔
      ringKrullDim ((r.hom.fiber (r.hom ⟨X.point, r.mem_source⟩)).presheaf.stalk
        (r.hom.asFiber ⟨X.point, r.mem_source⟩)) = (d : WithBot ℕ∞) := by
  refine ⟨fun ⟨s, hs, hsd⟩ ↦ ?_, fun hd ↦ ⟨r, hr, hd⟩⟩
  exact (MorphismOfGerms.ringKrullDim_stalk_fiber_eq_of_agreeNear s r
    (MorphismOfGerms.mk_eq_mk_iff.mp (hs.trans hr.symm))).symm.trans hsd

/-- The germ of a morphism of schemes `f` at `x` has a local ring of the fibre of dimension `d` if
and only if the local ring of the fibre of `f` at `x` has Krull dimension `d`. -/
theorem hasFiberLocalRingDimension_ofSchemeHom_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (d : ℕ∞) :
    HasFiberLocalRingDimension d (MorphismOfGerms.ofSchemeHom f x) ↔
      ringKrullDim ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) = (d : WithBot ℕ∞) := by
  have hpt : X.topIso.hom (⟨x, by simp⟩ : (⊤ : X.Opens)) = x := by simp
  let r : MorphismOfGerms.Representative ⟨X, x⟩ ⟨Y, f x⟩ :=
    { source := ⊤
      mem_source := by simp
      hom := X.topIso.hom ≫ f
      map_point := show f x = f x from rfl }
  have hr : MorphismOfGerms.mk r = MorphismOfGerms.ofSchemeHom f x := rfl
  rw [hasFiberLocalRingDimension_iff_of_rep d r hr,
    ringKrullDim_stalk_fiber_comp_etale X.topIso.hom f (⟨x, by simp⟩ : (⊤ : X.Opens)), hpt]

end AlgebraicGeometry

end
