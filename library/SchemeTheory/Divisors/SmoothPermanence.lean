/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularImmersion/SmoothPermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Divisors.Implications
public import SchemeTheory.Divisors.Relative.SmoothSection
public import SchemeTheory.Divisors.Spaces.RegularImmersionComposition
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Regular immersions and smooth morphisms

## Main definitions

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.graph`: the graph of an immersion `i : Z ⟶ X` over a
  morphism `f : X ⟶ S`.

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.isKoszulRegularImmersion_of_comp_of_smooth`: `i` is
  Koszul-regular if `f` is smooth and `i ≫ f` is a Koszul-regular immersion.

## References

* [Stacks Project, Tag 067S](https://stacks.math.columbia.edu/tag/067S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

variable {Y X S : Scheme.{u}}

/-- The graph of `i : Y ⟶ X` relative to `f : X ⟶ S`, as a morphism into the fibre product of
`i ≫ f` and `f`. It is a section of the first projection. -/
@[ega "I 5.3.11"]
noncomputable def graph (i : Y ⟶ X) (f : X ⟶ S) : Y ⟶ pullback (i ≫ f) f :=
  pullback.lift (𝟙 Y) i (by simp)

/-- The graph is a section of the first projection. -/
@[simp]
theorem graph_fst (i : Y ⟶ X) (f : X ⟶ S) :
    graph i f ≫ pullback.fst (i ≫ f) f = 𝟙 Y :=
  pullback.lift_fst _ _ _

/-- The graph followed by the second projection is the original morphism. -/
@[simp]
theorem graph_snd (i : Y ⟶ X) (f : X ⟶ S) :
    graph i f ≫ pullback.snd (i ≫ f) f = i :=
  pullback.lift_snd _ _ _

/-- The graph of an immersion relative to a smooth morphism is a regular immersion. -/
private theorem isRegularImmersion_graph (i : Y ⟶ X) (f : X ⟶ S) [Smooth f] :
    letI : IsImmersion (graph i f) :=
      DCAG.AlgebraicGeometry.isImmersion_of_comp_eq_id _ _ (graph_fst i f)
    IsRegularImmersion (graph i f) :=
  DCAG.AlgebraicGeometry.isRegularImmersion_of_smooth_section
    (pullback.fst (i ≫ f) f) (graph i f) (graph_fst i f)

/-- If the composite of an immersion with a smooth morphism is Koszul-regular, then so is the
immersion ([Stacks, Tag 067S]). -/
@[stacks 067S "koszul_regular"]
theorem isKoszulRegularImmersion_of_comp_of_smooth
    (i : Y ⟶ X) (f : X ⟶ S) [IsImmersion i] [IsImmersion (i ≫ f)] [Smooth f]
    (hj : IsKoszulRegularImmersion (i ≫ f)) : IsKoszulRegularImmersion i := by
  have hΓim : IsImmersion (graph i f) :=
    DCAG.AlgebraicGeometry.isImmersion_of_comp_eq_id _ _ (graph_fst i f)
  have hΓ : IsKoszulRegularImmersion (graph i f) :=
    isKoszulRegularImmersion_of_isRegularImmersion _
      (isRegularImmersion_graph i f)
  have hsnd : IsKoszulRegularImmersion (pullback.snd (i ≫ f) f) :=
    DCAG.AlgebraicGeometry.isKoszulRegularImmersion_pullback_snd_of_flat (i ≫ f) f hj
  convert DCAG.AlgebraicGeometry.isKoszulRegularImmersion_comp
    (graph i f) (pullback.snd (i ≫ f) f) hΓ hsnd
  exact (graph_snd i f).symm

end DCAG.AlgebraicGeometry.RegularIdealSheaf

end
