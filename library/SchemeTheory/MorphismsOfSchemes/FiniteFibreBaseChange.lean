/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.MorphismsOfSchemes.FiniteFibreLocus
import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
import SchemeTheory.PropertiesOfSchemes.Dimension

/-!
# Finiteness of fibres and base change

Let $f \colon X \to Y$ be a quasi-compact morphism locally of finite type and $f' \colon X' \to Y'$
its base change along $g \colon Y' \to Y$. The fibre of $f'$ over a point $y'$ is finite if and only
if the fibre of $f$ over $g(y')$ is, since both fibres have the same Krull dimension.

## Main results

* `AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_iff_topologicalKrullDimAt_fiber_eq_zero`
* `AlgebraicGeometry.Scheme.Hom.finite_preimage_singleton_iff_of_isPullback`
* `AlgebraicGeometry.Scheme.Hom.finiteFibreLocus_of_isPullback`: the points over which a closed
  subset has finite fibre, after a base change.

## References

* [Stacks, Tags 02FY, 02NG and 06LH]

## Tags

fibre, dimension, quasi-finite morphism
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : Scheme.{u}}

/-- A morphism locally of finite type is quasi-finite at a point if and only if the dimension of the
fibre at this point is zero ([Stacks, Tag 02NG]). -/
theorem quasiFiniteAt_iff_topologicalKrullDimAt_fiber_eq_zero (f : X ⟶ Y) [LocallyOfFiniteType f]
    (x : X) : f.QuasiFiniteAt x ↔ topologicalKrullDimAt ↥(f.fiber (f x)) (f.asFiber x) = 0 := by
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  have : IsLocallyNoetherian (f.fiber (f x)) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (f x))
  rw [quasiFiniteAt_iff_isOpen_singleton_asFiber,
    topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint]
  rfl

variable {f : X ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} {g : Y' ⟶ Y}

/-- The fibre of the base change of $f$ over a point $y'$ is finite if and only if the fibre of $f$
over the image of $y'$ is. -/
theorem finite_preimage_singleton_iff_of_isPullback (h : IsPullback g' f' f g)
    [LocallyOfFiniteType f] [QuasiCompact f] (y : Y') :
    (f' ⁻¹' {y}).Finite ↔ (f ⁻¹' {g y}).Finite := by
  have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback h ‹_›
  have : QuasiCompact f' := MorphismProperty.of_isPullback h ‹_›
  have key (x : X') : f'.QuasiFiniteAt x ↔ f.QuasiFiniteAt (g' x) := by
    rw [quasiFiniteAt_iff_topologicalKrullDimAt_fiber_eq_zero,
      quasiFiniteAt_iff_topologicalKrullDimAt_fiber_eq_zero,
      topologicalKrullDimAt_fiber_eq_of_isPullback h]
  rw [finite_preimage_singleton_iff_forall_quasiFiniteAt,
    finite_preimage_singleton_iff_forall_quasiFiniteAt]
  constructor
  · intro hx x hxy
    obtain ⟨x', rfl, hx'⟩ := Scheme.exists_preimage_of_isPullback h x y hxy
    exact (key x').1 (hx x' hx')
  · rintro hx x rfl
    exact (key x).2 (hx _ congr($(h.w) x))

/-- The fibre of the restriction of $f$ to a closed subscheme $Z$ of $X$ is the fibre of the subset
$Z$. -/
theorem finite_comp_preimage_singleton_iff {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ Y) (y : Y) : ((i ≫ f) ⁻¹' {y}).Finite ↔ y ∈ f.finiteFibreLocus (Set.range i) := by
  rw [mem_finiteFibreLocus, Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp,
    ← Set.finite_image_iff i.isClosedEmbedding.injective.injOn, Set.image_preimage_eq_inter_range,
    Set.inter_comm]

/-- Let $S$ be a closed subset of $X$. The points of $Y'$ over which the inverse image of $S$ in
$X'$ has finite fibre are the points over the points of $Y$ over which $S$ has finite fibre. -/
theorem finiteFibreLocus_of_isPullback (h : IsPullback g' f' f g) [LocallyOfFiniteType f]
    [QuasiCompact f] {S : Set X} (hS : IsClosed S) :
    f'.finiteFibreLocus (g' ⁻¹' S) = g ⁻¹' f.finiteFibreLocus S := by
  let i := (Scheme.IdealSheafData.vanishingIdeal ⟨S, hS⟩).subschemeι
  have hi : Set.range i = S := by simp [i]
  have h2 := (IsPullback.of_hasPullback g' i).flip.paste_vert h
  have hi' : Set.range (Limits.pullback.fst g' i) = g' ⁻¹' S := by
    rw [Scheme.Pullback.range_fst, hi]
  ext y
  rw [← hi', ← finite_comp_preimage_singleton_iff, finite_preimage_singleton_iff_of_isPullback h2,
    finite_comp_preimage_singleton_iff, hi]
  rfl

end AlgebraicGeometry.Scheme.Hom
