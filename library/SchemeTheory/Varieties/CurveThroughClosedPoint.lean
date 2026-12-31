/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Varieties.Automorphisms.IntegralCurveReduction
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.IrreducibleComponentSubscheme.Basic

/-!
# Curves through a closed point of an irreducible closed subset

Let $X$ be a separated scheme of finite type over a field, $S$ an irreducible closed subset and
$x \in S$ a closed point of $X$ with $S \neq \{x\}$.  Then there is an integral closed subscheme of
dimension one which contains $x$ and is contained in $S$.

## Main results

* `AlgebraicGeometry.exists_isCurve_range_subset`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0A21.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An irreducible space with a closed point and another point has positive dimension. -/
theorem topologicalKrullDim_pos_of_isClosed_singleton {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] {x y : X} (hx : IsClosed ({x} : Set X)) (h : y ≠ x) :
    0 < topologicalKrullDim X := by
  refine Order.krullDim_pos_iff.2 ⟨⟨{x}, isIrreducible_singleton, hx⟩,
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩, ?_⟩
  refine lt_of_le_of_ne (Set.subset_univ _) fun e ↦ h ?_
  exact (congrArg (y ∈ ·) (congrArg SetLike.coe e)).mpr (Set.mem_univ y)

/-- **Curves through a closed point.**  Let $X$ be a separated Noetherian scheme locally of finite
type over a field, $S$ an irreducible closed subset and $x \in S$ a closed point of $X$ with
$S \neq \{x\}$.  Then there is a curve in $X$ which contains $x$ and is contained in $S$. -/
theorem exists_isCurve_range_subset {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) [IsSeparated p] [LocallyOfFiniteType p] {S : Set X}
    (hS : IsIrreducible S) (hSc : IsClosed S) {x : X} (hx : IsClosed ({x} : Set X)) (hxS : x ∈ S)
    (hne : S ≠ {x}) :
    ∃ (C : Scheme.{u}) (i : C ⟶ X), IsClosedImmersion i ∧ IsCurve k (i ≫ p) ∧
      x ∈ Set.range i ∧ Set.range i ⊆ S := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨S, hSc⟩ : Closeds X)
  have : IsIntegral I.subscheme :=
    DCAG.ComponentIntersection.isIntegral_subscheme_vanishingIdeal_of_isIrreducible ⟨S, hSc⟩ hS
  have : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  have : CompactSpace I.subscheme := I.subschemeι.isClosedEmbedding.compactSpace
  have : IsNoetherian I.subscheme := ⟨⟩
  have hr : Set.range I.subschemeι = S := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  obtain ⟨a, rfl⟩ : x ∈ Set.range I.subschemeι := hr ▸ hxS
  obtain ⟨_, hbS, hb⟩ := (Set.nontrivial_iff_exists_ne hxS).1
    ((Set.nontrivial_iff_ne_singleton hxS).2 hne)
  obtain ⟨b, rfl⟩ : _ ∈ Set.range I.subschemeι := hr ▸ hbS
  have ha : IsClosed ({a} : Set I.subscheme) := by
    rw [← I.subschemeι.isClosedEmbedding.injective.preimage_image {a}, Set.image_singleton]
    exact hx.preimage I.subschemeι.continuous
  obtain ⟨Z, hZ, hd, haZ⟩ := exists_integral_closed_curve (I.subschemeι ≫ p) a ha
    (topologicalKrullDim_pos_of_isClosed_singleton ha (y := b) fun e ↦ hb (congrArg _ e))
  let J := Scheme.IdealSheafData.vanishingIdeal Z
  obtain ⟨c, hc⟩ : a ∈ Set.range J.subschemeι :=
    (Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Z).symm ▸ haZ
  have : CompactSpace J.subscheme := J.subschemeι.isClosedEmbedding.compactSpace
  refine ⟨J.subscheme, J.subschemeι ≫ I.subschemeι, inferInstance, ?_, ⟨c, ?_⟩, ?_⟩
  · have : QuasiCompact ((J.subschemeι ≫ I.subschemeι) ≫ p) := inferInstance
    exact { toIsVariety := { }, topologicalKrullDim_eq_one := hd }
  · rw [Scheme.Hom.comp_apply, hc]
  · rintro _ ⟨d, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hr ▸ Set.mem_range_self _

end AlgebraicGeometry
