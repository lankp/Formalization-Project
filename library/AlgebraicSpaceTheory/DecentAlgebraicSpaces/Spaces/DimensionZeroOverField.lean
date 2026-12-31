/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DimensionZeroOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionQuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic

/-!
# Algebraic spaces of dimension zero over a field

Let `X` be an algebraic space locally of finite type over a scheme with at most one point, such as
the spectrum of a field.  Then `dim X ≤ 0` if and only if `X` is locally quasi-finite over the
base, and in this case `|X|` is discrete.

## Main results

* `AlgebraicGeometry.locallyQuasiFinite_iff_discreteTopology_of_subsingleton`: a scheme locally of
  finite type over a one-point scheme is locally quasi-finite if and only if it is discrete.
* `AlgebraicGeometry.topologicalKrullDimAt_fiber_asFiber_eq_of_subsingleton`: over a one-point
  scheme the local dimension of the fiber is that of the source.
* `AlgebraicGeometry.Space.zero_le_dimensionAtPoint`: the dimension at a point is not negative.
* `AlgebraicGeometry.Space.hasRelativeDimensionAt_zero_iff_dimensionAtPoint_eq_zero`: over a
  one-point scheme the relative dimension at a point is `0` if and only if the dimension is.
* `AlgebraicGeometry.Space.isLocallyQuasiFinite_iff_dimension_le_zero`,
  `AlgebraicGeometry.Space.discreteTopology_points_of_isLocallyQuasiFinite`: the statement above
  (Stacks 0ACA).

## References

* [Stacks Project, Tag 04N5](https://stacks.math.columbia.edu/tag/04N5)
* [Stacks Project, Tag 04N6](https://stacks.math.columbia.edu/tag/04N6)
* [Stacks Project, Tag 04NM](https://stacks.math.columbia.edu/tag/04NM)
* [Stacks Project, Tag 0ACA](https://stacks.math.columbia.edu/tag/0ACA)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The Krull dimension at a point of a subset that is the whole space. -/
private theorem topologicalKrullDimAt_subtype_of_eq_univ {T : Type*} [TopologicalSpace T]
    {s : Set T} (hs : s = Set.univ) (t : T) (ht : t ∈ s) :
    topologicalKrullDimAt s ⟨t, ht⟩ = topologicalKrullDimAt T t := by
  subst hs
  exact topologicalKrullDimAt_eq_of_homeomorph (Homeomorph.Set.univ T) ⟨t, ht⟩

/-- If `V` has at most one point, then the Krull dimension at `u` of the fiber of `h : U ⟶ V`
through `u` is that of `U`. -/
theorem topologicalKrullDimAt_fiber_asFiber_eq_of_subsingleton {U V : Scheme.{u}} (h : U ⟶ V)
    [Subsingleton V] (u : U) :
    topologicalKrullDimAt (h.fiber (h u)) (h.asFiber u) = topologicalKrullDimAt U u := by
  rw [topologicalKrullDimAt_fiber_asFiber_eq_preimage]
  exact topologicalKrullDimAt_subtype_of_eq_univ
    (Set.eq_univ_of_forall fun w ↦ Subsingleton.elim (h w) (h u)) u _

/-- Let `V` have at most one point and `h : U ⟶ V` be locally of finite type.  Then `h` is locally
quasi-finite if and only if `U` is discrete. -/
@[ega "II 6.1.7" "special case"]
theorem locallyQuasiFinite_iff_discreteTopology_of_subsingleton {U V : Scheme.{u}} (h : U ⟶ V)
    [Subsingleton V] [LocallyOfFiniteType h] :
    LocallyQuasiFinite h ↔ DiscreteTopology U := by
  rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
  constructor
  · intro hd
    rcases isEmpty_or_nonempty U with hU | hU
    · exact ⟨Subsingleton.elim _ _⟩
    obtain ⟨u⟩ := hU
    have heq : (h : U → V) ⁻¹' {h u} = Set.univ :=
      Set.eq_univ_of_forall fun w ↦ Subsingleton.elim (h w) (h u)
    have hdisc := isDiscrete_iff_discreteTopology.1 (hd (h u))
    rw [heq] at hdisc
    exact (Homeomorph.Set.univ U).symm.isEmbedding.discreteTopology
  · intro hd x
    rw [isDiscrete_iff_discreteTopology]
    infer_instance

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {k : BigFppfOver B S hS}

/-- A morphism `f` of represented algebraic spaces comes from a morphism of schemes. -/
private theorem yoneda_map_preimage_comp_id {U k : BigFppfOver B S hS}
    (f : yoneda.obj U ⟶ yoneda.obj k) :
    yoneda.map (yoneda.preimage f) ≫ 𝟙 (yoneda.obj k) = f := by
  rw [Category.comp_id, yoneda.map_preimage]

/-- The dimension of an algebraic space at a point is not negative. -/
theorem zero_le_dimensionAtPoint (hX : IsAlgebraicSpace B S hS X) (x : points B S hS X) :
    0 ≤ dimensionAtPoint B S hS X hX x := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS X hX x
  rw [dimensionAtPoint_eq_of_etale_chart B S hS X hX x U a ha p hp]
  exact topologicalKrullDimAt_nonneg _

/-- Let `k` be a scheme with at most one point and `g : X ⟶ k` a morphism from an algebraic
space.  The relative dimension of `g` at `x` is `0` if and only if the dimension of `X` at `x` is.
-/
theorem hasRelativeDimensionAt_zero_iff_dimensionAtPoint_eq_zero
    (hX : IsAlgebraicSpace B S hS X)
    (hk : Subsingleton ((BigFppfOver.toScheme B S hS).obj k)) (g : X ⟶ yoneda.obj k)
    (x : points B S hS X) :
    HasRelativeDimensionAt 0 B S hS g x ↔ dimensionAtPoint B S hS X hX x = 0 := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS X hX x
  have hcl : (pointsEquivScheme B S hS U).symm (schemePoint B S hS U p) =
      p.class B S hS (yoneda.obj U) :=
    (pointsEquivScheme B S hS U).symm_apply_eq.2 rfl
  have hx : x = pointsMap B S hS (yoneda.obj U) a
      ((pointsEquivScheme B S hS U).symm (schemePoint B S hS U p)) := by
    rw [hcl]
    exact hp.symm
  rw [dimensionAtPoint_eq_of_etale_chart B S hS X hX x U a ha p hp, hx,
    hasRelativeDimensionAt_pointsMap_iff B S hS 0 g U k a (𝟙 (yoneda.obj k))
      (yoneda.preimage (a ≫ g)) ha (presheaf_etale_id B S hS k)
      (yoneda_map_preimage_comp_id B S hS _) (schemePoint B S hS U p),
    topologicalKrullDimAt_fiber_asFiber_eq_of_subsingleton]
  exact Iff.rfl

/-- **Stacks 0ACA**, (4) and (5).  Let `k` be a scheme with at most one point and `g : X ⟶ k` a
morphism locally of finite type.  Then `g` is locally quasi-finite if and only if `dim X ≤ 0`; the
dimension of the empty space is `⊥`. -/
@[stacks 0ACA "(4) and (5)",
  ega "IV 4.1.2" "(ii), case Y = Spec(k)"]
theorem isLocallyQuasiFinite_iff_dimension_le_zero (hX : IsAlgebraicSpace B S hS X)
    (hk : Subsingleton ((BigFppfOver.toScheme B S hS).obj k)) (g : X ⟶ yoneda.obj k)
    (hg : IsLocallyOfFiniteType B S hS g) :
    IsLocallyQuasiFinite B S hS g ↔ dimension B S hS X hX ≤ 0 := by
  rw [isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero B S hS g hg, iSup_le_iff]
  refine forall_congr' fun x ↦ ?_
  rw [hasRelativeDimensionAt_zero_iff_dimensionAtPoint_eq_zero B S hS hX hk g x]
  exact ⟨le_of_eq, fun h ↦ le_antisymm h (zero_le_dimensionAtPoint B S hS hX x)⟩

/-- If a scheme `U` is discrete and `a : U ⟶ X` is étale, then the points of the image of `|a|` are
open in `|X|`. -/
theorem isOpen_singleton_pointsMap_of_discreteTopology {U : BigFppfOver B S hS}
    (a : yoneda.obj U ⟶ X)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    [DiscreteTopology ((BigFppfOver.toScheme B S hS).obj U)] (w : points B S hS (yoneda.obj U)) :
    IsOpen {pointsMap B S hS (yoneda.obj U) a w} := by
  have hw : IsOpen ({w} : Set (points B S hS (yoneda.obj U))) := by
    rw [isOpen_pointTopology_yoneda_iff_isOpen_image]
    exact isOpen_discrete _
  simpa using isOpenMap_pointsMap_of_presheafEtale B S hS a ha {w} hw

/-- **Stacks 0ACA**, (5) implies (2).  Let `k` be a scheme with at most one point.  If `g : X ⟶ k`
is locally quasi-finite, then `|X|` is discrete. -/
@[stacks 0ACA "(5) implies (2)"]
theorem discreteTopology_points_of_isLocallyQuasiFinite (hX : IsAlgebraicSpace B S hS X)
    (hk : Subsingleton ((BigFppfOver.toScheme B S hS).obj k)) (g : X ⟶ yoneda.obj k)
    (hqf : IsLocallyQuasiFinite B S hS g) :
    DiscreteTopology (points B S hS X) := by
  obtain ⟨U, a, hasurj, ha⟩ := hX.exists_atlas
  obtain ⟨hft, hlqf⟩ := hqf U k a (𝟙 (yoneda.obj k)) (yoneda.preimage (a ≫ g)) ha
    (presheaf_etale_id B S hS k) (yoneda_map_preimage_comp_id B S hS _)
  have : DiscreteTopology ((BigFppfOver.toScheme B S hS).obj U) :=
    (locallyQuasiFinite_iff_discreteTopology_of_subsingleton
      ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (a ≫ g)))).1 hlqf
  refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
  obtain ⟨w, rfl⟩ := isSurjective_of_presheafSurjective B S hS a hasurj x
  exact isOpen_singleton_pointsMap_of_discreteTopology B S hS a ha w

end Space

end AlgebraicGeometry

end
