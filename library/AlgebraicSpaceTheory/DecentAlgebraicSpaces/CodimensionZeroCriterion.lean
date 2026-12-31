/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/CodimensionZeroCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleSourceDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionEtaleInvariance

/-!
# Points of codimension zero of a decent algebraic space

Let `X` be a decent algebraic space over a scheme and `x` a point of `|X|`. Then `x` is a generic
point of an irreducible component of `|X|` if and only if the local ring of `X` at `x` has dimension
zero. This can be tested at one point, or at every point, above `x` of an algebraic space étale over
`X`.

## Main results

* `AlgebraicGeometry.Space.mem_genericPoints_iff_localRingDimension_eq_zero`: the two conditions are
  equivalent
* `AlgebraicGeometry.Space.mem_genericPoints_tfae`: the equivalence with the conditions on étale
  morphisms

## Implementation notes

Conditions (4) and (5) of the source are the same by definition: `x` has codimension `0` if the
dimension of the local ring at `x`, `localRingDimension B S hS x`, is `0`.

## References

* [Stacks Project, Tag 04NA](https://stacks.math.columbia.edu/tag/04NA)
* [Stacks Project, Tag 0ABV](https://stacks.math.columbia.edu/tag/0ABV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Generizations of a point of codimension zero -/

/-- The bijection between the points of `h_U` and the points of the scheme `U` preserves and
reflects specialization. -/
private theorem pointsToScheme_specializes_iff (U : BigFppfOver B S hS)
    (u' u : points B S hS (yoneda.obj U)) :
    pointsToScheme B S hS U u' ⤳ pointsToScheme B S hS U u ↔ u' ⤳ u := by
  simp only [← schemePointsHomeomorph_apply]
  exact (schemePointsHomeomorph B S hS U).isInducing.specializes_iff

/-- A point of a decent algebraic space whose local ring has dimension zero has no generization
except itself. -/
theorem eq_of_specializes_of_localRingDimension_eq_zero (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) {x : points B S hS X}
    (hx : localRingDimension B S hS x = 0) (x' : points B S hS X) (hs : x' ⤳ x) : x' = x := by
  obtain ⟨U, φ, u, hUaff, hφ, hux⟩ := exists_affine_etale_chart_of_point B S hS X hX x
  have hetale : IsEtale B S hS φ := (isEtale_iff_presheaf_of_yoneda B S hS φ).2 hφ
  have hchart : ChartPoint B S hS U φ (pointsToScheme B S hS U u) x :=
    hux ▸ chartPoint_pointsToScheme B S hS U φ u
  have hgen : pointsToScheme B S hS U u ∈
      genericPoints ((BigFppfOver.toScheme B S hS).obj U) :=
    (localRingDimension_eq_zero_iff_all_etale_genericPoints B S hS hX x).mp hx U φ _ hetale
      hchart
  obtain ⟨u', hu'u, hu'⟩ := exists_specializes_pointsMap_eq_of_isEtale B S hS hs
    (fun V hV ψ hψ ↦ hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec x' V hV ψ hψ)
    U φ hφ u hux
  have hu'eq : u' = u :=
    (schemePointsHomeomorph B S hS U).injective
      (forall_specializes_eq_of_mem_genericPoints hgen _
        ((pointsToScheme_specializes_iff B S hS U u' u).2 hu'u))
  rw [← hu', hu'eq, hux]

/-! ### Generic points and points of codimension zero -/

/-- The local ring of a decent algebraic space at a generic point of an irreducible component has
dimension zero: (1) implies (4) in [Stacks, Tag 0ABV]. -/
theorem localRingDimension_eq_zero_of_mem_genericPoints (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) {x : points B S hS X}
    (hx : x ∈ genericPoints (points B S hS X)) : localRingDimension B S hS x = 0 := by
  have := t0Space_points_of_isDecentSpace B S hS hX hdec
  obtain ⟨U, φ, u, hUaff, hφ, hux⟩ := exists_affine_etale_chart_of_point B S hS X hX x
  have hetale : IsEtale B S hS φ := (isEtale_iff_presheaf_of_yoneda B S hS φ).2 hφ
  refine (localRingDimension_eq_zero_iff_exists_etale_genericPoint B S hS hX x).mpr
    ⟨U, φ, pointsToScheme B S hS U u, hetale, hux ▸ chartPoint_pointsToScheme B S hS U φ u,
      mem_genericPoints_of_forall_specializes_eq fun w hw ↦ ?_⟩
  obtain ⟨u', rfl⟩ : ∃ u', pointsToScheme B S hS U u' = w :=
    ⟨(schemePointsHomeomorph B S hS U).symm w,
      (schemePointsHomeomorph B S hS U).apply_symm_apply w⟩
  have hu'u := (pointsToScheme_specializes_iff B S hS U u' u).1 hw
  have himg : pointsMap B S hS (yoneda.obj U) φ u = pointsMap B S hS (yoneda.obj U) φ u' := by
    have hspec : pointsMap B S hS (yoneda.obj U) φ u' ⤳ x := by
      simpa [hux] using hu'u.map (continuous_pointsMap B S hS φ)
    rw [hux, forall_specializes_eq_of_mem_genericPoints hx _ hspec]
  rw [eq_of_specializes_of_pointsMap_eq_of_hasFiniteChartFibers B S hS hX
    (hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec) U φ hφ u u' himg hu'u]

/-- A point of a decent algebraic space whose local ring has dimension zero is a generic point of an
irreducible component: (4) implies (1) in [Stacks, Tag 0ABV]. -/
theorem mem_genericPoints_of_localRingDimension_eq_zero (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) {x : points B S hS X}
    (hx : localRingDimension B S hS x = 0) : x ∈ genericPoints (points B S hS X) := by
  have := t0Space_points_of_isDecentSpace B S hS hX hdec
  have := quasiSober_points_of_isDecentSpace B S hS hX hdec
  exact mem_genericPoints_of_forall_specializes_eq
    (eq_of_specializes_of_localRingDimension_eq_zero B S hS hX hdec hx)

/-! ### Étale morphisms -/

/-- For a point `x` of a decent algebraic space `X` the following are equivalent:

1. `x` is a generic point of an irreducible component of `|X|`;
2. for every étale morphism `Y ⟶ X` of algebraic spaces, every point of `Y` above `x` is a generic
   point of an irreducible component of `|Y|`;
3. for some étale morphism `Y ⟶ X`, some point of `Y` above `x` is a generic point of an irreducible
   component of `|Y|`;
4. the local ring of `X` at `x` has dimension zero. -/
@[stacks 0ABV]
theorem mem_genericPoints_tfae (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) (x : points B S hS X) :
    List.TFAE
      [ x ∈ genericPoints (points B S hS X),
        ∀ (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u), IsAlgebraicSpace B S hS Y → ∀ f : Y ⟶ X,
          IsEtale B S hS f → ∀ y : points B S hS Y, pointsMap B S hS Y f y = x →
            y ∈ genericPoints (points B S hS Y),
        ∃ (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (_ : IsAlgebraicSpace B S hS Y) (f : Y ⟶ X)
          (y : points B S hS Y), IsEtale B S hS f ∧ pointsMap B S hS Y f y = x ∧
            y ∈ genericPoints (points B S hS Y),
        localRingDimension B S hS x = 0 ] := by
  have hid : IsEtale B S hS (𝟙 X) := isEtale_of_isIso B S hS (𝟙 X)
  have hmapid : pointsMap B S hS X (𝟙 X) x = x := congrFun (pointsMap_id B S hS X) x
  tfae_have 1 → 4 := localRingDimension_eq_zero_of_mem_genericPoints B S hS hX hdec
  tfae_have 4 → 2 := by
    intro hx Y hY f hf y hy
    have hYdec : IsDecentSpace B S hS Y := isDecentSpace_of_isEtale B S hS f hY hX hf hdec
    refine mem_genericPoints_of_localRingDimension_eq_zero B S hS hY hYdec ?_
    rw [← localRingDimension_pointsMap_of_etale B S hS hY hX f hf y, hy]
    exact hx
  tfae_have 2 → 3 := fun h ↦ ⟨X, hX, 𝟙 X, x, hid, hmapid, h X hX (𝟙 X) hid x hmapid⟩
  tfae_have 3 → 1 := by
    rintro ⟨Y, hY, f, y, hf, hy, hygen⟩
    have hYdec : IsDecentSpace B S hS Y := isDecentSpace_of_isEtale B S hS f hY hX hf hdec
    refine mem_genericPoints_of_localRingDimension_eq_zero B S hS hX hdec ?_
    rw [← hy, localRingDimension_pointsMap_of_etale B S hS hY hX f hf y]
    exact localRingDimension_eq_zero_of_mem_genericPoints B S hS hY hYdec hygen
  tfae_finish

/-- A point of a decent algebraic space is a generic point of an irreducible component if and only
if its local ring has dimension zero. -/
theorem mem_genericPoints_iff_localRingDimension_eq_zero (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) (x : points B S hS X) :
    x ∈ genericPoints (points B S hS X) ↔ localRingDimension B S hS x = 0 :=
  ⟨localRingDimension_eq_zero_of_mem_genericPoints B S hS hX hdec,
    mem_genericPoints_of_localRingDimension_eq_zero B S hS hX hdec⟩

end AlgebraicGeometry.Space

end
