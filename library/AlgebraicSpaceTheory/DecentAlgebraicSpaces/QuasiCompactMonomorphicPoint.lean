/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/QuasiCompactMonomorphicPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.MonomorphicFieldRepresentative
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactFieldRepresentative

/-!
# Finite chart fibres and quasi-compact monomorphic representatives

Let `x` be a point of an algebraic space `X`. The following are equivalent: for every étale chart
`U ⟶ X` by an affine scheme, `U` and `U ×_X U` have finite fibres over `x`; the point `x` is
represented by a quasi-compact monomorphism from the spectrum of a field.

## Main results

In the namespace `AlgebraicGeometry.Space`:

* `hasFiniteChartAndRelationFibersAt_iff_hasQuasiCompactMonomorphicFieldRepresentative`: the
  equivalence at a point
* `isDecentSpace_iff_hasFiniteChartAndRelationFibersAtEveryPoint`: an algebraic space is decent if
  and only if its affine étale charts and their relations have finite fibres

## References

* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Condition (1) implies condition (4) -/

/-- Let `Spec k ⟶ X` be a monomorphism and `V ⟶ X` a chart with finite fibre over its point. A
scheme that represents `V ×_X Spec k` has finitely many points. -/
theorem finite_toScheme_of_isPullback_fieldMorphism
    (p : FieldValuedPoint B S hS X) (hmono : Mono (fieldMorphism B S hS X p))
    {V W : BigFppfOver B S hS} (ψ : yoneda.obj V ⟶ X)
    (hfib : (pointsMap B S hS (yoneda.obj V) ψ ⁻¹' {p.class B S hS X}).Finite)
    (a : W ⟶ V) (g : W ⟶ p.siteObject)
    (sq : IsPullback (yoneda.map a) (yoneda.map g) ψ (fieldMorphism B S hS X p)) :
    Finite ((BigFppfOver.toScheme B S hS).obj W) := by
  have _ : Mono (yoneda.map a) := sq.mono_fst_of_mono hmono
  have hinj : Function.Injective (pointsMap B S hS (yoneda.obj W) (yoneda.map a)) :=
    pointsMap_injective_of_mono B S hS _
  have _ : Finite (points B S hS (yoneda.obj W)) :=
    Set.finite_univ_iff.1 ((hfib.preimage hinj.injOn).subset fun w _ ↦
      (pointsMap_apply_comm B S hS sq.w w).trans (FieldValuedPoint.pointsMap_eq_class B S hS p _))
  exact Finite.of_equiv _ (pointsEquivScheme B S hS W)

/-- Let `Spec k ⟶ X` be a monomorphism and `V ⟶ X` an étale chart with finite fibre over its point.
A scheme that represents `V ×_X Spec k` is finite over `Spec k`. -/
private theorem isFinite_toScheme_map_of_isPullback_fieldMorphism
    (p : FieldValuedPoint B S hS X) (hmono : Mono (fieldMorphism B S hS X p))
    {V W : BigFppfOver B S hS} (ψ : yoneda.obj V ⟶ X)
    (hψ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) ψ)
    (hfib : (pointsMap B S hS (yoneda.obj V) ψ ⁻¹' {p.class B S hS X}).Finite)
    (a : W ⟶ V) (g : W ⟶ p.siteObject)
    (sq : IsPullback (yoneda.map a) (yoneda.map g) ψ (fieldMorphism B S hS X p)) :
    _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map g) := by
  have _ : Finite ((BigFppfOver.toScheme B S hS).obj W) :=
    finite_toScheme_of_isPullback_fieldMorphism B S hS X p hmono ψ hfib a g sq
  have hetale : Etale ((BigFppfOver.toScheme B S hS).map g) :=
    hψ.property (fieldMorphism B S hS X p) (yoneda.map a) g sq
  have _ : QuasiCompact ((BigFppfOver.toScheme B S hS).map g) := by
    rw [quasiCompact_iff_forall_isAffineOpen]
    exact fun _ _ ↦ (Set.toFinite _).isCompact
  obtain ⟨hft, hur⟩ :=
    (etale_iff_unramified_over_field p.carrier
      ((BigFppfOver.toScheme B S hS).map g)).mp hetale
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj W) :=
    isAffine_of_unramified_quasiCompact p.carrier ((BigFppfOver.toScheme B S hS).map g)
  exact isFinite_of_isAffine_of_etale_over_field p.carrier
    ((BigFppfOver.toScheme B S hS).map g)

/-- A monomorphism from the spectrum of a field to an algebraic space is quasi-compact if every
étale chart by an affine scheme has a finite fibre over its point. -/
private theorem isQuasiCompact_fieldMorphism_of_finite_chart_fibres
    (hX : IsAlgebraicSpace B S hS X) (p : FieldValuedPoint B S hS X)
    (hmono : Mono (fieldMorphism B S hS X p))
    (hfib : ∀ V : BigFppfOver B S hS, IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∀ ψ : yoneda.obj V ⟶ X, (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) ψ →
        (pointsMap B S hS (yoneda.obj V) ψ ⁻¹' {p.class B S hS X}).Finite) :
    IsQuasiCompact B S hS (fieldMorphism B S hS X p) :=
  isQuasiCompact_fieldMorphism_of_isFinite_pullback B S hS hX p
    fun V hV ψ hψ {_W} a g sq ↦ isFinite_toScheme_map_of_isPullback_fieldMorphism B S hS X p
      hmono ψ hψ (hfib V hV ψ hψ) a g sq

/-- If every étale chart `U` of an algebraic space `X` by an affine scheme and `U ×_X U` have finite
fibres over `x`, then `x` is represented by a quasi-compact monomorphism from the spectrum of a
field: in [Stacks, Tag 03JV], (1) implies (4). -/
theorem hasQuasiCompactMonomorphicFieldRepresentative_of_hasFiniteChartAndRelationFibersAt
    (hX : IsAlgebraicSpace B S hS X) (x : points B S hS X)
    (h : HasFiniteChartAndRelationFibersAt B S hS X x) :
    HasQuasiCompactMonomorphicFieldRepresentative B S hS X x := by
  obtain ⟨U, φ, a, hUaff, hφ, hax⟩ := exists_affine_etale_chart_of_point B S hS X hX x
  obtain ⟨hfinU, hfinR⟩ := h U hUaff φ hφ
  have hrel : HasFiniteRelationFiberAt B S hS X x := by
    refine ⟨U, φ, a, a, (isEtale_iff_presheaf_of_yoneda B S hS φ).2 hφ, hax, hax, ?_⟩
    refine hfinR.subset fun r hr ↦ ?_
    rw [Set.mem_preimage, pointsMap_comp_apply, hr.1, hax, Set.mem_singleton_iff]
  obtain ⟨p, hpx, hmono⟩ :=
    hasMonomorphicFieldRepresentative_of_hasEtaleQuasiCompactFieldRepresentative B S hS hX x
      ((hasFiniteRelationFiberAtEveryEtaleChart_iff_hasEtaleQuasiCompactFieldRepresentative
        B S hS X hX x).mp
        (hasFiniteRelationFiberAtEveryEtaleChart_of_hasFiniteRelationFiberAt B S hS X hX x hrel))
  refine ⟨p, hpx, hmono, isQuasiCompact_fieldMorphism_of_finite_chart_fibres B S hS X hX p hmono
    fun V hV ψ hψ ↦ ?_⟩
  rw [hpx]
  exact (h V hV ψ hψ).1

/-! ### Condition (4) implies condition (1) -/

/-- If a point `x` of an algebraic space `X` is represented by a quasi-compact monomorphism from the
spectrum of a field, then every étale chart `U` by an affine scheme and `U ×_X U` have finite fibres
over `x`: in [Stacks, Tag 03JV], (4) implies (1). -/
theorem hasFiniteChartAndRelationFibersAt_of_hasQuasiCompactMonomorphicFieldRepresentative
    (hX : IsAlgebraicSpace B S hS X) (x : points B S hS X)
    (h : HasQuasiCompactMonomorphicFieldRepresentative B S hS X x) :
    HasFiniteChartAndRelationFibersAt B S hS X x := by
  obtain ⟨p, hpx, hmono, hqc⟩ := h
  have hevery : HasFiniteRelationFiberAtEveryEtaleChart B S hS X x :=
    hasFiniteRelationFiberAtEveryEtaleChart_of_hasMonomorphicFieldRepresentative B S hS X hX x
      ⟨p, hpx, hmono⟩
  intro U hU φ hφ
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
  have hfinU : (pointsMap B S hS (yoneda.obj U) φ ⁻¹' {x}).Finite := by
    rw [← hpx]
    exact finite_fibre_pointsMap_of_isQuasiCompact_fieldMorphism B S hS p hqc inferInstance φ hφ
  refine ⟨hfinU, ?_⟩
  have hetale : IsEtale B S hS φ := (isEtale_iff_presheaf_of_yoneda B S hS φ).2 hφ
  exact (hfinU.biUnion fun c hc ↦ hfinU.biUnion fun d hd ↦ hevery U φ c d hetale hc hd).subset
    fun r hr ↦ Set.mem_biUnion ((pointsMap_comp_apply B S hS _ _ r).symm.trans hr)
      (Set.mem_biUnion
        ((pointsMap_apply_comm B S hS pullback.condition r).symm.trans
          ((pointsMap_comp_apply B S hS _ _ r).symm.trans hr)) ⟨rfl, rfl⟩)

/-! ### The equivalence -/

/-- Let `x` be a point of an algebraic space `X`. Every étale chart `U` by an affine scheme and
`U ×_X U` have finite fibres over `x` if and only if `x` is represented by a quasi-compact
monomorphism from the spectrum of a field ([Stacks, Tag 03JV (1), (4)]). -/
@[stacks 03JV "conditions (1) and (4)"]
theorem hasFiniteChartAndRelationFibersAt_iff_hasQuasiCompactMonomorphicFieldRepresentative
    (hX : IsAlgebraicSpace B S hS X) (x : points B S hS X) :
    HasFiniteChartAndRelationFibersAt B S hS X x ↔
      HasQuasiCompactMonomorphicFieldRepresentative B S hS X x :=
  ⟨hasQuasiCompactMonomorphicFieldRepresentative_of_hasFiniteChartAndRelationFibersAt
      B S hS X hX x,
    hasFiniteChartAndRelationFibersAt_of_hasQuasiCompactMonomorphicFieldRepresentative
      B S hS X hX x⟩

/-- An algebraic space `X` is decent if and only if every étale chart `U` by an affine scheme and
`U ×_X U` have finite fibres over the points of `X`. -/
theorem isDecentSpace_iff_hasFiniteChartAndRelationFibersAtEveryPoint
    (hX : IsAlgebraicSpace B S hS X) :
    IsDecentSpace B S hS X ↔ HasFiniteChartAndRelationFibersAtEveryPoint B S hS X :=
  forall_congr' fun x ↦
    (hasFiniteChartAndRelationFibersAt_iff_hasQuasiCompactMonomorphicFieldRepresentative
      B S hS X hX x).symm

end AlgebraicGeometry.Space

end
