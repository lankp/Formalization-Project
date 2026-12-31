/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RelativeDimensionDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.OpenSubspacesOnCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FibreDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import SchemeTheory.MoreOnFlatness.ExtendingFromOpen.RelativeDimension

/-!
# Bounds of the relative dimension over a dense open subspace

## Main results

* `relativeDimensionLE_of_dense_open`: a flat morphism locally of finite type which has relative
  dimension at most `n` over a dense open subspace of its target has relative dimension at most `n`,
  if it is locally of finite presentation or the inclusion of the open subspace is quasi-compact.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0878
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
  (hY : IsAlgebraicSpace B S hS Y)

include hX hY

/-- The relative dimension at the image of a point of a chart is the local dimension of the fibre of
the morphism of charts at that point. -/
private theorem hasRelativeDimensionAt_pointOfEtaleChart_iff {f : X ⟶ Y}
    (d : ChartDiagram B S hS X Y f) (u : etaleChartScheme B S hS d.U) (e : ℕ∞) :
    HasRelativeDimensionAt e B S hS f (pointOfEtaleChart B S hS d.U u) ↔
      topologicalKrullDimAt (((BigFppfOver.toScheme B S hS).map d.g).fiber
        ((BigFppfOver.toScheme B S hS).map d.g u))
        (((BigFppfOver.toScheme B S hS).map d.g).asFiber u) = (e : WithBot ℕ∞) := by
  let c : EtaleChartAtPoint B S hS f (pointOfEtaleChart B S hS d.U u) :=
    { U := d.U.obj.left
      V := d.V.obj.left
      a := d.U.obj.hom
      b := d.V.obj.hom
      h := d.g
      a_etale := d.U.property
      b_etale := d.V.property
      comm := d.comm.symm
      representative := schemePointRepresentative B S hS d.U.obj.left u
      point := IsLocalRing.closedPoint _
      maps_to := congrArg (pointsMap B S hS _ d.U.obj.hom)
        ((pointsEquivScheme B S hS d.U.obj.left).symm_apply_eq.2
          (schemePointRepresentative_point B S hS _ u).symm).symm }
  have h : HasFiberDimensionAt e (MorphismOfGerms.ofSchemeHom
      ((BigFppfOver.toScheme B S hS).map c.h) (c.sourcePoint B S hS)) ↔
      topologicalKrullDimAt (((BigFppfOver.toScheme B S hS).map d.g).fiber
        ((BigFppfOver.toScheme B S hS).map d.g u))
        (((BigFppfOver.toScheme B S hS).map d.g).asFiber u) = (e : WithBot ℕ∞) := by
    rw [show c.sourcePoint B S hS = u from schemePointRepresentative_point B S hS _ u]
    exact hasFiberDimensionAt_ofSchemeHom_iff ((BigFppfOver.toScheme B S hS).map d.g) u e
  exact ⟨fun hd ↦ h.mp (hd c), fun hd ↦ (holdsOnEveryEtaleChartAtPoint_iff_some B S hS
    (@HasFiberDimensionAt.{u} e) (fiberDimensionAt_isEtaleLocalOnSourceAndTarget e) hX hY f _).mpr
      ⟨c, h.mpr hd⟩⟩

/-- If `f` has relative dimension at most `n` over the open subspace `V`, then the fibres of a
morphism of charts have local dimension at most `n` at each point over `V`. -/
private theorem exists_topologicalKrullDimAt_fiber_eq {f : X ⟶ Y}
    (hlft : IsLocallyOfFiniteType B S hS f) (V : Subfunctor Y) (hV : IsOpenSubspace B S hS V)
    {n : ℕ}
    (hdim : HasRelativeDimensionLE n B S hS (pullback.snd f V.ι)) (d : ChartDiagram B S hS X Y f)
    (u : etaleChartScheme B S hS d.U)
    (hu : (BigFppfOver.toScheme B S hS).map d.g u ∈ chartOpenOfOpenSubspace B S hS V hV d.V) :
    ∃ e : ℕ, e ≤ n ∧ topologicalKrullDimAt (((BigFppfOver.toScheme B S hS).map d.g).fiber
      ((BigFppfOver.toScheme B S hS).map d.g u))
        (((BigFppfOver.toScheme B S hS).map d.g).asFiber u) = (e : WithBot ℕ∞) := by
  obtain ⟨y, hy⟩ := (mem_chartOpenOfOpenSubspace_iff B S hS V hV _ _).mp hu
  rw [pointOfEtaleChart_map_g] at hy
  have sq := IsPullback.of_hasPullback f V.ι
  have hP := isAlgebraicSpace_pullback B S hS f V.ι hX hV.1 hY
  obtain ⟨x, hx, -⟩ := exists_point_of_isPullback B S hS
    (isPullback_homMk B S hS hX hV.1 hY hP sq) _ y hy.symm
  obtain ⟨e, he, hxe⟩ := hdim x
  exact ⟨e, he, (hasRelativeDimensionAt_pointOfEtaleChart_iff B S hS hX hY d u e).mp
    (hx ▸ (hasRelativeDimensionAt_iff_of_isPullback B S hS sq hX hV.1 hY hlft x e).2 hxe)⟩

/-- Under the hypotheses of `relativeDimensionLE_of_dense_open`, the morphisms of charts have
relative dimension at most `n`. -/
private theorem relativeDimensionLE_map_g {f : X ⟶ Y} (V : Subfunctor Y)
    (hV : IsOpenSubspace B S hS V) (hVdense : Dense (Set.range (pointsMap B S hS V.toFunctor V.ι)))
    (hlft : IsLocallyOfFiniteType B S hS f) (n : ℕ)
    (hdim : HasRelativeDimensionLE n B S hS (pullback.snd f V.ι))
    (hfin : IsLocallyOfFinitePresentation B S hS f ∨ IsQuasiCompact B S hS V.ι)
    (d : ChartDiagram B S hS X Y f) [Flat ((BigFppfOver.toScheme B S hS).map d.g)]
    [LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map d.g)] :
    RelativeDimensionLE ((BigFppfOver.toScheme B S hS).map d.g) n := by
  let φ := (BigFppfOver.toScheme B S hS).map d.g
  let W := chartOpenOfOpenSubspace B S hS V hV d.V
  refine AlgebraicGeometry.relativeDimensionLE_of_dense_open φ W
    (dense_chartOpenOfOpenSubspace B S hS V hV hVdense d.V) n (fun q ↦ ?_)
    (hfin.imp (fun h ↦ h _ _ _ _ _ d.U.property d.V.property d.comm.symm)
      fun h ↦ isRetrocompact_chartOpenOfOpenSubspace B S hS V hV h d.V)
  have hq : φ (pullback.fst φ W.ι q) = W.ι (pullback.snd φ W.ι q) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  obtain ⟨e, he, h⟩ := exists_topologicalKrullDimAt_fiber_eq B S hS hX hY hlft V hV hdim d
    (pullback.fst φ W.ι q) (hq ▸ (pullback.snd φ W.ι q).2)
  rw [relativeDimensionLEAt_iff, fiberDimensionAt_eq_of_open_square (pullback.fst φ W.ι) φ _ W.ι
    pullback.condition q]
  exact h.trans_le (WithBot.coe_le_coe.mpr (by exact_mod_cast he))

/-- Let `f : X ⟶ Y` be a flat morphism locally of finite type and `V ⊆ Y` a dense open subspace over
which `f` has relative dimension at most `n`.  If `f` is locally of finite presentation or the
inclusion of `V` is quasi-compact, then `f` has relative dimension at most `n`. -/
@[stacks 0878]
theorem relativeDimensionLE_of_dense_open (f : X ⟶ Y) (V : Subfunctor Y)
    (hV : IsOpenSubspace B S hS V) (hVdense : Dense (Set.range (pointsMap B S hS V.toFunctor V.ι)))
    (hflat : IsFlat B S hS f) (hlft : IsLocallyOfFiniteType B S hS f) (n : ℕ)
    (hdim : HasRelativeDimensionLE n B S hS (pullback.snd f V.ι))
    (hfin : IsLocallyOfFinitePresentation B S hS f ∨ IsQuasiCompact B S hS V.ι) :
    HasRelativeDimensionLE n B S hS f := by
  intro x
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hX hY f x
  let d : ChartDiagram B S hS X Y f :=
    ⟨⟨CostructuredArrow.mk c.a, c.a_etale⟩, ⟨CostructuredArrow.mk c.b, c.b_etale⟩, c.h, c.comm.symm⟩
  let u : etaleChartScheme B S hS d.U := schemePoint B S hS c.U c.representative
  have hu : pointOfEtaleChart B S hS d.U u = x :=
    (congrArg (pointsMap B S hS _ c.a)
      ((pointsEquivScheme B S hS c.U).symm_apply_eq.2 rfl)).trans c.maps_to
  have : Flat ((BigFppfOver.toScheme B S hS).map d.g) :=
    hflat _ _ _ _ _ c.a_etale c.b_etale c.comm
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map d.g) :=
    hlft _ _ _ _ _ c.a_etale c.b_etale c.comm
  have hle := (relativeDimensionLEAt_iff _ n u).mp
    (relativeDimensionLE_map_g B S hS hX hY V hV hVdense hlft n hdim hfin d u)
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp (topologicalKrullDimAt_ne_bot
    (((BigFppfOver.toScheme B S hS).map d.g).asFiber u))
  rw [← hb] at hle
  have hbn : b ≤ n := WithBot.coe_le_coe.mp hle
  obtain ⟨e, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hbn)
  exact ⟨e, by exact_mod_cast hbn,
    hu ▸ (hasRelativeDimensionAt_pointOfEtaleChart_iff B S hS hX hY d u e).mpr hb.symm⟩

end AlgebraicGeometry.Space
