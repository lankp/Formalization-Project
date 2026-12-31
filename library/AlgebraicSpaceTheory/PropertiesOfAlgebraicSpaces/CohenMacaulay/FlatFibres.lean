/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RepresentedFibreScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.ClosedPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import SchemeTheory.PropertiesOfSchemes.FlatFibres

/-!
# Dimension and Cohen–Macaulayness along a flat morphism of algebraic spaces

Let $f \colon Y \to X$ be a flat morphism, locally of finite type, of locally Noetherian algebraic
spaces and $V \to X$ a surjective étale morphism from a scheme.  Then $\dim Y$ is the supremum of
$\dim \mathcal{O}_{V,v} + \dim(Y \times_X \operatorname{Spec} \kappa(v))$ over the points $v$ of
$V$, and $Y$ is Cohen–Macaulay if and only if $\mathcal{O}_{V,v}$ and
$Y \times_X \operatorname{Spec} \kappa(v)$ are Cohen–Macaulay for every $v$ for which the latter is
not empty.

## Main definitions

* `DCAG.AlgebraicSpace.chartPointRepresentative`: the morphism
  $\operatorname{Spec} \kappa(v) \to V \to X$.

## Main results

* `DCAG.AlgebraicSpace.isCohenMacaulay_iff_forall_stalk`: Cohen–Macaulayness on a chart.
* `DCAG.AlgebraicSpace.dimension_eq_iSup_add_dimension_fibre`: the dimension.
* `DCAG.AlgebraicSpace.isCohenMacaulay_iff_forall_fibre`: Cohen–Macaulayness.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 1.4 (4), (5), proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A locally Noetherian algebraic space is Cohen–Macaulay if and only if the local rings of an
étale chart covering it are. -/
theorem isCohenMacaulay_iff_forall_stalk {X : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ X.1}
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    (hs : Function.Surjective (pointsMap B S hS _ a)) :
    IsCohenMacaulay X ↔ ∀ u : (BigFppfOver.toScheme B S hS).obj U, Module.IsMaximalCohenMacaulay
      (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)
      (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) := by
  refine ⟨fun h u ↦ (isCohenMacaulayAt_iff_of_chartPoint hN ha (chartPoint_iff.2 rfl)).1 (h _),
    fun h x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hs x
  exact (isCohenMacaulayAt_iff_of_chartPoint hN ha (chartPoint_pointsToScheme B S hS U a y)).2 (h _)

/-- For a morphism `b : V ⟶ X` from a scheme and a point `v` of `V`, the morphism
$\operatorname{Spec} \kappa(v) \to V \to X$. -/
noncomputable def chartPointRepresentative {X : AlgebraicSpaces B S hS} {V : BigFppfOver B S hS}
    (b : yoneda.obj V ⟶ X.1) (v : (BigFppfOver.toScheme B S hS).obj V) : Representative X :=
  (schemePointRepresentative B S hS V v).map B S hS _ b

/-- `chartPointRepresentative b v` factors through `b`. -/
theorem chartPointRepresentative_hom_hom {X : AlgebraicSpaces B S hS} {V : BigFppfOver B S hS}
    (b : yoneda.obj V ⟶ X.1) (v : (BigFppfOver.toScheme B S hS).obj V) :
    (chartPointRepresentative b v).hom.hom =
      yoneda.map (schemePointRepresentative B S hS V v).siteHom ≫ b :=
  yonedaEquiv.injective (by
    simp only [Representative.hom, ObjectProperty.homMk_hom, Equiv.apply_symm_apply]
    rfl)

section Chart

variable {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X} {V : BigFppfOver B S hS}
  {b : yoneda.obj V ⟶ X.1}

/-- Let $V \to X$ be a morphism from a scheme, $p \colon U \to Y \times_X V$ a surjective étale
morphism from a scheme and $h \colon U \to V$ its composite with the projection.  Then the fibre
$U_v$ of `h` over a point `v` of `V` is an étale chart covering $Y \times_X \operatorname{Spec}
\kappa(v)$. -/
private lemma exists_fibre_chart (f : Y ⟶ X) {U : BigFppfOver B S hS}
    (p : yoneda.obj U ⟶ (pullback f (ObjectProperty.homMk b : yonedaSpace B S hS V ⟶ X)).1)
    (hp : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) p)
    (hps' : Function.Surjective (pointsMap B S hS _ p)) (h : U ⟶ V)
    (hh : yoneda.map h =
      p ≫ (pullback.snd f (ObjectProperty.homMk b : yonedaSpace B S hS V ⟶ X)).hom)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    ∃ (W : BigFppfOver B S hS)
      (c : yoneda.obj W ⟶ (pullback f (chartPointRepresentative b v).hom).1),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) c ∧
      Function.Surjective (pointsMap B S hS _ c) ∧
      Nonempty ((BigFppfOver.toScheme B S hS).obj W ≅
        ((BigFppfOver.toScheme B S hS).map h).fiber v) := by
  have hst := MorphismProperty.relative_isStableUnderBaseChange (MorphismProperty.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) (F := yoneda)
  let b' : yonedaSpace B S hS V ⟶ X := ObjectProperty.homMk b
  have sqP : IsPullback (pullback.fst f b').hom (pullback.snd f b').hom f.hom b :=
    (IsPullback.of_hasPullback f b').map (ObjectProperty.ι _)
  let r := chartPointRepresentative b v
  let q := (schemePointRepresentative B S hS V v).siteHom
  have sqF : IsPullback (pullback.fst f r.hom).hom (pullback.snd f r.hom).hom f.hom
      (yoneda.map q ≫ b) :=
    chartPointRepresentative_hom_hom b v ▸
      (IsPullback.of_hasPullback f r.hom).map (ObjectProperty.ι _)
  let l : (pullback f r.hom).1 ⟶ (pullback f b').1 := sqP.lift (pullback.fst f r.hom).hom
    ((pullback.snd f r.hom).hom ≫ yoneda.map q) (by rw [Category.assoc, sqF.w])
  have sqR : IsPullback l (pullback.snd f r.hom).hom (pullback.snd f b').hom (yoneda.map q) :=
    .of_right (by rw [sqP.lift_fst]; exact sqF) (sqP.lift_snd _ _ _) sqP
  have sqW := isPullback_yoneda_fibreAtFieldValuedPoint B S hS h
    (schemePointRepresentative B S hS V v)
  rw [fieldMorphism_yoneda] at sqW
  let c := sqR.lift (yoneda.map (pullback.fst h q) ≫ p) (yoneda.map (pullback.snd h q))
    (by rw [Category.assoc, ← hh]; exact sqW.w)
  have sqL : IsPullback (yoneda.map (pullback.fst h q)) c p l :=
    (IsPullback.of_right (by rw [sqR.lift_snd, ← hh]; exact sqW.flip) (sqR.lift_fst _ _ _)
      sqR.flip).flip
  refine ⟨pullback h q, c, hst.of_isPullback sqL hp, fun y ↦ ?_,
    ⟨(isPullback_toScheme_fibre_schemePointRepresentative B S hS h v).isoPullback⟩⟩
  obtain ⟨u, hu⟩ := hps' (pointsMap B S hS _ l y)
  obtain ⟨w, -, hw⟩ := exists_points_of_isPullback B S hS sqL u y hu
  exact ⟨w, hw⟩

/-- **Charts of the fibres.**  For a morphism $f \colon Y \to X$ and a surjective étale morphism $b
\colon V \to X$ from a scheme there are a surjective étale morphism $U \to Y$ from a scheme and $h
\colon U \to V$ over `f` such that, for every point `v` of `V`, the fibre $U_v$ of `h` is an étale
chart covering the fibre $Y \times_X \operatorname{Spec} \kappa(v)$.

`U` is a chart of $Y \times_X V$. -/
theorem exists_chart_and_forall_fibre_chart (f : Y ⟶ X)
    (hb : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) b)
    (hbs : Function.Surjective (pointsMap B S hS _ b)) :
    ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ Y.1) (h : U ⟶ V),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a ∧
      Function.Surjective (pointsMap B S hS _ a) ∧ a ≫ f.hom = yoneda.map h ≫ b ∧
      ∀ v : (BigFppfOver.toScheme B S hS).obj V, ∃ (W : BigFppfOver B S hS)
        (c : yoneda.obj W ⟶ (pullback f (chartPointRepresentative b v).hom).1),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
            (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) c ∧
        Function.Surjective (pointsMap B S hS _ c) ∧
        Nonempty ((BigFppfOver.toScheme B S hS).obj W ≅
          ((BigFppfOver.toScheme B S hS).map h).fiber v) := by
  have hst := MorphismProperty.relative_isStableUnderBaseChange (MorphismProperty.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) (F := yoneda)
  let b' : yonedaSpace B S hS V ⟶ X := ObjectProperty.homMk b
  let P := pullback f b'
  have sqP : IsPullback (pullback.fst f b').hom (pullback.snd f b').hom f.hom b :=
    (IsPullback.of_hasPullback f b').map (ObjectProperty.ι _)
  obtain ⟨U, p, hps, hp⟩ := P.2.exists_atlas
  have hps' := (presheafSurjective_iff_isSurjective_yoneda B S hS P.1 P.2 U p).1 hps
  let h : U ⟶ V := yoneda.preimage (p ≫ (pullback.snd f b').hom)
  have hh : yoneda.map h = p ≫ (pullback.snd f b').hom := yoneda.map_preimage _
  refine ⟨U, p ≫ (pullback.fst f b').hom, h, ?_, ?_, ?_, fun v ↦ ?_⟩
  · exact MorphismProperty.comp_mem _ _ _ hp (hst.of_isPullback sqP.flip hb)
  · intro y
    obtain ⟨z, hz⟩ := hbs (pointsMap B S hS _ f.hom y)
    obtain ⟨w, hw, -⟩ := exists_points_of_isPullback B S hS sqP y z hz.symm
    obtain ⟨u, rfl⟩ := hps' w
    exact ⟨u, by rw [pointsMap_comp_apply, hw]⟩
  · rw [hh, Category.assoc, Category.assoc, sqP.w]
  · exact exists_fibre_chart f p hp hps' h hh v

/-- A chart of a flat morphism is flat. -/
theorem flat_map_of_isFlatHom (hf : IsFlatHom f) {U : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ Y.1} {h : U ⟶ V}
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    (hb : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) b)
    (hc : a ≫ f.hom = yoneda.map h ≫ b) : Flat ((BigFppfOver.toScheme B S hS).map h) :=
  hf U V a b h ha hb hc.symm

variable (hf : IsFlatHom f)
  (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
  (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
  (hb : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) b)
  (hbs : Function.Surjective (pointsMap B S hS _ b))

include hf hX hY hb hbs in
/-- **The dimension of the source of a flat morphism** ([Lan26k, Corollary 1.4 (4), proof]).  For a
flat morphism $f \colon Y \to X$ of locally Noetherian algebraic spaces and a surjective étale
morphism $V \to X$ from a scheme, $\dim Y$ is the supremum of
$\dim \mathcal{O}_{V,v} + \dim(Y \times_X \operatorname{Spec} \kappa(v))$ over the points `v` of
`V`; an empty fibre has dimension $-\infty$ and does not contribute. -/
theorem dimension_eq_iSup_add_dimension_fibre :
    dimension B S hS Y.1 Y.2 = ⨆ v : (BigFppfOver.toScheme B S hS).obj V,
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) +
        dimension B S hS (pullback f (chartPointRepresentative b v).hom).1
          (pullback f (chartPointRepresentative b v).hom).2 := by
  obtain ⟨U, a, h, ha, hs, hc, hv⟩ := exists_chart_and_forall_fibre_chart f hb hbs
  have : Flat ((BigFppfOver.toScheme B S hS).map h) := flat_map_of_isFlatHom hf ha hb hc
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) Y.2).1
      hY U a ha
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj V) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) X.2).1
      hX V b hb
  rw [← topologicalKrullDim_eq_dimension_of_surjective ha hs,
    topologicalKrullDim_eq_iSup_add_topologicalKrullDim_fiber_of_flat
      ((BigFppfOver.toScheme B S hS).map h)]
  refine iSup_congr fun v ↦ ?_
  obtain ⟨W, c, hc, hcs, ⟨e⟩⟩ := hv v
  rw [← topologicalKrullDim_eq_dimension_of_surjective hc hcs]
  exact congrArg _ (IsHomeomorph.topologicalKrullDim_eq _
    (Scheme.homeoOfIso e).isHomeomorph).symm

include hf hY hb hbs in
/-- **Cohen–Macaulayness of the source of a flat morphism** ([Lan26k, Corollary 1.4 (5), proof]).
For a flat morphism $f \colon Y \to X$, with `Y` and its fibres locally Noetherian, and a surjective
étale morphism $V \to X$ from a scheme, `Y` is Cohen–Macaulay if and only if $\mathcal{O}_{V,v}$
and $Y \times_X \operatorname{Spec} \kappa(v)$ are Cohen–Macaulay for every point `v` of `V` for
which the latter is not empty. -/
theorem isCohenMacaulay_iff_forall_fibre
    (hF : ∀ s : Representative X, HasEtaleLocalProperty B S hS (pullback f s.hom).1
      (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :
    IsCohenMacaulay Y ↔ ∀ v : (BigFppfOver.toScheme B S hS).obj V,
      Nonempty (Pts (pullback f (chartPointRepresentative b v).hom)) →
        Module.IsMaximalCohenMacaulay (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v)
          (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) ∧
        IsCohenMacaulay (pullback f (chartPointRepresentative b v).hom) := by
  obtain ⟨U, a, h, ha, hs, hc, hv⟩ := exists_chart_and_forall_fibre_chart f hb hbs
  have : Flat ((BigFppfOver.toScheme B S hS).map h) := flat_map_of_isFlatHom hf ha hb hc
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) Y.2).1
      hY U a ha
  rw [isCohenMacaulay_iff_forall_stalk hY ha hs,
    forall_isMaximalCohenMacaulay_stalk_iff_of_flat ((BigFppfOver.toScheme B S hS).map h)]
  refine forall_congr' fun v ↦ ?_
  obtain ⟨W, c, hc, hcs, ⟨e⟩⟩ := hv v
  have hne : Nonempty (((BigFppfOver.toScheme B S hS).map h).fiber v) ↔
      Nonempty (Pts (pullback f (chartPointRepresentative b v).hom)) := by
    rw [← (Scheme.homeoOfIso e).toEquiv.nonempty_congr]
    exact ⟨fun ⟨w⟩ ↦ ⟨pointsMap B S hS _ c ((pointsEquivScheme B S hS W).symm w)⟩,
      fun ⟨y⟩ ↦ ⟨pointsEquivScheme B S hS W (hcs y).choose⟩⟩
  rw [hne, isCohenMacaulay_iff_forall_stalk (hF _) hc hcs]
  refine imp_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← (Scheme.homeoOfIso e).toEquiv.forall_congr_right]
  exact forall_congr' fun w ↦ (Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv
    (asIso (e.hom.stalkMap w)).commRingCatIsoToRingEquiv)

end Chart

end DCAG.AlgebraicSpace
