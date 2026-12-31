/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalizationAtlasChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EtaleAtlasClause
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.NormalizationAtlasQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictedQuotientOpenImmersion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteGluingBySize
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.RestrictionComparison
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.EquivalenceRelationGroupoid
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidRestriction.Restrict
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Quotients.ChartRelation
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuasiFiniteNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.OpenImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationContains
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings

/-!
# The glued normalization over an arbitrary étale chart

Let $f \colon X \to Y$ be a representable morphism of algebraic spaces and let `U` be an étale atlas
of `Y`.  The normalization of `U` in $X \times_Y U$ is an étale atlas of a space `Q` over `Y` with
$Q \times_Y U$ the normalization over `U`.  Over every étale chart `W` of `Y`, $Q \times_Y W$ is the
normalization of `W` in $X \times_Y W$.

## Main results

* `AlgebraicGeometry.Space.NormalizationGluing.exists_chartMapToSpace`: the normalization over `W`
  maps to `Q`, and the square over `W` is cartesian.

## References

* [Stacks Project, Tag 0ABP](https://stacks.math.columbia.edu/tag/0ABP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.NormalizationGluing

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
  (hrep : yoneda.relativelyRepresentable f)

/-! ### Descent of cartesian squares -/

/-- A morphism of algebraic spaces is an isomorphism if its base change along a surjective étale
chart of the target is. -/
private theorem isIso_of_isIso_pullback_snd {N P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hN : IsAlgebraicSpace B S hS N) (hP : IsAlgebraicSpace B S hS P) {T : BigFppfOver B S hS}
    {c : yoneda.obj T ⟶ P}
    (hcs : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c)
    (hce : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c)
    (β : N ⟶ P) [IsIso (Limits.pullback.snd β c)] : IsIso β := by
  have hβ : IsOpenImmersion B S hS β :=
    presheaf_of_surjectiveEtaleChart
      (isEffectiveDescentAlongSurjectiveEtale_isOpenImmersion B S hS) hN.isSheaf hP.isSheaf
      hcs hce (MorphismProperty.presheaf_of_isIso _ _)
  refine isIso_of_isOpenImmersion_of_surjective_pointsMap B S hS β hβ fun x ↦ ?_
  obtain ⟨y, rfl⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS P hP T c).1 hcs x
  refine ⟨pointsMap B S hS _ (inv (Limits.pullback.snd β c) ≫ Limits.pullback.fst β c) y, ?_⟩
  rw [← pointsMap_comp_apply, Category.assoc, Limits.pullback.condition, IsIso.inv_hom_id_assoc]

/-- A commutative square over a scheme `W` is cartesian if it is so after base change along a
surjective étale morphism to `W`. -/
private theorem isPullback_of_surjective_etale {N N' Q Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hN : IsAlgebraicSpace B S hS N) (hQ : IsAlgebraicSpace B S hS Q)
    (hY : IsAlgebraicSpace B S hS Y) {V W : BigFppfOver B S hS} {b : N ⟶ Q}
    {p : N ⟶ yoneda.obj W} {ν : Q ⟶ Y} {w : yoneda.obj W ⟶ Y} (comm : b ≫ ν = p ≫ w) {j : V ⟶ W}
    (hjs : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map j))
    (hje : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map j))
    {α : N' ⟶ N} {p' : N' ⟶ yoneda.obj V} (hα : IsPullback α p' p (yoneda.map j))
    (h : IsPullback (α ≫ b) p' ν (yoneda.map j ≫ w)) : IsPullback b p ν w := by
  have hP := isAlgebraicSpace_pullback B S hS ν w hQ (isAlgebraicSpace_yoneda B S hS W) hY
  have hP' := isAlgebraicSpace_pullback B S hS (Limits.pullback.snd ν w) (yoneda.map j) hP
    (isAlgebraicSpace_yoneda B S hS V) (isAlgebraicSpace_yoneda B S hS W)
  have sq := IsPullback.of_hasPullback (Limits.pullback.snd ν w) (yoneda.map j)
  have sq' := sq.paste_horiz (IsPullback.of_hasPullback ν w)
  let β : N ⟶ Limits.pullback ν w := Limits.pullback.lift b p comm
  let γ := h.isoIsPullback _ _ sq'
  have hγ : IsPullback α γ.hom β
      (Limits.pullback.fst (Limits.pullback.snd ν w) (yoneda.map j)) := by
    refine IsPullback.of_bot ?_ (Limits.pullback.hom_ext ?_ ?_) sq
    · rwa [h.isoIsPullback_hom_snd _ _ sq', Limits.pullback.lift_snd]
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc,
        h.isoIsPullback_hom_fst _ _ sq']
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.condition,
        h.isoIsPullback_hom_snd_assoc _ _ sq', hα.w]
  obtain ⟨T, a, has, hae⟩ := hP'.exists_atlas
  let c := a ≫ Limits.pullback.fst (Limits.pullback.snd ν w) (yoneda.map j)
  have ha := (IsPullback.of_hasPullback γ.hom a).paste_horiz hγ
  have : IsIso (Limits.pullback.snd β c) := by
    rw [← (IsPullback.of_hasPullback β c).isoIsPullback_hom_snd _ _ ha]
    infer_instance
  have := MorphismProperty.relative_isStableUnderBaseChange
    (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)) (F := yoneda)
  have : IsIso β := isIso_of_isIso_pullback_snd B S hS hN hP (c := c)
    (MorphismProperty.comp_mem _ _ _ has (MorphismProperty.IsStableUnderBaseChange.of_isPullback
      sq.flip hjs))
    (MorphismProperty.comp_mem _ _ _ hae (presheaf_of_isPullback B S hS sq.flip hje)) β
  exact IsPullback.of_iso_pullback ⟨comm⟩ (asIso β) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_snd _ _ _)

/-- A surjective étale morphism of charts of `Y` induces a surjective étale morphism of the base
changes of `X`. -/
private theorem surjective_etale_chartMap {V W : BigFppfOver B S hS} (j : V ⟶ W)
    {w₁ : yoneda.obj V ⟶ Y} {w₂ : yoneda.obj W ⟶ Y} (h : yoneda.map j ≫ w₂ = w₁)
    (hs : Surjective ((BigFppfOver.toScheme B S hS).map j))
    (he : Etale ((BigFppfOver.toScheme B S hS).map j)) :
    (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (chartMap B S hS hrep j h)) ∧
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (chartMap B S hS hrep j h)) := by
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have sq := ((isPullback_chartMap B S hS hrep j h).map (BigFppfOver.toScheme B S hS)).flip
  exact ⟨(BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @AlgebraicGeometry.Surjective.{u}) sq hs),
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (P := @AlgebraicGeometry.Etale.{u}) sq he)⟩

/-! ### The glued normalization

An algebraic space `Q` with morphisms `tn : X ⟶ Q` and `ν : Q ⟶ Y`, and a surjective étale morphism
`qm` to `Q` from the normalization over `U`, whose kernel pair is the relation, and which gives a
cartesian square over `U`. -/

variable {U R : BigFppfOver B S hS} (w : yoneda.obj U ⟶ Y) (pr₁ pr₂ : R ⟶ U)
  (hsq : IsPullback (yoneda.map pr₁) (yoneda.map pr₂) w w)
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (relBase B S hS w pr₁)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (relBase B S hS w pr₁)))]
  {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : IsAlgebraicSpace B S hS Q)
  (ν : Q ⟶ Y) (tn : X ⟶ Q)
  (qm : yoneda.obj (chartNorm B S hS (hrep.snd w)) ⟶ Q)
  (hqmsurj : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf qm)
  (hqmet : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf qm)
  (hker : IsPullback (yoneda.map (normRelSnd B S hS hrep w pr₁ pr₂ hsq))
    (yoneda.map (normRelFst B S hS hrep w pr₁)) qm qm)
  (hchart : IsPullback qm (yoneda.map (chartNormProj B S hS (hrep.snd w))) ν w)
  (hunit : yoneda.map (chartNormUnit B S hS (hrep.snd w)) ≫ qm = hrep.fst w ≫ tn)
  (hwsurj : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf w)
  (hwet : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf w)
  (hY : IsAlgebraicSpace B S hS Y) (hX : IsAlgebraicSpace B S hS X)
  (hqf : IsQuasiFinite B S hS f) (hsep : IsSeparated B S hS f)

/-! ### An arbitrary étale chart and its refinement by the atlas -/

section ArbitraryChart

variable {W V : BigFppfOver B S hS} (w' : yoneda.obj W ⟶ Y)
  (hw'et : (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf w')
  (j : V ⟶ W) (k : V ⟶ U)
  (hjk : IsPullback (yoneda.map j) (yoneda.map k) w' w)
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w'))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w'))]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd (yoneda.map k ≫ w)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd (yoneda.map k ≫ w)))]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd
    (yoneda.map (Limits.pullback.fst j j) ≫ yoneda.map k ≫ w)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd
    (yoneda.map (Limits.pullback.fst j j) ≫ yoneda.map k ≫ w)))]

include hjk hw'et in
/-- The refinement of an arbitrary chart is étale over the atlas. -/
theorem etale_toScheme_map_k : Etale ((BigFppfOver.toScheme B S hS).map k) :=
  hw'et.property w (yoneda.map j) k hjk

include hjk hwet in
/-- The refinement of an arbitrary chart is étale over the chart. -/
theorem etale_toScheme_map_j : Etale ((BigFppfOver.toScheme B S hS).map j) :=
  hwet.property w' (yoneda.map k) j hjk.flip

include hjk hwsurj in
/-- The refinement of an arbitrary chart is surjective over the chart. -/
theorem surjective_toScheme_map_j : Surjective ((BigFppfOver.toScheme B S hS).map j) :=
  hwsurj.property w' (yoneda.map k) j hjk.flip

include hjk in
/-- The two projections of the fibre square of the refinement over the chart coincide over `Y`. -/
theorem rel_refine_middle :
    yoneda.map (Limits.pullback.snd j j) ≫ yoneda.map k ≫ w =
      yoneda.map (Limits.pullback.fst j j) ≫ yoneda.map k ≫ w := by
  rw [← hjk.w, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Limits.pullback.condition]

omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd
    (yoneda.map (Limits.pullback.fst j j) ≫ yoneda.map k ≫ w)))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd
    (yoneda.map (Limits.pullback.fst j j) ≫ yoneda.map k ≫ w)))] in
include hjk hwet hwsurj in
/-- The normalization over the refinement is a surjective étale chart of the normalization over the
chart. -/
theorem surjective_etale_normChartMap_j :
    (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf
        (yoneda.map (normChartMap B S hS hrep j hjk.w)) ∧
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf
        (yoneda.map (normChartMap B S hS hrep j hjk.w)) := by
  have _ : Etale ((BigFppfOver.toScheme B S hS).map j) :=
    etale_toScheme_map_j B S hS w hwet w' j k hjk
  have hA := isPullback_toScheme_map_normChartMap B S hS hrep j hjk.w
  refine ⟨(BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2 ?_,
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2 ?_⟩
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Surjective.{u}) hA.flip
      (surjective_toScheme_map_j B S hS w hwsurj w' j k hjk)
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Etale.{u}) hA.flip inferInstance

omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w))] in
include hjk hwet in
/-- The normalization over the fibre square of the refinement is the kernel pair of the map from the
normalization over the refinement to that over the chart. -/
theorem isPullback_normChartMap_refine_self :
    IsPullback (normChartMap B S hS hrep (Limits.pullback.fst j j) rfl)
      (normChartMap B S hS hrep (Limits.pullback.snd j j)
        (rel_refine_middle B S hS w w' j k hjk))
      (normChartMap B S hS hrep j hjk.w) (normChartMap B S hS hrep j hjk.w) := by
  have _ : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have _ : Etale ((BigFppfOver.toScheme B S hS).map j) :=
    etale_toScheme_map_j B S hS w hwet w' j k hjk
  have hpb := (IsPullback.of_hasPullback j j).map (BigFppfOver.toScheme B S hS)
  have _ : Etale ((BigFppfOver.toScheme B S hS).map (Limits.pullback.snd j j)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Etale.{u}) hpb inferInstance
  have _ : Etale ((BigFppfOver.toScheme B S hS).map (Limits.pullback.fst j j)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Etale.{u}) hpb.flip inferInstance
  have hA := isPullback_normChartMap B S hS hrep j hjk.w
  have hD := isPullback_normChartMap B S hS hrep (w₁ := yoneda.map k ≫ w)
    (Limits.pullback.fst j j) rfl
  have hC := isPullback_normChartMap B S hS hrep (Limits.pullback.snd j j)
    (rel_refine_middle B S hS w w' j k hjk)
  have houter := hD.paste_vert (IsPullback.of_hasPullback j j)
  rw [← hC.w, ← hA.w] at houter
  refine houter.of_bot ?_ hA
  rw [normChartMap_comp B S hS hrep j hjk.w (Limits.pullback.fst j j) rfl,
    normChartMap_comp B S hS hrep j hjk.w (Limits.pullback.snd j j)
      (rel_refine_middle B S hS w w' j k hjk)]
  exact normChartMap_congr B S hS hrep _ _ _ _ Limits.pullback.condition

include hjk in
/-- The two projections of the fibre square of the refinement, followed by `k`, coincide over `Y`.
-/
theorem rel_refine_comm :
    yoneda.map (Limits.pullback.fst j j ≫ k) ≫ w =
      yoneda.map (Limits.pullback.snd j j ≫ k) ≫ w := by
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    Category.assoc]
  exact (rel_refine_middle B S hS w w' j k hjk).symm

/-- The morphism from the fibre square of the refinement to the relation $U \times_Y U$. -/
def relRefine : Limits.pullback j j ⟶ R :=
  yoneda.preimage (hsq.lift (yoneda.map (Limits.pullback.fst j j ≫ k))
    (yoneda.map (Limits.pullback.snd j j ≫ k))
    (rel_refine_comm B S hS w w' j k hjk))

/-- The first projection of the relation, composed with `relRefine`. -/
lemma relRefine_comp_pr₁ :
    relRefine B S hS w pr₁ pr₂ hsq w' j k hjk ≫ pr₁ =
      Limits.pullback.fst j j ≫ k :=
  yoneda.map_injective (by
    rw [CategoryTheory.Functor.map_comp, relRefine, yoneda.map_preimage, hsq.lift_fst])

/-- The second projection of the relation, composed with `relRefine`. -/
lemma relRefine_comp_pr₂ :
    relRefine B S hS w pr₁ pr₂ hsq w' j k hjk ≫ pr₂ =
      Limits.pullback.snd j j ≫ k :=
  yoneda.map_injective (by
    rw [CategoryTheory.Functor.map_comp, relRefine, yoneda.map_preimage, hsq.lift_snd])

/-- The morphism from the relation to `Y`, composed with `relRefine`. -/
lemma yoneda_map_relRefine_comp :
    yoneda.map (relRefine B S hS w pr₁ pr₂ hsq w' j k hjk) ≫ relBase B S hS w pr₁ =
      yoneda.map (Limits.pullback.fst j j) ≫ yoneda.map k ≫ w := by
  rw [relBase, ← Category.assoc, ← CategoryTheory.Functor.map_comp, relRefine_comp_pr₁,
    CategoryTheory.Functor.map_comp, Category.assoc]

omit [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w'))]
  [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w'))] in
include hjk hker in
/-- The map from the normalization over the refinement to `Q` coincides on the kernel pair of the
refinement. -/
theorem invariant_normChartMap_refine :
    yoneda.map (normChartMap B S hS hrep (w₁ := yoneda.map k ≫ w)
          (Limits.pullback.fst j j) rfl) ≫
        yoneda.map (normChartMap B S hS hrep (w₁ := w) k rfl) ≫ qm =
      yoneda.map (normChartMap B S hS hrep (Limits.pullback.snd j j)
          (rel_refine_middle B S hS w w' j k hjk)) ≫
        yoneda.map (normChartMap B S hS hrep (w₁ := w) k rfl) ≫ qm := by
  have e1 : normChartMap B S hS hrep
        (relRefine B S hS w pr₁ pr₂ hsq w' j k hjk)
        (yoneda_map_relRefine_comp B S hS w pr₁ pr₂ hsq w' j k hjk) ≫
          normRelFst B S hS hrep w pr₁ =
      normChartMap B S hS hrep (w₁ := yoneda.map k ≫ w) (Limits.pullback.fst j j) rfl ≫
        normChartMap B S hS hrep (w₁ := w) k rfl := by
    rw [normRelFst, normChartMap_comp, normChartMap_comp]
    exact normChartMap_congr B S hS hrep _ _ _ _
      (relRefine_comp_pr₁ B S hS w pr₁ pr₂ hsq w' j k hjk)
  have e2 : normChartMap B S hS hrep
        (relRefine B S hS w pr₁ pr₂ hsq w' j k hjk)
        (yoneda_map_relRefine_comp B S hS w pr₁ pr₂ hsq w' j k hjk) ≫
          normRelSnd B S hS hrep w pr₁ pr₂ hsq =
      normChartMap B S hS hrep (Limits.pullback.snd j j)
          (rel_refine_middle B S hS w w' j k hjk) ≫
        normChartMap B S hS hrep (w₁ := w) k rfl := by
    rw [normRelSnd, normChartMap_comp, normChartMap_comp]
    exact normChartMap_congr B S hS hrep _ _ _ _
      (relRefine_comp_pr₂ B S hS w pr₁ pr₂ hsq w' j k hjk)
  simp only [← Functor.map_comp_assoc, ← e1, ← e2]
  simp only [Functor.map_comp_assoc, hker.w]

include hjk hwet hwsurj hker hQ in
/-- The map from the normalization over the refinement to `Q` factors uniquely through the
normalization over the chart. -/
theorem existsUnique_chartMapToSpace :
    ∃! d : yoneda.obj (chartNorm B S hS (hrep.snd w')) ⟶ Q,
      yoneda.map (normChartMap B S hS hrep j hjk.w) ≫ d =
        yoneda.map (normChartMap B S hS hrep (w₁ := w) k rfl) ≫ qm :=
  existsUnique_desc_of_surjective_etale_atlas B S hS
    (isAlgebraicSpace_yoneda B S hS (chartNorm B S hS (hrep.snd w'))).isSheaf _
    ((isPullback_normChartMap_refine_self B S hS hrep w hwet w' j k hjk).map yoneda)
    (surjective_etale_normChartMap_j B S hS hrep w hwsurj hwet w' j k hjk).1
    (surjective_etale_normChartMap_j B S hS hrep w hwsurj hwet w' j k hjk).2
    hQ.isSheaf _
    (invariant_normChartMap_refine B S hS hrep w pr₁ pr₂ hsq qm hker w' j k hjk)

include hjk hw'et hwet hwsurj hker hQ hchart hunit hY in
/-- The normalization over an étale chart `W` of `Y` maps to `Q`, the square over `W` is cartesian,
and the map is compatible with the morphisms from the source. -/
theorem exists_chartMapToSpace :
    ∃ b : yoneda.obj (chartNorm B S hS (hrep.snd w')) ⟶ Q,
      IsPullback b (yoneda.map (chartNormProj B S hS (hrep.snd w'))) ν w' ∧
      yoneda.map (chartNormUnit B S hS (hrep.snd w')) ≫ b = hrep.fst w' ≫ tn := by
  obtain ⟨b, hb, -⟩ := existsUnique_chartMapToSpace B S hS hrep w pr₁ pr₂ hsq hQ qm hker
    hwsurj hwet w' j k hjk
  obtain ⟨hαs, hαe⟩ := surjective_etale_normChartMap_j B S hS hrep w hwsurj hwet w' j k hjk
  have hjs := surjective_toScheme_map_j B S hS w hwsurj w' j k hjk
  have hje := etale_toScheme_map_j B S hS w hwet w' j k hjk
  obtain ⟨hXs, hXe⟩ := surjective_etale_chartMap B S hS hrep j hjk.w hjs hje
  have hN := isAlgebraicSpace_yoneda B S hS (chartNorm B S hS (hrep.snd w'))
  have hbν : b ≫ ν = yoneda.map (chartNormProj B S hS (hrep.snd w')) ≫ w' := by
    refine hom_ext_of_etale_atlas B S hS hN.isSheaf hY.isSheaf _ hαs hαe ?_
    rw [← Category.assoc, hb, Category.assoc, hchart.w, ← Functor.map_comp_assoc,
      normChartMap_comp_chartNormProj, Functor.map_comp_assoc]
    refine (congrArg (_ ≫ ·) hjk.w.symm).trans ?_
    rw [← Functor.map_comp_assoc, ← normChartMap_comp_chartNormProj B S hS hrep j hjk.w,
      Functor.map_comp_assoc]
  have hbunit : yoneda.map (chartNormUnit B S hS (hrep.snd w')) ≫ b = hrep.fst w' ≫ tn := by
    refine hom_ext_of_etale_atlas B S hS
      (isAlgebraicSpace_yoneda B S hS (hrep.pullback w')).isSheaf hQ.isSheaf _ hXs hXe ?_
    rw [← Functor.map_comp_assoc, ← chartNormUnit_comp_normChartMap, Functor.map_comp_assoc, hb,
      ← Functor.map_comp_assoc, chartNormUnit_comp_normChartMap, Functor.map_comp_assoc, hunit,
      ← Category.assoc, yoneda_map_chartMap_comp_fst,
      ← yoneda_map_chartMap_comp_fst B S hS hrep j hjk.w, Category.assoc]
  have : Etale ((BigFppfOver.toScheme B S hS).map k) :=
    etale_toScheme_map_k B S hS w w' hw'et j k hjk
  refine ⟨b, isPullback_of_surjective_etale B S hS hN hQ hY hbν (j := j)
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2 hjs)
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2 hje)
    ((isPullback_normChartMap B S hS hrep j hjk.w).map yoneda) ?_, hbunit⟩
  rw [hb, hjk.w]
  exact ((isPullback_normChartMap B S hS hrep (w₁ := w) k rfl).map yoneda).paste_horiz hchart

end ArbitraryChart

end AlgebraicGeometry.Space.NormalizationGluing

end
