/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DenseSchematicLocusDecent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocusBoundedChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageSiteOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import SchemeTheory.LimitsOfSchemes.DescendingAffineOpens

/-!
# A decent algebraic space has a dense open subspace that is a scheme

## Main results

* `AlgebraicGeometry.Space.exists_denseRange_isRepresentable_isOpenSubspace_of_isDecentSpace`: the
  statement of the title
* `AlgebraicGeometry.Space.exists_isRepresentable_isOpenSubspace_nonempty_of_isDecentSpace`: every
  nonempty open subspace of a decent algebraic space contains a nonempty open subspace that is a
  scheme

## References

* [Stacks Project, Tag 086U](https://stacks.math.columbia.edu/tag/086U)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A nonempty open subspace `G` of an algebraic space `X` contains the image of an étale chart of
`X` by a nonempty affine scheme. -/
private theorem exists_isAffine_etaleChart_range_subset {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {G : Subfunctor X} (hG : IsOpenSubspace B S hS G)
    (hGne : (Set.range (pointsMap B S hS G.toFunctor G.ι)).Nonempty) :
    ∃ (V : BigFppfOver B S hS) (φ : yoneda.obj V ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
      Nonempty ((BigFppfOver.toScheme B S hS).obj V) ∧
      (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf φ ∧
      Set.range (pointsMap B S hS (yoneda.obj V) φ) ⊆
        Set.range (pointsMap B S hS G.toFunctor G.ι) := by
  obtain ⟨_, x, rfl⟩ := hGne
  obtain ⟨V, ψ, y, hV, hψ, -⟩ := exists_affine_etale_chart_of_point B S hS G.toFunctor hG.1 x
  refine ⟨V, ψ ≫ G.ι, hV, ⟨pointsToScheme B S hS V y⟩, MorphismProperty.comp_mem _ _ _ hψ
    (presheaf_etale_of_isOpenImmersion B S hS hG.2), ?_⟩
  rw [pointsMap_comp, Set.range_comp]
  exact Set.image_subset_range _ _

/-- Let `U ⟶ X` be an étale chart of an algebraic space with the stratification `U = Z₀, Z₁, …` by
the degree of the fibre, and let `W` be an open subscheme of `U` disjoint from `Zₙ`. The fibre over
a spectrum of a field with image in the image of `W` is finite locally free of a rank less than `n`.
-/
private theorem exists_rank_lt_of_range_subset {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X)
    {Z : ℕ → ((BigFppfOver.toScheme B S hS).obj U).Opens} (hZ0 : Z 0 = ⊤)
    (hZ : ∀ (d : ℕ) (k : Type u) [Field k] (g : Spec (.of k) ⟶ (BigFppfOver.toScheme B S hS).obj U),
      (∃ h : Spec (.of k) ⟶ (Z d).toScheme, h ≫ (Z d).ι = g) ↔
        DegreeGe (pullback.fst g ((BigFppfOver.toScheme B S hS).map
          ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX φ).snd φ))) d)
    {W : ((BigFppfOver.toScheme B S hS).obj U).Opens} {n : ℕ} (hW : ∀ x, x ∈ W → x ∉ Z n)
    {k : Type u} [Field k] {T : BigFppfOver B S hS}
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of k)) (a : yoneda.obj T ⟶ X)
    (ha : Set.range (pointsMap B S hS (yoneda.obj T) a) ⊆
      Set.range (pointsMap B S hS _ (yoneda.map (openSiteObjectHom B S hS U W) ≫ φ))) :
    ∃ r : ℕ, r < n ∧ IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
      ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX φ).snd a)) r := by
  obtain ⟨p, hp, hdeg⟩ := exists_fieldValuedPoint_degreeGe_iff B S hS hX φ k T e a
  obtain ⟨y, hy⟩ := ha hp
  obtain ⟨q', rfl⟩ := Quot.exists_rep y
  let q := FieldValuedPoint.map B S hS _ (yoneda.map (openSiteObjectHom B S hS U W)) q'
  have hq : pointsMap B S hS (yoneda.obj U) φ (q.class B S hS (yoneda.obj U)) = p.class B S hS X :=
    (pointsMap_comp_apply B S hS _ _ _).symm.trans hy
  have hqW : schemePoint B S hS U q ∈ W := by
    rw [schemePoint_map_yoneda]
    exact (schemePoint B S hS (openSiteObject B S hS U W) q').property
  have key (d : ℕ) := degreeGe_iff_mem_of_etale_chart B S hS φ hX (Z d) d (hZ d) q p hq
  exact exists_rank_lt_of_degree_ge_zero_of_not_degree_ge
    ((hdeg 0).2 ((key 0).1 (by rw [hZ0]; trivial)))
    fun h ↦ hW _ hqW ((key n).2 ((hdeg n).1 h))

/-- Let `U ⟶ X` be an étale chart of an algebraic space and `W` a nonempty affine open subscheme of
`U` such that the fibres over the spectra of fields with image in the image of `W` are finite
locally free of ranks less than `n`. Then `X` has a nonempty open subspace that is a scheme and lies
in the image of `U`. -/
private theorem exists_isRepresentable_of_rank_lt {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {U : BigFppfOver B S hS} {φ : yoneda.obj U ⟶ X}
    (hφ : (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf φ)
    {W : ((BigFppfOver.toScheme B S hS).obj U).Opens} (hW : IsAffineOpen W)
    (hWne : (W : Set ((BigFppfOver.toScheme B S hS).obj U)).Nonempty) {n : ℕ}
    (hrank : ∀ (k : Type u) [Field k] (T : BigFppfOver B S hS),
      ((BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of k)) → ∀ a : yoneda.obj T ⟶ X,
      Set.range (pointsMap B S hS (yoneda.obj T) a) ⊆
        Set.range (pointsMap B S hS _ (yoneda.map (openSiteObjectHom B S hS U W) ≫ φ)) →
      ∃ r : ℕ, r < n ∧ IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX φ).snd a)) r) :
    ∃ H : Subfunctor X, IsOpenSubspace B S hS H ∧ H.toFunctor.IsRepresentable ∧
      (Set.range (pointsMap B S hS H.toFunctor H.ι)).Nonempty ∧
      Set.range (pointsMap B S hS H.toFunctor H.ι) ⊆
        Set.range (pointsMap B S hS (yoneda.obj U) φ) := by
  let V := openSiteObject B S hS U W
  obtain ⟨X', ψ, hX', hψ, hψsurj, hψetale, himage⟩ := exists_isOpenSubspace_etaleImage B S hS hX V
    (yoneda.map (openSiteObjectHom B S hS U W) ≫ φ) (etale_comp_of_scheme B S hS _ φ
      (inferInstanceAs (Etale W.ι)) hφ)
  have hbdd := hasUniversallyBoundedFibers_of_rank_lt B S hS hX φ W ψ hψ n fun k _ T e ξ ↦
    hrank k T e (ξ ≫ X'.ι) (by
      rw [← himage, pointsMap_comp, Set.range_comp]
      exact Set.image_subset_range _ _)
  have hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V) := hW
  obtain ⟨H, hH, hHrep, hHdense⟩ :=
    exists_denseRange_isRepresentable_isOpenSubspace_of_boundedAffineChart B S hS hX'.1 hV ψ
      hψsurj hψetale hbdd
  have hne : Nonempty (points B S hS X'.toFunctor) :=
    ⟨pointsMap B S hS _ ψ ((pointsEquivScheme B S hS V).symm ⟨hWne.some, hWne.some_mem⟩)⟩
  obtain ⟨h⟩ := hHdense.nonempty
  obtain ⟨K, hK, hKrep, hKrange⟩ :=
    exists_isOpenSubspace_isRepresentable_of_isOpenSubspace B S hS hX' hH hHrep
  refine ⟨K, hK, hKrep, hKrange ▸ ⟨_, h, rfl⟩, ?_⟩
  rw [hKrange, pointsMap_comp, Set.range_comp]
  refine (Set.image_subset_range _ _).trans ?_
  rw [himage, pointsMap_comp, Set.range_comp]
  exact Set.image_subset_range _ _

/-- Every nonempty open subspace of a decent algebraic space contains a nonempty open subspace that
is a scheme. -/
theorem exists_isRepresentable_isOpenSubspace_nonempty_of_isDecentSpace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) (G : Subfunctor X) (hG : IsOpenSubspace B S hS G)
    (hGne : (Set.range (pointsMap B S hS G.toFunctor G.ι)).Nonempty) :
    ∃ H : Subfunctor X, H ≤ G ∧ IsOpenSubspace B S hS H ∧
      H.toFunctor.IsRepresentable ∧
      (Set.range (pointsMap B S hS H.toFunctor H.ι)).Nonempty := by
  obtain ⟨U, φ, hU, hUne, hφ, hφG⟩ := exists_isAffine_etaleChart_range_subset B S hS hG hGne
  obtain ⟨Z, hZ0, -, hZ⟩ := exists_antitone_opens_of_etale_chart B S hS φ hX hφ
    (isFlat_of_presheafEtale B S hS hφ) (isLocallyOfFinitePresentation_of_presheafEtale B S hS hφ)
    (isSeparated_of_scheme_isSeparated B S hS inferInstance φ)
    (isLocallyQuasiFinite_of_presheafEtale B S hS hφ)
  rcases exists_isAffineOpen_disjoint_or_exists_antitone_isAffineOpen Z with
    ⟨n, W, hW, hWne, hWZ⟩ | ⟨V, hVanti, hV, hVne, hVZ⟩
  · obtain ⟨H, hH, hHrep, hHne, hHφ⟩ := exists_isRepresentable_of_rank_lt B S hS hX hφ hW hWne
      fun k _ T e a ha ↦ exists_rank_lt_of_range_subset B S hS hX φ hZ0 hZ hWZ e a ha
    exact ⟨H, le_of_range_pointsMap_ι_subset B S hS hG (hHφ.trans hφG), hH, hHrep, hHne⟩
  · obtain ⟨x, hx⟩ :=
      AlgebraicGeometry.Scheme.exists_mem_iInter_of_antitone_isAffineOpen V hVanti hV hVne
    obtain ⟨y, rfl⟩ := surjective_pointsToScheme B S hS U x
    obtain ⟨q, rfl⟩ := Quot.exists_rep y
    obtain ⟨d, hd⟩ := exists_not_fibre_degree_ge_of_isDecentSpace B S hS hdec inferInstance φ hφ
      (FieldValuedPoint.map B S hS (yoneda.obj U) φ q)
    exact absurd ((degreeGe_iff_presheaf B S hS _ _ d).1
      ((degreeGe_iff_mem_of_etale_chart B S hS φ hX (Z d) d (hZ d) q _ rfl).1 (hVZ d (hx d)))) hd

/-- A decent algebraic space over a scheme has a dense open subspace that is a scheme ([Stacks, Tag
086U]). -/
@[stacks 086U]
theorem exists_denseRange_isRepresentable_isOpenSubspace_of_isDecentSpace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X) :
    ∃ G : Subfunctor X, IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable ∧
      DenseRange (pointsMap B S hS G.toFunctor G.ι) :=
  exists_denseRange_isRepresentable_isOpenSubspace_of_isAlgebraicSpace B S hS hX
    (exists_isRepresentable_isOpenSubspace_nonempty_of_isDecentSpace B S hS hX hdec)

end AlgebraicGeometry.Space

end
