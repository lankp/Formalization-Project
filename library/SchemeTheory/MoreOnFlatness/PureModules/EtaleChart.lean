/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/ConverseChartCover.lean and
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/ConverseContainmentShrink.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.ProjectiveSectionsAlongFibre
public import SchemeTheory.MoreOnFlatness.PureModules.ProjectivePushforwardCriterion
public import SchemeTheory.MoreOnFlatness.PureModules.PurityCriterion
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ContainmentConstructible

/-!
# Étale charts of pure modules

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of finite presentation and
`ℱ` a quasi-coherent module of finite presentation on `X`, flat over `S` at the points of the fibre
over `s` and pure along it.

## Main definitions

* `AlgebraicGeometry.chartImageOpens`: the image of an étale chart `X'` in `X ×_S S'`, as an open
  subscheme.

## Main results

* `AlgebraicGeometry.exists_chart_affineOpen_fibrewiseContainment_of_isPureAlong`: there are an
  affine elementary étale neighbourhood `(S', s')` of `(S, s)` and an affine scheme `X'`, étale over
  `X` and of finite type over `S'`, such that the sections of the inverse image of `ℱ` on `X'` are
  projective over the functions of `S'`, and an affine open neighbourhood of `s'` over whose points
  the image of `X'` in `X ×_S S'` contains the associated points of the fibres of the base change of
  `ℱ`.

## References

* [Stacks Project, Tag 05KR](https://stacks.math.columbia.edu/tag/05KR)
* [Stacks Project, Tag 05KW](https://stacks.math.columbia.edu/tag/05KW)
* [Stacks Project, Tag 05L4](https://stacks.math.columbia.edu/tag/05L4)
* [Stacks Project, Tag 05LW](https://stacks.math.columbia.edu/tag/05LW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `(S', s')` be an elementary étale neighbourhood of `(S, s)`.  If every point of the fibre of
`X` over `s` is the image of a point of `X'` over `s'`, then every point of the fibre of `X ×_S S'`
over `s'` is the image of a point of `X'`. -/
theorem exists_pullbackLift_eq_fiberι {X S X' : Scheme.{u}} (f : X ⟶ S) {s : S}
    (U : EtaleNeighborhood S s) (hU : U.IsElementary)
    (p : X' ⟶ U.scheme) (g : X' ⟶ X) (hcomm : g ≫ f = p ≫ U.toBase)
    (hcov : ∀ x : f.fiber s, ∃ y : X', g y = f.fiberι s x ∧ p y = U.point)
    (z : (pullback.snd f U.toBase).fiber U.point) :
    ∃ y : X', pullback.lift g p hcomm y =
      (pullback.snd f U.toBase).fiberι U.point z := by
  have hx : f (pullback.fst f U.toBase ((pullback.snd f U.toBase).fiberι U.point z)) = s := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
      (pullback.snd f U.toBase).apply_fiberι, U.map_point]
  obtain ⟨y, hgy, hpy⟩ := hcov ((f.fiberHomeo s).symm ⟨_, hx⟩)
  rw [f.fiberι_fiberHomeo_symm] at hgy
  exact ⟨y, pullbackLift_eq_fiberι_of_fst_eq f U hU p g hcomm z y hpy hgy⟩

/-- Let `p : X' ⟶ S` be a morphism of finite type of affine schemes.  A quasi-coherent module of
finite type on `X'` with global sections projective over the functions of `S` is pure along every
fibre. -/
theorem isPureAlong_of_projective_sections_of_isAffine {S X' : Scheme.{u}} [IsAffine X']
    [IsAffine S] (p : X' ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p] (G : X'.Modules)
    [G.IsFiniteType] [G.IsQuasicoherent] (s : S)
    (hproj : letI : Module Γ(S, ⊤) Γ(G, ⊤) := Module.compHom Γ(G, ⊤) p.appTop.hom
      Module.Projective Γ(S, ⊤) Γ(G, ⊤)) :
    IsPureAlong ({ S := S, X := X', f := p, F := G, s := s } : PrePureSituation.{u}) := by
  have : IsAffineHom p := isAffineHom_of_isAffine p
  exact isPureRelative_of_isLocallyProjective_pushforward p G
    (isLocallyProjective_pushforward_of_projective_sections p G hproj) s

/-- Let `ℱ` be pure along the fibre over `s` and flat over `S` at its points.  Let `(S', s')` be an
affine elementary étale neighbourhood of `(S, s)` and `X'` an affine scheme, étale over `X` and of
finite type over `S'`, such that the sections of the inverse image of `ℱ` on `X'` are projective
over the functions of `S'` and every point of the fibre over `s` is the image of a point of `X'`
over `s'`.  Then the image of `X'` in `X ×_S S'` contains the points of the relative assassin of the
base change of `ℱ` over the generalizations of `s'`. -/
theorem relativeAssassin_specializing_mem_range_of_isPureAlong
    {X S X' : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent]
    {s : S} (U : EtaleNeighborhood S s) (hU : U.IsElementary) [IsAffine U.scheme]
    (p : X' ⟶ U.scheme) [IsAffine X'] [LocallyOfFiniteType p]
    (g : X' ⟶ X) [Etale g] (hcomm : g ≫ f = p ≫ U.toBase)
    (hflat : ∀ x : f.fiber s, IsFlatOverAt f.toLRSHom.toShHom F (f.fiberι s x))
    (hproj : let N := Γ((Scheme.Modules.pullback g).obj F, ⊤)
      letI : Module Γ(U.scheme, ⊤) N := Module.compHom N p.appTop.hom
      Module.Projective Γ(U.scheme, ⊤) N)
    (hcov : ∀ x : f.fiber s, ∃ y : X', g y = f.fiberι s x ∧ p y = U.point)
    (hpure : IsPureAlong ({ S := S, X := X, f := f, F := F, s := s } : PrePureSituation.{u})) :
    ∀ x : pullback (C := Scheme.{u}) f U.toBase,
      x ∈ DCAG.Divisors.relativeAssassin (pullback.snd f U.toBase)
          ((Scheme.Modules.pullback (pullback.fst f U.toBase)).obj F) →
        pullback.snd f U.toBase x ⤳ U.point →
          x ∈ Set.range (pullback.lift g p hcomm) := by
  have := SheafOfModules.pullback_isFiniteType g.toLRSHom.toShHom F
  exact (isPureAlong_iff_relativeAssassin_specializing_mem_range f F s U p g hcomm hflat
    (isPureAlong_of_projective_sections_of_isAffine p ((Scheme.Modules.pullback g).obj F) U.point
      hproj) fun z _ ↦ exists_pullbackLift_eq_fiberι f U hU p g hcomm hcov z).mp hpure

/-- Let `ℱ` be flat over `S` at the points of the fibre over `s` and pure along it.  There are an
affine elementary étale neighbourhood `(S', s')` of `(S, s)` and an affine scheme `X'`, étale over
`X` and of finite type over `S'`, such that the sections of the inverse image of `ℱ` on `X'` are
projective over the functions of `S'` and the image of `X'` in `X ×_S S'` contains the points of the
relative assassin of the base change of `ℱ` over the generalizations of `s'`. -/
theorem exists_chart_relativeAssassin_specializing_mem_range
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFinitePresentation] (s : S)
    (hflat : ∀ x : f.fiber s, IsFlatOverAt f.toLRSHom.toShHom F (f.fiberι s x))
    (hpure : IsPureAlong
      ({ S := S
         X := X
         f := f
         F := F
         isFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
         s := s } : PrePureSituation.{u})) :
    ∃ (U : EtaleNeighborhood S s) (X' : Scheme.{u}) (p : X' ⟶ U.scheme) (g : X' ⟶ X)
      (hcomm : g ≫ f = p ≫ U.toBase),
      U.IsElementary ∧ IsAffine U.scheme ∧ IsAffine X' ∧ Etale g ∧ LocallyOfFiniteType p ∧
      (let N := Γ((Scheme.Modules.pullback g).obj F, ⊤)
       letI : Module Γ(U.scheme, ⊤) N := Module.compHom N p.appTop.hom
       Module.Projective Γ(U.scheme, ⊤) N) ∧
      ∀ x : pullback (C := Scheme.{u}) f U.toBase,
        x ∈ DCAG.Divisors.relativeAssassin (pullback.snd f U.toBase)
            ((Scheme.Modules.pullback (pullback.fst f U.toBase)).obj F) →
          pullback.snd f U.toBase x ⤳ U.point →
            x ∈ Set.range (pullback.lift g p hcomm) := by
  have hFt : F.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
  have hf : FinitePresentation f := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨A, hAe, hAa, Y, hY, h, g, hg, hcomm, hcov, hproj⟩ :=
    exists_elementary_pointed_projective_cover f F s hf hflat
  have hcompLFT : LocallyOfFiniteType (h ≫ A.toBase) := by rw [hcomm]; infer_instance
  have hLFT : LocallyOfFiniteType h := locallyOfFiniteType_of_comp h A.toBase
  exact ⟨A, Y, h, g, hcomm.symm, hAe, hAa, hY, hg, hLFT, hproj,
    relativeAssassin_specializing_mem_range_of_isPureAlong f F A hAe h g hcomm.symm hflat
      hproj hcov hpure⟩

/-- The image in `X ×_S S'` of a scheme `X'` étale over `X`, for an étale neighbourhood `S'`. -/
def chartImageOpens {X S X' : Scheme.{u}} (f : X ⟶ S) {s : S} (U : EtaleNeighborhood S s)
    (p : X' ⟶ U.scheme) (g : X' ⟶ X) [Etale g] (hcomm : g ≫ f = p ≫ U.toBase) :
    (pullback (C := Scheme.{u}) f U.toBase).Opens :=
  letI : Etale (pullback.lift g p hcomm) := etale_pullback_lift_of_etale f U.toBase g p hcomm
  ⟨Set.range (pullback.lift g p hcomm), (pullback.lift g p hcomm).isOpenMap.isOpen_range⟩

/-- Let `F` be a quasi-coherent module of finite presentation and `W` an open of `X`, quasi-compact
over `S`.  If `W` contains the points of the relative assassin of `F` over the generalizations of
`s`, then it contains the associated points of the fibres over an affine open neighbourhood of `s`.
-/
private theorem exists_affineOpen_subset_fibrewiseContainment {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : FinitePresentation f) (F : X.Modules) [F.IsQuasicoherent] [F.IsFinitePresentation]
    (W : X.Opens) [QuasiCompact (W.ι ≫ f)] {s : S}
    (hW : ∀ x ∈ DCAG.Divisors.relativeAssassin f F, f x ⤳ s → x ∈ W) :
    ∃ V : S.Opens, IsAffineOpen V ∧ s ∈ V ∧
      (V : Set S) ⊆ DCAG.RelativeAssassin.fibrewiseContainment f F W := by
  obtain ⟨V, hVW, hV, hsV⟩ := mem_nhds_iff.mp <|
    mem_nhds_of_isLocallyConstructible_of_specializes_subset (x := s)
      (DCAG.RelativeAssassin.isLocallyConstructible_fibrewiseContainment f hf F W)
      fun t ht ξ hξ ↦ hW _ ((fiberι_mem_relativeAssassin_iff f F ξ).mpr hξ)
        ((f.apply_fiberι t ξ).symm ▸ ht)
  obtain ⟨V', hV', hsV', hV'V⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⟨V, hV⟩ : S.Opens)) hsV
  exact ⟨V', hV', hsV', hV'V.trans hVW⟩

/-- Suppose that the image of `X'` in `X ×_S S'` contains the points of the relative assassin of the
base change of `ℱ` over the generalizations of `s'`.  Then there is an affine open neighbourhood of
`s'` over whose points the image contains the associated points of the fibres. -/
theorem exists_affineOpen_fibrewiseContainment_of_mem_range
    {X S X' : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFinitePresentation]
    {s : S} (U : EtaleNeighborhood S s) [IsAffine U.scheme]
    (p : X' ⟶ U.scheme) [IsAffine X'] (g : X' ⟶ X) [Etale g]
    (hcomm : g ≫ f = p ≫ U.toBase)
    (hrange : ∀ x : pullback (C := Scheme.{u}) f U.toBase,
      x ∈ DCAG.Divisors.relativeAssassin (pullback.snd f U.toBase)
          ((Scheme.Modules.pullback (pullback.fst f U.toBase)).obj F) →
        pullback.snd f U.toBase x ⤳ U.point →
          x ∈ Set.range (pullback.lift g p hcomm)) :
    ∃ WO : (U.scheme).Opens, IsAffineOpen WO ∧ U.point ∈ WO ∧
      (WO : Set U.scheme) ⊆ DCAG.RelativeAssassin.fibrewiseContainment
        (pullback.snd f U.toBase)
        ((Scheme.Modules.pullback (pullback.fst f U.toBase)).obj F)
        (chartImageOpens f U p g hcomm) := by
  have : CompactSpace (chartImageOpens f U p g hcomm).toScheme :=
    isCompact_iff_compactSpace.mp (isCompact_range (pullback.lift g p hcomm).continuous)
  have : QuasiCompact ((chartImageOpens f U p g hcomm).ι ≫ pullback.snd f U.toBase) :=
    (quasiCompact_iff_compactSpace _).mpr inferInstance
  exact exists_affineOpen_subset_fibrewiseContainment _
    ⟨inferInstance, inferInstance, inferInstance⟩ _ (chartImageOpens f U p g hcomm) hrange

/-- Let `ℱ` be flat over `S` at the points of the fibre over `s` and pure along it.  There are an
affine elementary étale neighbourhood `(S', s')` of `(S, s)` and an affine scheme `X'`, étale over
`X` and of finite type over `S'`, such that the sections of the inverse image of `ℱ` on `X'` are
projective over the functions of `S'`, and an affine open neighbourhood of `s'` over whose points
the image of `X'` in `X ×_S S'` contains the associated points of the fibres of the base change of
`ℱ`. -/
theorem exists_chart_affineOpen_fibrewiseContainment_of_isPureAlong
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f] [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFinitePresentation] (s : S)
    (hflat : ∀ x : f.fiber s, IsFlatOverAt f.toLRSHom.toShHom F (f.fiberι s x))
    (hpure : IsPureAlong
      ({ S := S
         X := X
         f := f
         F := F
         isFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
         s := s } : PrePureSituation.{u})) :
    ∃ (U : EtaleNeighborhood S s) (X' : Scheme.{u}) (p : X' ⟶ U.scheme) (g : X' ⟶ X)
      (hcomm : g ≫ f = p ≫ U.toBase) (_ : IsAffine U.scheme) (_ : IsAffine X') (_ : Etale g),
      U.IsElementary ∧ LocallyOfFiniteType p ∧
      (let N := Γ((Scheme.Modules.pullback g).obj F, ⊤)
       letI : Module Γ(U.scheme, ⊤) N := Module.compHom N p.appTop.hom
       Module.Projective Γ(U.scheme, ⊤) N) ∧
      ∃ WO : (U.scheme).Opens, IsAffineOpen WO ∧ U.point ∈ WO ∧
        (WO : Set U.scheme) ⊆ DCAG.RelativeAssassin.fibrewiseContainment
          (pullback.snd f U.toBase)
          ((Scheme.Modules.pullback (pullback.fst f U.toBase)).obj F)
          (chartImageOpens f U p g hcomm) := by
  obtain ⟨U, X', p, g, hcomm, hUe, hUa, hX'a, hgE, hLFT, hproj, hrange⟩ :=
    exists_chart_relativeAssassin_specializing_mem_range f F s hflat hpure
  refine ⟨U, X', p, g, hcomm, hUa, hX'a, hgE, hUe, hLFT, hproj, ?_⟩
  exact exists_affineOpen_fibrewiseContainment_of_mem_range f F U p g hcomm hrange

end AlgebraicGeometry
