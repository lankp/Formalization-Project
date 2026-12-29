/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.FppfDescent
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.UpperTimes
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.PerfectCancellation

/-!
# Perfectness descends to the open image of a flat morphism of finite presentation

Let `u : X' ⟶ X` be a flat morphism of algebraic spaces, locally of finite presentation, and
`g : X ⟶ Z` a morphism with `g ∘ u` perfect.  The image of `|X'| → |X|` is open (Stacks 042S),
so it is the set of points of an open subspace `X₀ ⊆ X`, and `g` restricted to `X₀` is perfect
(`isPerfect_openSubspaceOfPoints_ι_comp`).

## Main results

* `isPerfect_openSubspaceOfPoints_ι_comp`: for `u` flat and locally of finite presentation and
  `g ∘ u` perfect, `g` is perfect on the open subspace `X₀ ⊆ X` whose points are the image of `u`.
* `perfect_of_comp_of_surjective_of_flat`: Stacks 069D for one member: for `g : X' ⟶ X`
  surjective, flat and locally of finite presentation, a morphism of schemes `f : X ⟶ Y` with
  `g ≫ f` perfect is perfect.

## Implementation notes

Perfectness of morphisms of schemes is local on the source for the fppf topology (Stacks 069D,
AxiomMath's `Perfect.isLocalAtSource_fppfPrecoverage`), and the statement for algebraic spaces
follows along étale charts.

This is the descent used for GL26 Lemma 2.23 (`lem:neeman188`), first part, case (1): in a cartesian
square of `(Sp/S)_{Noeth,sep,fp}` with `v` flat, `u` is flat and locally of finite presentation,
`g ∘ u = v ∘ f` is perfect as soon as `f` is, and `u` factors through the open subspace of `X` on
which `g` is perfect ([Nee23] uses the open set `U` of Theorem 6.10 in the same way).

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, Lemma 2.23 (`lem:neeman188`).
* [Nee23, Theorem 6.10].
* Stacks Project, Tags 042S, 069D.

## Tags

perfect morphism, flat, finite presentation, fppf local, open image, algebraic spaces
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Perfectness

universe u

attribute [local instance] pointTopology

/-- **Stacks 069D, one member**: for `g : X' ⟶ X` surjective, flat and locally of finite
presentation, a morphism of schemes `f : X ⟶ Y` with `g ≫ f` perfect is perfect (AxiomMath's
`Perfect.isLocalAtSource_fppfPrecoverage`). -/
theorem perfect_of_comp_of_surjective_of_flat {X' X Y : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y)
    [Surjective g] [Flat g] [LocallyOfFinitePresentation g] (h : Perfect (g ≫ f)) :
    Perfect f :=
  MorphismProperty.IsLocalAtSource.of_forall_comp (P := @Perfect.{u})
    g.singleton_mem_fppfPrecoverage (by rintro _ _ ⟨⟩; exact h)

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `e : h_U ⟶ X` map `|h_U|` into the image of `u : X' ⟶ X`, and let `b : h_V ⟶ X'` be
surjective on points.  Then the projection to `U` of the fibre product `Z'` of `h_U` and `h_V` over
`X` is surjective. -/
private theorem surjective_toScheme_map_of_isPullback {X' X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {u : X' ⟶ X} {Z' U V : BigFppfOver B S hS} {e : yoneda.obj U ⟶ X} {b : yoneda.obj V ⟶ X'}
    {p : Z' ⟶ U} {q : Z' ⟶ V} (sq : IsPullback (yoneda.map p) (yoneda.map q) e (b ≫ u))
    (he : Set.range (pointsMap B S hS _ e) ⊆ Set.range (pointsMap B S hS _ u))
    (hb : Function.Surjective (pointsMap B S hS _ b)) :
    Surjective ((BigFppfOver.toScheme B S hS).map p) := by
  have hpts : Function.Surjective (pointsMap B S hS _ (yoneda.map p)) := by
    intro x
    obtain ⟨x', hx'⟩ := he ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := hb x'
    obtain ⟨w, hw, -⟩ := exists_point_of_isPullback_presheaf B S hS sq x v
      (hx'.symm.trans (pointsMap_comp_apply B S hS b u v).symm)
    exact ⟨w, hw⟩
  exact (MorphismProperty.relative_map_iff (F := yoneda)
    (P := MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).mp
    ((surjective_yonedaMap_iff_surjective_pointsMap B S hS p).mpr hpts)

/-- **A chart of a flat morphism of finite presentation over its image**: let `u : X' ⟶ X` be flat
and locally of finite presentation and `e : h_U ⟶ X` étale with `|e|(|h_U|) ⊆ |u|(|X'|)`.  There are
a surjective flat morphism of schemes `p : Z' ⟶ U`, locally of finite presentation, and an étale
`a : h_{Z'} ⟶ X'` with `u ∘ a = e ∘ p`. -/
private theorem exists_surjective_flat_chart {X' X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX' : IsAlgebraicSpace B S hS X') (u : X' ⟶ X) (hflat : IsFlat B S hS u)
    (hlfp : IsLocallyOfFinitePresentation B S hS u) {U : BigFppfOver B S hS}
    (e : yoneda.obj U ⟶ X)
    (heEt : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf e)
    (he : Set.range (pointsMap B S hS _ e) ⊆ Set.range (pointsMap B S hS _ u)) :
    ∃ (Z' : BigFppfOver B S hS) (p : Z' ⟶ U) (a : yoneda.obj Z' ⟶ X'),
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf a ∧ a ≫ u = yoneda.map p ≫ e ∧
      Flat ((BigFppfOver.toScheme B S hS).map p) ∧
      LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map p) := by
  obtain ⟨V, b, hbSurj, hbEtale⟩ := hX'.exists_atlas
  let p : heEt.rep.pullback (b ≫ u) ⟶ U := heEt.rep.fst' (b ≫ u)
  let q : heEt.rep.pullback (b ≫ u) ⟶ V := heEt.rep.snd (b ≫ u)
  have hsq := heEt.rep.isPullback' (b ≫ u)
  have haEt := etale_comp_of_scheme B S hS q b
    (heEt.property (b ≫ u) (yoneda.map p) q hsq) hbEtale
  have hau : (yoneda.map q ≫ b) ≫ u = yoneda.map p ≫ e := by
    rw [Category.assoc]
    exact hsq.w.symm
  exact ⟨_, p, _, haEt, hau, hflat _ U _ e p haEt heEt hau.symm, hlfp _ U _ e p haEt heEt hau.symm,
    surjective_toScheme_map_of_isPullback hsq he
      (isSurjective_of_presheafSurjective B S hS b hbSurj)⟩

/-- **The image of a flat morphism of finite presentation is an open subspace on which a perfect
composite is perfect**: for `u : X' ⟶ X` flat and locally of finite presentation and
`g : X ⟶ Z` with `g ∘ u` perfect, `g` is perfect on the open subspace `X₀ ⊆ X` whose points are
the image of `u` (Stacks 042S and 069D). -/
theorem isPerfect_openSubspaceOfPoints_ι_comp {X' X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hZ : IsAlgebraicSpace B S hS Z) (u : X' ⟶ X) (g : X ⟶ Z) (hflat : IsFlat B S hS u)
    (hlfp : IsLocallyOfFinitePresentation B S hS u) (hperf : Space.IsPerfect B S hS (u ≫ g)) :
    Space.IsPerfect B S hS
      ((openSubspaceOfPoints B S hS X (Set.range (pointsMap B S hS X' u))).ι ≫ g) := by
  let T := BigFppfOver.toScheme B S hS
  set Wp := Set.range (pointsMap B S hS X' u)
  have hWo : IsOpen Wp :=
    (isOpenMap_pointsMap_of_isFlat_of_isLocallyOfFinitePresentation B S hS hX' hX u hflat
      hlfp).isOpen_range
  have hsub := isOpenSubspace_openSubspaceOfPoints B S hS hX Wp hWo
  set X₀ := openSubspaceOfPoints B S hS X Wp
  have hX₀ : IsAlgebraicSpace B S hS X₀.toFunctor := hsub.1
  have := isMultiplicative_presheaf_etale B S hS
  obtain ⟨Wz, c, hcSurj, hcEtale⟩ := hZ.exists_atlas
  obtain ⟨U, a, α, hα, haSurj, haEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX₀ hZ (X₀.ι ≫ g) Wz c hcSurj hcEtale
  have he : Set.range (pointsMap B S hS _ (a ≫ X₀.ι)) ⊆ Wp := by
    rintro _ ⟨x, rfl⟩
    rw [← range_pointsMap_ι_openSubspaceOfPoints B S hS Wp]
    exact ⟨pointsMap B S hS _ a x, (pointsMap_comp_apply B S hS _ _ _).symm⟩
  -- a chart `p` of `u` over `U` that is flat, locally of finite presentation and surjective
  obtain ⟨Z', p, A, hAEt, hAu, hpflat, hplfp, hpsurj⟩ := exists_surjective_flat_chart hX' u hflat
    hlfp (a ≫ X₀.ι) (MorphismProperty.comp_mem _ _ _ haEtale
      (presheaf_etale_of_isOpenImmersion B S hS hsub.2)) he
  -- the chart `p ≫ α` of `g ∘ u` is perfect, so `α` is perfect
  have hpα : Perfect (T.map (p ≫ α)) := by
    refine hperf Z' Wz A c (p ≫ α) hAEt hcEtale ?_
    rw [Functor.map_comp, Category.assoc, ← hα, ← Category.assoc A, hAu]
    simp only [Category.assoc]
  have hα' : Perfect (T.map α) :=
    perfect_of_comp_of_surjective_of_flat (T.map p) (T.map α) (T.map_comp p α ▸ hpα)
  exact (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS _
    (perfect_isEtaleLocalOnSourceAndTarget inferInstance) hX₀ hZ _).mpr
    ⟨U, Wz, a, c, α, haEtale, hcEtale, haSurj, hα.symm, hα'⟩

end DCAG.Perfectness
