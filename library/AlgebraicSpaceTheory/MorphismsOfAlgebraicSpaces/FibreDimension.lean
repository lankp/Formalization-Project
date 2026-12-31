/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FibreDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiberLocalRingDimensionChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionOpenness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Profinite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts

/-!
# Relative dimension of morphisms of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces that is locally of finite type, and let `x` be a
point of `X`. The relative dimension of `f` at `x` is the dimension of the local ring of the fibre
at `x` plus the transcendence degree of `x` over `f x`. It is unchanged by base change. The points
of relative dimension `0` form the largest open subspace of `X` on which `f` is locally
quasi-finite, and this subspace commutes with base change.

## References

* [Stacks Project, Tag 04NQ](https://stacks.math.columbia.edu/tag/04NQ)
* [Stacks Project, Tag 04NR](https://stacks.math.columbia.edu/tag/04NR)
* [Stacks Project, Tag 04NS](https://stacks.math.columbia.edu/tag/04NS)
* [Stacks Project, Tag 04NT](https://stacks.math.columbia.edu/tag/04NT)
* [Stacks Project, Tag 04NU](https://stacks.math.columbia.edu/tag/04NU)
* [Stacks Project, Tag 04NV](https://stacks.math.columbia.edu/tag/04NV)
* [Stacks Project, Tag 04NW](https://stacks.math.columbia.edu/tag/04NW)
* [Stacks Project, Tag 06LS](https://stacks.math.columbia.edu/tag/06LS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Transcendence degree -/

namespace MorphismOfGerms

/-- Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of schemes. The transcendence degree of a point `x`
over its image in `Z` is the sum of those of `x` over `f x` and of `f x` over `g (f x)` (Stacks
030H). See also [SGA, 6 X 1.5]. -/
private theorem hasResidueFieldTranscendenceDegree_comp_ofSchemeHom {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (r s : ℕ∞)
    (hr : HasResidueFieldTranscendenceDegree r (ofSchemeHom f x))
    (hs : HasResidueFieldTranscendenceDegree s (ofSchemeHom g (f x))) :
    HasResidueFieldTranscendenceDegree (r + s) (ofSchemeHom (f ≫ g) x) := by
  let _ : Algebra (Y.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let _ : Algebra (Z.residueField (g (f x))) (Y.residueField (f x)) :=
    (g.residueFieldMap (f x)).hom.toAlgebra
  let _ : Algebra (Z.residueField (g (f x))) (X.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  have _ : IsScalarTower (Z.residueField (g (f x))) (Y.residueField (f x))
      (X.residueField x) := IsScalarTower.of_algebraMap_eq fun z ↦ by
    change ((f ≫ g).residueFieldMap x).hom z =
      (f.residueFieldMap x).hom ((g.residueFieldMap (f x)).hom z)
    exact congrArg (fun k ↦ k.hom z) (Scheme.residueFieldMap_comp f g x)
  have hadd := trdeg_add_eq (Z.residueField (g (f x))) (Y.residueField (f x))
    (A := X.residueField x)
  refine (hasResidueFieldTranscendenceDegree_ofSchemeHom_iff (f ≫ g) x (r + s)).mpr ?_
  change Cardinal.toENat (Algebra.trdeg (Z.residueField (g (f x))) (X.residueField x)) = r + s
  rw [← hadd, map_add,
    (hasResidueFieldTranscendenceDegree_ofSchemeHom_iff g (f x) s).mp hs,
    (hasResidueFieldTranscendenceDegree_ofSchemeHom_iff f x r).mp hr, add_comm]

end MorphismOfGerms

/-! ### The dimension formula -/

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of algebraic spaces has a relative dimension at every point of its source. -/
theorem exists_hasRelativeDimensionAt (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (x : points B S hS F) :
    ∃ d : ℕ∞, HasRelativeDimensionAt d B S hS f x := by
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hF hG f x
  let f₀ := (BigFppfOver.toScheme B S hS).map c.h
  let z := c.sourcePoint B S hS
  have hne := topologicalKrullDimAt_ne_bot (f₀.asFiber z)
  refine ⟨(topologicalKrullDimAt (f₀.fiber (f₀ z)) (f₀.asFiber z)).unbot hne, ?_⟩
  refine (holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS (@HasFiberDimensionAt.{u} _)
    (fiberDimensionAt_isEtaleLocalOnSourceAndTarget _) f x c).2 ?_
  rw [hasFiberDimensionAt_ofSchemeHom_iff, WithBot.coe_unbot]

/-- Let `f` be a morphism of algebraic spaces that is locally of finite type. The relative dimension
of `f` at a point is the dimension of the local ring of the fibre there plus the transcendence
degree of the point over its image. -/
@[stacks 04NQ]
theorem relativeDimensionAt_eq_fiberLocalRingDimension_add_transcendenceDegreeAt
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (f : F ⟶ G) (x : points B S hS F) (hf : IsLocallyOfFiniteType B S hS f)
    (d e r : ℕ∞) (hd : HasRelativeDimensionAt d B S hS f x)
    (he : HasFiberLocalRingDimension e B S hS hF hG f x)
    (hr : HasTranscendenceDegreeAt B S hS f x r) : d = e + r := by
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hF hG f x
  let f₀ := (BigFppfOver.toScheme B S hS).map c.h
  let u := c.sourcePoint B S hS
  have : LocallyOfFiniteType f₀ :=
    hf c.U c.V c.a c.b c.h c.a_etale c.b_etale c.comm
  let _ : Algebra (((BigFppfOver.toScheme B S hS).obj c.V).residueField (f₀ u))
      (((BigFppfOver.toScheme B S hS).obj c.U).residueField u) :=
    (f₀.residueFieldMap u).hom.toAlgebra
  have hdim : topologicalKrullDimAt (f₀.fiber (f₀ u)) (f₀.asFiber u) = (d : WithBot ℕ∞) :=
    (hasFiberDimensionAt_ofSchemeHom_iff f₀ u d).mp (hd c)
  have hloc : ringKrullDim ((f₀.fiber (f₀ u)).presheaf.stalk (f₀.asFiber u)) =
      (e : WithBot ℕ∞) :=
    (hasFiberLocalRingDimension_ofSchemeHom_iff f₀ u e).mp (he c)
  have htr : Cardinal.toENat (Algebra.trdeg
      (((BigFppfOver.toScheme B S hS).obj c.V).residueField (f₀ u))
      (((BigFppfOver.toScheme B S hS).obj c.U).residueField u)) = r :=
    (MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff f₀ u r).mp (hr c)
  have hformula := topologicalKrullDimAt_fiber_eq_ringKrullDim_stalk_add_trdeg f₀ u
  rw [hdim, hloc, htr] at hformula
  exact_mod_cast hformula

/-- The transcendence degree of a point `p` of a scheme `U` over its image under a morphism `U ⟶ V`,
taken for algebraic spaces, is that of the residue fields. -/
private theorem hasTranscendenceDegreeAt_yoneda_map_iff {U V : BigFppfOver B S hS} (α : U ⟶ V)
    (p : FieldValuedPoint B S hS (yoneda.obj U)) (d : ℕ∞) :
    HasTranscendenceDegreeAt B S hS (yoneda.map α) (p.class B S hS (yoneda.obj U)) d ↔
      MorphismOfGerms.HasResidueFieldTranscendenceDegree d (MorphismOfGerms.ofSchemeHom
        ((BigFppfOver.toScheme B S hS).map α) (schemePoint B S hS U p)) :=
  holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS
    (@MorphismOfGerms.HasResidueFieldTranscendenceDegree.{u} d)
    (MorphismOfGerms.residueFieldTranscendenceDegree_isEtaleLocalOnSourceAndTarget d)
    (yoneda.map α) (p.class B S hS (yoneda.obj U))
    (etaleChartAtPointOfId B S hS U V α p (IsLocalRing.closedPoint p.carrier))

/-- Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces. The transcendence degree of a
point `x` of `X` over its image in `Z` is the sum of those of `x` over `f x` and of `f x` over `g (f
x)`. -/
@[stacks 04NR "part (3): additivity of the transcendence degree"]
theorem hasTranscendenceDegreeAt_comp {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z) (x : points B S hS X)
    (r s : ℕ∞) (hr : HasTranscendenceDegreeAt B S hS f x r)
    (hs : HasTranscendenceDegreeAt B S hS g (pointsMap B S hS X f x) s) :
    HasTranscendenceDegreeAt B S hS (f ≫ g) x (r + s) := by
  obtain ⟨U, V, W, a, b, c, α, β, u, v, w, _, _, _, _, _, _, _, _, _, hαu, _, _, _,
    _, _, _, htα, htβ, htcomp⟩ :=
    exists_compatible_etale_charts_comp B S hS hX hY hZ f g x
  obtain ⟨p, rfl⟩ := Quot.exists_rep u
  subst hαu
  have hβ := (hasTranscendenceDegreeAt_yoneda_map_iff B S hS β
    (FieldValuedPoint.map B S hS (yoneda.obj U) (yoneda.map α) p) s).1 ((htβ s).mp hs)
  rw [schemePoint_map_yoneda] at hβ
  refine (htcomp (r + s)).mpr ((hasTranscendenceDegreeAt_yoneda_map_iff B S hS (α ≫ β) p _).2 ?_)
  rw [Functor.map_comp]
  exact MorphismOfGerms.hasResidueFieldTranscendenceDegree_comp_ofSchemeHom _ _ _ r s
    ((hasTranscendenceDegreeAt_yoneda_map_iff B S hS α p r).1 ((htα r).mp hr)) hβ

/-! ### Base change -/

/-- An étale chart of a morphism with a point `r` of its source, as a chart at the image of `r`. -/
private def etaleChartAtPointOfClass {f : F ⟶ G} {x : points B S hS F} {U V : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ G} {h : U ⟶ V}
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hcomm : yoneda.map h ≫ b = a ≫ f) (r : FieldValuedPoint B S hS (yoneda.obj U))
    (hr : pointsMap B S hS (yoneda.obj U) a (r.class B S hS (yoneda.obj U)) = x) :
    EtaleChartAtPoint B S hS f x where
  U := U
  V := V
  a := a
  b := b
  h := h
  a_etale := ha
  b_etale := hb
  comm := hcomm
  representative := r
  point := IsLocalRing.closedPoint r.carrier
  maps_to := hr

/-- A cartesian square of algebraic spaces with sides `f` and `f'` has étale charts of `f` and of
`f'` whose chart morphisms form a cartesian square of schemes, the chart of the source of `f'` being
surjective on points. -/
private theorem exists_etaleCharts_of_isPullback {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX : IsAlgebraicSpace B S hS X) (hY' : IsAlgebraicSpace B S hS Y')
    (hY : IsAlgebraicSpace B S hS Y) :
    let P := (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
    ∃ (U V U' V' : BigFppfOver B S hS) (h : U ⟶ V) (h' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V)
      (a : yoneda.obj U ⟶ X) (b : yoneda.obj V ⟶ Y) (a' : yoneda.obj U' ⟶ X')
      (b' : yoneda.obj V' ⟶ Y'),
      IsPullback ((BigFppfOver.toScheme B S hS).map p) ((BigFppfOver.toScheme B S hS).map h')
          ((BigFppfOver.toScheme B S hS).map h) ((BigFppfOver.toScheme B S hS).map q) ∧
        (P a ∧ P b ∧ yoneda.map h ≫ b = a ≫ f) ∧
        (P a' ∧ P b' ∧ yoneda.map h' ≫ b' = a' ≫ f') ∧ a' ≫ g' = yoneda.map p ≫ a ∧
        Function.Surjective (pointsMap B S hS (yoneda.obj U') a') := by
  intro P
  have _ : P.IsStableUnderBaseChange := MorphismProperty.relative_isStableUnderBaseChange _
  have _ := isMultiplicative_presheaf_etale B S hS
  obtain ⟨U, V, U', V', p, q, pU, pV', v, a, b, c, hcharts, hap, _, hcX, hcY,
      _, hv, _, ha, _, hb, hcSurj, hc⟩ :=
    exists_compatible_etale_charts B S hS
      (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
      (ObjectProperty.homMk g : (⟨Y', hY'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
  simp only [ObjectProperty.homMk_hom] at hap hcX hcY
  have hsurj := ((presheafSurjective_iff_isSurjective_yoneda B S hS (pullback f g)
    (isAlgebraicSpace_pullback B S hS f g hX hY' hY) U' c).mp hcSurj)
  have hsnd {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (k : Z ⟶ Y) : P (pullback.snd v k) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback v k) hv
  refine ⟨U, V, U', V', p, pV', pU, q, a ≫ pullback.snd v f, v, c ≫ sq.isoPullback.inv,
    b ≫ pullback.snd v g, hcharts, ⟨P.comp_mem _ _ ha (hsnd f), hv, ?_⟩,
    ⟨MorphismProperty.RespectsIso.postcomp P _ c hc, P.comp_mem _ _ hb (hsnd g), ?_⟩, ?_, ?_⟩
  · rw [← hap, Category.assoc, Category.assoc, pullback.condition]
  · rw [Category.assoc, sq.isoPullback_inv_snd, hcY]
  · rw [Category.assoc, sq.isoPullback_inv_fst, hcX]
  · rw [pointsMap_comp]
    exact (pointsMap_surjective_of_isIso B S hS sq.isoPullback.inv).comp hsurj

/-- Let `f' : X' ⟶ Y'` be the base change of a morphism `f : X ⟶ Y` of algebraic spaces that is
locally of finite type, and let `x'` be a point of `X'`. There are pointed étale charts of `f` at
the image of `x'` and of `f'` at `x'` whose chart morphisms form a cartesian square of schemes over
the given square, compatible with the chosen points. -/
theorem exists_etaleChartAtPoint_pair_of_isPullback
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX : IsAlgebraicSpace B S hS X) (hY' : IsAlgebraicSpace B S hS Y')
    (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyOfFiniteType B S hS f) (x' : points B S hS X') :
    ∃ (c : EtaleChartAtPoint B S hS f (pointsMap B S hS X' g' x'))
        (c' : EtaleChartAtPoint B S hS f' x') (pU : c'.U ⟶ c.U) (q : c'.V ⟶ c.V),
      IsPullback ((BigFppfOver.toScheme B S hS).map pU)
          ((BigFppfOver.toScheme B S hS).map c'.h)
          ((BigFppfOver.toScheme B S hS).map c.h)
          ((BigFppfOver.toScheme B S hS).map q) ∧
        LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map c.h) ∧
        c.sourcePoint B S hS =
          (BigFppfOver.toScheme B S hS).map pU (c'.sourcePoint B S hS) ∧
        c'.a ≫ g' = yoneda.map pU ≫ c.a := by
  obtain ⟨U, V, U', V', h, h', p, q, a, b, a', b', hsq, ⟨ha, hb, hab⟩, ⟨ha', hb', hab'⟩, hp, hs⟩ :=
    exists_etaleCharts_of_isPullback B S hS sq hX hY' hY
  obtain ⟨z, rfl⟩ := hs x'
  obtain ⟨r, rfl⟩ := Quot.exists_rep z
  refine ⟨etaleChartAtPointOfClass B S hS ha hb hab
      (FieldValuedPoint.map B S hS (yoneda.obj U') (yoneda.map p) r) ?_,
    etaleChartAtPointOfClass B S hS ha' hb' hab' r rfl, p, q, hsq, hf U V a b h ha hb hab,
    schemePoint_map_yoneda B S hS p r, hp⟩
  have h := congrArg (fun k ↦ pointsMap B S hS _ k (r.class B S hS _)) hp.symm
  exact (pointsMap_comp_apply B S hS (yoneda.map p) a _).symm.trans
    (h.trans (pointsMap_comp_apply B S hS a' g' _))

/-- Let `f'` be the base change of a morphism `f` of algebraic spaces that is locally of finite
type. The relative dimension of `f'` at a point is the relative dimension of `f` at its image. -/
@[stacks 04NS "part (1): invariance of the relative dimension under base change"]
theorem hasRelativeDimensionAt_iff_of_isPullback {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX : IsAlgebraicSpace B S hS X) (hY' : IsAlgebraicSpace B S hS Y')
    (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyOfFiniteType B S hS f) (x' : points B S hS X') (d : ℕ∞) :
    HasRelativeDimensionAt d B S hS f (pointsMap B S hS X' g' x') ↔
      HasRelativeDimensionAt d B S hS f' x' := by
  obtain ⟨c, c', pU, q, hsq, hft, hpoint, -⟩ :=
    exists_etaleChartAtPoint_pair_of_isPullback B S hS sq hX hY' hY hf x'
  have _ : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map c.h) := hft
  have hfiber := topologicalKrullDimAt_fiber_eq_of_isPullback hsq (c'.sourcePoint B S hS)
  change HoldsOnEveryEtaleChartAtPoint B S hS (@HasFiberDimensionAt.{u} d) f
      (pointsMap B S hS X' g' x') ↔
    HoldsOnEveryEtaleChartAtPoint B S hS (@HasFiberDimensionAt.{u} d) f' x'
  rw [holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS (@HasFiberDimensionAt.{u} d)
      (fiberDimensionAt_isEtaleLocalOnSourceAndTarget d) f _ c,
    holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS (@HasFiberDimensionAt.{u} d)
      (fiberDimensionAt_isEtaleLocalOnSourceAndTarget d) f' x' c',
    hasFiberDimensionAt_ofSchemeHom_iff ((BigFppfOver.toScheme B S hS).map c.h)
      (c.sourcePoint B S hS) d,
    hasFiberDimensionAt_ofSchemeHom_iff ((BigFppfOver.toScheme B S hS).map c'.h)
      (c'.sourcePoint B S hS) d, hpoint, hfiber]

/-- Let `f'` be the base change of a morphism `f` that is locally of finite type. The sum of the
dimension of the local ring of the fibre and of the transcendence degree is the same for `f'` at a
point and for `f` at its image. -/
private theorem fiberLocalRingDimension_add_transcendenceDegreeAt_eq_of_isPullback
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyOfFiniteType B S hS f) (x' : points B S hS X') (e r e' r' : ℕ∞)
    (he : HasFiberLocalRingDimension e B S hS hX hY f (pointsMap B S hS X' g' x'))
    (hr : HasTranscendenceDegreeAt B S hS f (pointsMap B S hS X' g' x') r)
    (he' : HasFiberLocalRingDimension e' B S hS hX' hY' f' x')
    (hr' : HasTranscendenceDegreeAt B S hS f' x' r') :
    e + r = e' + r' := by
  have hf' : IsLocallyOfFiniteType B S hS f' :=
    isLocallyOfFiniteType_of_isPullback' B S hS hX' hX hY' hY sq hf
  obtain ⟨d, hd⟩ := exists_hasRelativeDimensionAt B S hS hX hY f (pointsMap B S hS X' g' x')
  have hd' : HasRelativeDimensionAt d B S hS f' x' :=
    (hasRelativeDimensionAt_iff_of_isPullback B S hS sq hX hY' hY hf x' d).1 hd
  rw [← relativeDimensionAt_eq_fiberLocalRingDimension_add_transcendenceDegreeAt B S hS hX hY
      f (pointsMap B S hS X' g' x') hf d e r hd he hr,
    ← relativeDimensionAt_eq_fiberLocalRingDimension_add_transcendenceDegreeAt B S hS hX' hY'
      f' x' hf' d e' r' hd' he' hr']

/-- Let `f` be a morphism of algebraic spaces that is locally of finite type. The transcendence
degree of a point over its image is finite. -/
private theorem transcendenceDegreeAt_ne_top (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f)
    (x : points B S hS F) (r : ℕ∞) (hr : HasTranscendenceDegreeAt B S hS f x r) : r ≠ ⊤ := by
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hF hG f x
  have _ : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map c.h) :=
    hf c.U c.V c.a c.b c.h c.a_etale c.b_etale c.comm
  obtain ⟨m, hm⟩ := MorphismOfGerms.exists_natCast_hasResidueFieldTranscendenceDegree
    ((BigFppfOver.toScheme B S hS).map c.h) (c.sourcePoint B S hS)
  rw [MorphismOfGerms.hasResidueFieldTranscendenceDegree_unique (hr c) hm]
  exact ENat.natCast_ne_top m

/-- Let `f'` be the base change of a morphism `f` that is locally of finite type. The transcendence
degree of a point for `f'` is at most that of its image for `f`. -/
private theorem hasTranscendenceDegreeAt_le_of_isPullback
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX : IsAlgebraicSpace B S hS X) (hY' : IsAlgebraicSpace B S hS Y')
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsLocallyOfFiniteType B S hS f)
    (x' : points B S hS X') {r r' : ℕ∞}
    (hr : HasTranscendenceDegreeAt B S hS f (pointsMap B S hS X' g' x') r)
    (hr' : HasTranscendenceDegreeAt B S hS f' x' r') : r' ≤ r := by
  obtain ⟨c, c', pU, q, hsq, hft, hpoint, -⟩ :=
    exists_etaleChartAtPoint_pair_of_isPullback B S hS sq hX hY' hY hf x'
  let T := BigFppfOver.toScheme B S hS
  have _ : LocallyOfFiniteType (T.map c.h) := hft
  have hrc : MorphismOfGerms.HasResidueFieldTranscendenceDegree r
      (MorphismOfGerms.ofSchemeHom (T.map c.h) (T.map pU (c'.sourcePoint B S hS))) :=
    hpoint ▸ hr c
  let _ := ((T.map c.h).residueFieldMap (T.map pU (c'.sourcePoint B S hS))).hom.toAlgebra
  let _ := ((T.map c'.h).residueFieldMap (c'.sourcePoint B S hS)).hom.toAlgebra
  rw [← (MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff _ _ r).1 hrc,
    ← (MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff _ _ r').1 (hr' c')]
  exact OrderHomClass.mono Cardinal.toENat
    (trdeg_residueField_le_of_baseChange hsq (c'.sourcePoint B S hS))

/-- Let `f'` be the base change of a morphism `f` that is locally of finite type, let `x'` be a
point of the source of `f'` and `x` its image. There is `n ≥ 0` by which the dimension of the local
ring of the fibre is larger at `x'` than at `x` and the transcendence degree is smaller. -/
@[stacks 04NS "part (2)"]
theorem exists_fiberLocalRingDimension_add_eq_of_isPullback
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyOfFiniteType B S hS f) (x' : points B S hS X') (e r e' r' : ℕ∞)
    (he : HasFiberLocalRingDimension e B S hS hX hY f (pointsMap B S hS X' g' x'))
    (hr : HasTranscendenceDegreeAt B S hS f (pointsMap B S hS X' g' x') r)
    (he' : HasFiberLocalRingDimension e' B S hS hX' hY' f' x')
    (hr' : HasTranscendenceDegreeAt B S hS f' x' r') :
    ∃ n : ℕ∞, e + n = e' ∧ r' + n = r := by
  have hf' : IsLocallyOfFiniteType B S hS f' :=
    isLocallyOfFiniteType_of_isPullback' B S hS hX' hX hY' hY sq hf
  obtain ⟨n, hn⟩ := exists_add_of_le
    (hasTranscendenceDegreeAt_le_of_isPullback B S hS sq hX hY' hY hf x' hr hr')
  have hsum := fiberLocalRingDimension_add_transcendenceDegreeAt_eq_of_isPullback B S hS sq
    hX' hX hY' hY hf x' e r e' r' he hr he' hr'
  have hcancel : e + n + r' = e' + r' := by
    rw [add_right_comm, add_assoc, ← hn, hsum]
  exact ⟨n, WithTop.add_right_cancel
    (transcendenceDegreeAt_ne_top B S hS hX' hY' f' hf' x' r' hr') hcancel, hn.symm⟩

/-- Let `f'` be the base change of a morphism `f` that is locally of finite type. The transcendence
degree of a point for `f'` is at most that of its image for `f`. -/
@[stacks 04NS "part (2): the transcendence degree does not increase"]
theorem transcendenceDegreeAt_le_of_isPullback
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyOfFiniteType B S hS f) (x' : points B S hS X') (e r e' r' : ℕ∞)
    (he : HasFiberLocalRingDimension e B S hS hX hY f (pointsMap B S hS X' g' x'))
    (hr : HasTranscendenceDegreeAt B S hS f (pointsMap B S hS X' g' x') r)
    (he' : HasFiberLocalRingDimension e' B S hS hX' hY' f' x')
    (hr' : HasTranscendenceDegreeAt B S hS f' x' r') : r' ≤ r := by
  obtain ⟨n, -, hn⟩ :=
    exists_fiberLocalRingDimension_add_eq_of_isPullback
      B S hS sq hX' hX hY' hY hf x' e r e' r' he hr he' hr'
  exact hn ▸ le_self_add

attribute [local instance] pointTopology

/-! ### The locally quasi-finite part -/

/-- The relative dimension at a point does not change if the source is replaced by an open subspace
that contains the point. -/
private theorem hasRelativeDimensionAt_iff_of_isOpenSubspace
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (U : Subfunctor X) (hU : IsOpenSubspace B S hS U)
    (f : X ⟶ Y) (x' : points B S hS U.toFunctor) (d : ℕ∞) :
    HasRelativeDimensionAt d B S hS f (pointsMap B S hS U.toFunctor U.ι x') ↔
      HasRelativeDimensionAt d B S hS (U.ι ≫ f) x' := by
  refine ⟨fun hdim c ↦ hdim (etaleChartAtPointOfOpenSubspace B S hS U hU f c), fun hdim ↦ ?_⟩
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hU.1 hY (U.ι ≫ f) x'
  exact (holdsOnEveryEtaleChartAtPoint_iff_some B S hS (@HasFiberDimensionAt.{u} d)
    (fiberDimensionAt_isEtaleLocalOnSourceAndTarget d) hX hY f
    (pointsMap B S hS U.toFunctor U.ι x')).2
    ⟨etaleChartAtPointOfOpenSubspace B S hS U hU f c, hdim c⟩

/-- The open subset of `|F|` that corresponds to an open subspace `U` is the image of `|U|`. -/
private theorem coe_openSubspacesOrderIso (hF : IsAlgebraicSpace B S hS F)
    (U : {U : Subfunctor F // IsOpenSubspace B S hS U}) :
    ((openSubspacesOrderIso B S hS F hF U : TopologicalSpace.Opens (points B S hS F)) :
        Set (points B S hS F)) =
      Set.range (pointsMap B S hS U.1.toFunctor U.1.ι) :=
  openSubspacesOrderIso_apply B S hS F hF U

/-- The open subspace of points of relative dimension `0` of a morphism `f : F ⟶ G` of algebraic
spaces that is locally of finite type. -/
@[stacks 04NW "the canonical open subspace"]
noncomputable def locallyQuasiFinitePart (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f) :
    {U : Subfunctor F // IsOpenSubspace B S hS U} :=
  (openSubspacesOrderIso B S hS F hF).symm
    ⟨{x | ∃ d : ℕ∞, d ≤ (0 : ℕ∞) ∧ HasRelativeDimensionAt d B S hS f x},
      isOpen_setOf_hasRelativeDimensionAt_le B S hS hF hG f hf 0⟩

/-- A point lies in the locally quasi-finite part of `f` if and only if `f` has relative dimension
`0` there. -/
@[stacks 04NW "the points of the canonical open subspace"]
theorem mem_range_pointsMap_locallyQuasiFinitePart_iff (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f)
    (x : points B S hS F) :
    x ∈ Set.range (pointsMap B S hS (locallyQuasiFinitePart B S hS hF hG f hf).1.toFunctor
        (locallyQuasiFinitePart B S hS hF hG f hf).1.ι) ↔
      HasRelativeDimensionAt 0 B S hS f x := by
  have hrange : Set.range (pointsMap B S hS
      (locallyQuasiFinitePart B S hS hF hG f hf).1.toFunctor
      (locallyQuasiFinitePart B S hS hF hG f hf).1.ι) =
      {x | ∃ d : ℕ∞, d ≤ (0 : ℕ∞) ∧ HasRelativeDimensionAt d B S hS f x} := by
    simpa only [locallyQuasiFinitePart, OrderIso.apply_symm_apply] using
      (openSubspacesOrderIso_apply B S hS F hF
        (locallyQuasiFinitePart B S hS hF hG f hf)).symm
  rw [hrange]
  refine ⟨fun ⟨d, hd, hdim⟩ ↦ ?_, fun hdim ↦ ⟨0, le_rfl, hdim⟩⟩
  simpa only [le_antisymm hd bot_le] using hdim

/-- A morphism is locally quasi-finite on its locally quasi-finite part. -/
@[stacks 04NW "local quasi-finiteness of the restriction"]
theorem isLocallyQuasiFinite_locallyQuasiFinitePart (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f) :
    IsLocallyQuasiFinite B S hS ((locallyQuasiFinitePart B S hS hF hG f hf).1.ι ≫ f) := by
  set U := locallyQuasiFinitePart B S hS hF hG f hf with hU
  have hft : IsLocallyOfFiniteType B S hS (U.1.ι ≫ f) :=
    isLocallyOfFiniteType_comp B S hS U.2.1 hF hG U.1.ι f
      (isLocallyOfFiniteType_of_isEtale B S hS hF (isEtale_ι_of_isOpenSubspace U.2)) hf
  refine (isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero B S hS
    (U.1.ι ≫ f) hft).2 fun x' ↦ ?_
  exact (hasRelativeDimensionAt_iff_of_isOpenSubspace B S hS hF hG U.1 U.2 f x' 0).1
    ((mem_range_pointsMap_locallyQuasiFinitePart_iff B S hS hF hG f hf _).1 ⟨x', rfl⟩)

/-- An open subspace on which `f` is locally quasi-finite is contained in the locally quasi-finite
part of `f`. -/
@[stacks 04NW "maximality of the canonical open subspace"]
theorem le_locallyQuasiFinitePart (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f)
    (U : {U : Subfunctor F // IsOpenSubspace B S hS U})
    (hU : IsLocallyQuasiFinite B S hS (U.1.ι ≫ f)) :
    U ≤ locallyQuasiFinitePart B S hS hF hG f hf := by
  have hft : IsLocallyOfFiniteType B S hS (U.1.ι ≫ f) :=
    isLocallyOfFiniteType_comp B S hS U.2.1 hF hG U.1.ι f
      (isLocallyOfFiniteType_of_isEtale B S hS hF (isEtale_ι_of_isOpenSubspace U.2)) hf
  have hdim := (isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero B S hS
    (U.1.ι ≫ f) hft).1 hU
  have hle : ((openSubspacesOrderIso B S hS F hF) U : Set (points B S hS F)) ⊆
      ((openSubspacesOrderIso B S hS F hF)
        (locallyQuasiFinitePart B S hS hF hG f hf) : Set (points B S hS F)) := by
    rw [coe_openSubspacesOrderIso, coe_openSubspacesOrderIso]
    rintro x ⟨x', rfl⟩
    exact (mem_range_pointsMap_locallyQuasiFinitePart_iff B S hS hF hG f hf _).2
      ((hasRelativeDimensionAt_iff_of_isOpenSubspace B S hS hF hG U.1 U.2 f x' 0).2 (hdim x'))
  exact (openSubspacesOrderIso B S hS F hF).le_iff_le.mp hle

/-- Let `f'` be the base change of a morphism `f` that is locally of finite type. The locally
quasi-finite part of `f'` is the inverse image of that of `f`. See also [SGA, 3 V 7.4]. -/
@[stacks 04NW "compatibility with arbitrary base change"]
theorem locallyQuasiFinitePart_preimage_of_isPullback
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyOfFiniteType B S hS f) :
    ∃ hf' : IsLocallyOfFiniteType B S hS f',
      (locallyQuasiFinitePart B S hS hX' hY' f' hf').1 =
        (locallyQuasiFinitePart B S hS hX hY f hf).1.preimage g' := by
  have hf' : IsLocallyOfFiniteType B S hS f' :=
    isLocallyOfFiniteType_of_isPullback' B S hS hX' hX hY' hY sq hf
  have hiso : locallyQuasiFinitePart B S hS hX' hY' f' hf' =
      ⟨(locallyQuasiFinitePart B S hS hX hY f hf).1.preimage g',
        isOpenSubspace_preimage B S hS g' (locallyQuasiFinitePart B S hS hX hY f hf).1 hX hX'
          (locallyQuasiFinitePart B S hS hX hY f hf).2⟩ := by
    refine (openSubspacesOrderIso B S hS X' hX').injective (TopologicalSpace.Opens.ext ?_)
    rw [coe_openSubspacesOrderIso, coe_openSubspacesOrderIso]
    ext x'
    rw [mem_range_pointsMap_locallyQuasiFinitePart_iff,
      mem_pointsRange_preimage_iff,
      mem_range_pointsMap_locallyQuasiFinitePart_iff,
      hasRelativeDimensionAt_iff_of_isPullback B S hS sq hX hY' hY hf x' 0]
  exact ⟨hf', congrArg Subtype.val hiso⟩

end Space

end AlgebraicGeometry

end
