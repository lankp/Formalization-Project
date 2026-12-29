/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendingFiniteTypeLimitImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceRange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartNoetherianSituation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties

/-!
# Stacks 0CP9: the limit of the system of scheme-theoretic images

Let `B = lim_i B_i` be the limit of a directed inverse system of Noetherian algebraic spaces
over a scheme `S` with affine transition morphisms — an
`AlgebraicGeometry.Space.NoetherianLimitSystem`, Stacks 0CP6 — and let `G` be a diagram

```
X ⟶ W
↓    ↓
B ⟶ B_i
```

as in Stacks 0CP8, that is, an `AlgebraicGeometry.Space.GoodDiagram`. For a stage `i' ≥ i` let
`X_{i'}` be the scheme-theoretic image of `X ⟶ B_{i'} ×_{B_i} W`. Stacks 0CP9 asserts that the
canonical cone from `X` to the inverse system of the `X_{i'}` is a limit cone.

By `AlgebraicGeometry.Space.GoodDiagram.nonempty_isLimit_imageCone_iff` that assertion is
equivalent to the single inclusion of subfunctors of `B ×_{B_i} W`

`imageInter G ≤ Subfunctor.range G.induced`,

where `AlgebraicGeometry.Space.GoodDiagram.imageInter` is the intersection, over the stages
above `i`, of the inverse images of the `X_{i'}`. This file proves that inclusion, hence
Stacks 0CP9.

The argument is the one of the Stacks project, and of its scheme analogue Stacks 0CNQ. Since
the model `W ⟶ B_i` is of finite type and `B_i` is Noetherian, `W` is quasi-compact, so it has
a single affine étale surjective chart `U₀ ⟶ W`. Base changing it gives an affine étale
surjective chart `B ×_{B_i} U₀ ⟶ B ×_{B_i} W` of the base-changed model, and affine étale
charts `B_{i'} ×_{B_i} U₀ ⟶ B_{i'} ×_{B_i} W` of its base changes to the later stages; the
first is the limit of the others, which is
`AlgebraicGeometry.Space.AffineChartSystem.LimitBridge`, Stacks 07SF. Membership in the closed
subspace `X ⊆ B ×_{B_i} W` is local on `B ×_{B_i} W` by
`AlgebraicGeometry.Space.mem_obj_of_surjective_etale`, so it may be tested on that chart, where
it is the inclusion of the ideal sheaf of `X ×_{B ×_{B_i} W} (B ×_{B_i} U₀)` into the kernel of
the point, by `AlgebraicGeometry.Space.mem_obj_iff_exists_comp` and
`AlgebraicGeometry.Space.exists_comp_eq_of_ker_le`. The chart is affine and is a cofiltered
limit of the affine charts of the stages, so every regular function on it is pulled back from
one of those; and on the chart of a stage the ideal of `X_{i'}` is, by Stacks 082Z, the ideal of
functions vanishing on the chart of `X`, which the point kills precisely because it lies in
`X_{i'}`.

## Main results

* `AlgebraicGeometry.Space.ker_le_of_mem_schemeTheoreticImageSubfunctor`: a regular function
  killed by a morphism of the site is killed by every point of its scheme-theoretic image.
* `AlgebraicGeometry.Space.isQuasiCompact_of_isAffineHom'`: an affine morphism of algebraic
  spaces over `S` is quasi-compact.

## Implementation notes

Two hypotheses appear that `AlgebraicGeometry.Space.GoodDiagram` does not record. The first is
that `X` is an algebraic space over `S`, which is part of Situation 0CP6 and is needed for the
range of `X ⟶ B ×_{B_i} W` to be a closed *subspace*; the structure only asks that the morphism
be a closed immersion, which does not by itself make `X` a sheaf. The second is that the index
type is small for the site, `#I < B.cutoff.ord.cof`; it is a hypothesis of
`AlgebraicGeometry.Space.NoetherianLimitSystem.chartLimitBridge`, which constructs the limit of
the system of affine charts inside the site, and it is the only hypothesis of the statement
proved here that is not present in the source. It is therefore recorded in the clause string of
the `@[stacks 0CP9]` attribute.

The charts of the base-changed models are `CategoryTheory.Limits.pullback.lift` of the two
projections of a chart of the chart system, so that they are morphisms into the *chosen* fibre
products `B_{i'} ×_{B_i} W` that the image system is built from; `IsPullback.of_right` and
`IsPullback.of_bot` then identify them as the base changes of the chosen chart of the model and
as a cofiltered limit.

## References

* [Stacks Project, Tag 0CP6](https://stacks.math.columbia.edu/tag/0CP6)
* [Stacks Project, Tag 0CP8](https://stacks.math.columbia.edu/tag/0CP8)
* [Stacks Project, Tag 0CP9](https://stacks.math.columbia.edu/tag/0CP9)
* [Stacks Project, Tag 0CNQ](https://stacks.math.columbia.edu/tag/0CNQ)
* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry

/-! ### Filtered colimits of commutative rings -/

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Scheme-theoretic images of morphisms of the site -/

/-- The scheme-theoretic image of a morphism of schemes underlying a morphism of the site is
again an object of the site: it is a closed subscheme of the target, hence no larger. -/
theorem exists_schemeImage_site' {A V : BigFppfOver B S hS} (f : A ⟶ V) :
    ∃ (R : BigFppfOver B S hS) (q : R ⟶ V) (l : A ⟶ R),
      ∃ e : (BigFppfOver.toScheme B S hS).obj R ≅
          ((BigFppfOver.toScheme B S hS).map f).image,
        (BigFppfOver.toScheme B S hS).map q =
            e.hom ≫ ((BigFppfOver.toScheme B S hS).map f).imageι ∧
          l ≫ q = f := by
  classical
  have hI : B.Contains ((BigFppfOver.toScheme B S hS).map f).image :=
    lt_of_le_of_lt (Scheme.size_le_of_mono_quasiCompact
      ((BigFppfOver.toScheme B S hS).map f).imageι) V.left.property
  let qI : B.obj hI ⟶ V.left := B.inclusion.preimage (X := B.obj hI) (Y := V.left)
    ((BigFppfOver.toScheme B S hS).map f).imageι
  let lI : A.left ⟶ B.obj hI := B.inclusion.preimage (X := A.left) (Y := B.obj hI)
    ((BigFppfOver.toScheme B S hS).map f).toImage
  have hlI : lI ≫ qI = f.left := by
    refine B.inclusion.map_injective ?_
    rw [B.inclusion.map_comp, B.inclusion.map_preimage (X := A.left) (Y := B.obj hI)
      ((BigFppfOver.toScheme B S hS).map f).toImage,
      B.inclusion.map_preimage (X := B.obj hI) (Y := V.left)
        ((BigFppfOver.toScheme B S hS).map f).imageι]
    change ((BigFppfOver.toScheme B S hS).map f).toImage ≫
      ((BigFppfOver.toScheme B S hS).map f).imageι = (BigFppfOver.toScheme B S hS).map f
    rw [Scheme.Hom.toImage_imageι]
  refine ⟨Over.mk (qI ≫ V.hom), Over.homMk qI, Over.homMk lI (by
    change lI ≫ (qI ≫ V.hom) = A.hom
    rw [← Category.assoc, hlI, f.w]), eqToIso (by rfl), ?_, ?_⟩
  · change B.inclusion.map qI = _
    rw [B.inclusion.map_preimage (X := B.obj hI) (Y := V.left)
      ((BigFppfOver.toScheme B S hS).map f).imageι]
    simp
  · ext
    exact congrArg (fun k => k.hom) hlI

/-! ### Scheme-theoretic images and kernels -/

/-- Two morphisms with the same range have the same scheme-theoretic image. -/
theorem schemeTheoreticImageSubfunctor_congr_range'
    {Y₁ Y₂ Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z)
    (hZ : IsAlgebraicSpace B S hS Z)
    (h : Subfunctor.range f₁ = Subfunctor.range f₂) :
    schemeTheoreticImageSubfunctor B S hS f₁ = schemeTheoreticImageSubfunctor B S hS f₂ :=
  le_antisymm
    (schemeTheoreticImageSubfunctor_le B S hS f₁
      (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f₂ hZ)
      (le_of_eq h |>.trans (range_le_schemeTheoreticImageSubfunctor B S hS f₂)))
    (schemeTheoreticImageSubfunctor_le B S hS f₂
      (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f₁ hZ)
      (le_of_eq h.symm |>.trans (range_le_schemeTheoreticImageSubfunctor B S hS f₁)))

/-- **A regular function killed by a morphism of the site is killed by every point of its
scheme-theoretic image.** The scheme-theoretic image of `yoneda.map g` is contained in the
closed subspace cut out by the scheme-theoretic image of the underlying morphism of schemes,
so a point of it factors through that closed subscheme, whose ideal sheaf is the kernel of
`g`. -/
theorem ker_le_of_mem_schemeTheoreticImageSubfunctor {A V T : BigFppfOver B S hS}
    (g : A ⟶ V) (t : T ⟶ V)
    (ht : t ∈ (schemeTheoreticImageSubfunctor B S hS (yoneda.map g)).obj (op T)) :
    ((BigFppfOver.toScheme B S hS).map g).ker ≤
      ((BigFppfOver.toScheme B S hS).map t).ker := by
  obtain ⟨R, q, l, e, hq, hlq⟩ := exists_schemeImage_site' B S hS g
  have hqc : AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map q) := by
    rw [hq]; infer_instance
  have hZ : IsClosedSubspace B S hS (Subfunctor.range (yoneda.map q)) :=
    AlgebraicGeometry.Space.isClosedSubspace_range_yoneda_map B S hS q hqc
  have hle : schemeTheoreticImageSubfunctor B S hS (yoneda.map g) ≤
      Subfunctor.range (yoneda.map q) := by
    refine schemeTheoreticImageSubfunctor_le B S hS (yoneda.map g) hZ ?_
    rw [← hlq, yoneda.map_comp]
    exact Subfunctor.range_comp_le _ _
  obtain ⟨r, hr⟩ := hle (op T) ht
  change r ≫ q = t at hr
  have hfac : ((BigFppfOver.toScheme B S hS).map r ≫ e.hom) ≫
      ((BigFppfOver.toScheme B S hS).map g).imageι =
      (BigFppfOver.toScheme B S hS).map t := by
    rw [Category.assoc, ← hq, ← Functor.map_comp, hr]
  calc ((BigFppfOver.toScheme B S hS).map g).ker
      = ((BigFppfOver.toScheme B S hS).map g).imageι.ker :=
        (Scheme.IdealSheafData.ker_subschemeι _).symm
    _ ≤ (((BigFppfOver.toScheme B S hS).map r ≫ e.hom) ≫
          ((BigFppfOver.toScheme B S hS).map g).imageι).ker :=
        Scheme.Hom.le_ker_comp _ _
    _ = ((BigFppfOver.toScheme B S hS).map t).ker := congrArg Scheme.Hom.ker hfac

/-! ### Closed subspaces from closed immersions -/

/-- The range of a closed immersion of presheaves on the big fppf category over `S` whose
source is an algebraic space is a closed subspace of the target. -/
theorem isClosedSubspace_range_of_isClosedImmersion
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ G)
    (hF : IsAlgebraicSpace B S hS F) (hp : IsClosedImmersion B S hS p) :
    IsClosedSubspace B S hS (Subfunctor.range p) := by
  have hmono : Mono p := mono_of_isClosedImmersion B S hS p hp
  refine ⟨isAlgebraicSpace_of_iso B S hS (asIso (Subfunctor.toRange p)) hF, ?_⟩
  have heq : (asIso (Subfunctor.toRange p)).inv ≫ p = (Subfunctor.range p).ι := by
    calc (asIso (Subfunctor.toRange p)).inv ≫ p
        = (asIso (Subfunctor.toRange p)).inv ≫
            (Subfunctor.toRange p ≫ (Subfunctor.range p).ι) := by rw [Subfunctor.toRange_ι]
      _ = (Subfunctor.range p).ι := by simp
  exact heq ▸ MorphismProperty.RespectsIso.precomp
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
    (asIso (Subfunctor.toRange p)).inv p hp

/-! ### Affine morphisms are quasi-compact -/

/-- **An affine morphism of algebraic spaces over `S` is quasi-compact.** By the affine
criterion it is enough that every base change along an affine scheme-valued point of the
target has quasi-compact source, and affineness says that base change is represented by an
affine object of the site. -/
theorem isQuasiCompact_of_isAffineHom' {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hf : IsAffineHom B S hS f) : IsQuasiCompact B S hS f := by
  refine isQuasiCompact_of_isQuasiCompactSpace_pullback_affine B S hS hF hG f ?_
  intro T hTaff h
  obtain ⟨W, p, q, hpb⟩ := hf ⟨T, hTaff⟩ h
  exact isQuasiCompactSpace_of_iso B S hS
    (hpb.flip.isoIsPullback _ _ (IsPullback.of_hasPullback h f))
    (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ W.property)

/-- A base change of an affine morphism of algebraic spaces over `S` is affine. -/
theorem isAffineHom_of_isPullback' {F F' G G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {p : F' ⟶ F} {q : F' ⟶ G'} {f : F ⟶ G} {g : G' ⟶ G}
    (h : IsPullback p q f g) (hf : IsAffineHom B S hS f) : IsAffineHom B S hS q := by
  intro Z z
  obtain ⟨W, b, c, hb⟩ := hf Z (z ≫ g)
  refine ⟨W, h.lift b (yoneda.map c ≫ z) (by simpa only [Category.assoc] using hb.w), c, ?_⟩
  exact IsPullback.of_right (by simpa only [IsPullback.lift_fst] using hb)
    (by simp only [IsPullback.lift_snd]) h

end Space

end AlgebraicGeometry

end
