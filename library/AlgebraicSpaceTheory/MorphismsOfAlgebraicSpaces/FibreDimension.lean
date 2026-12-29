/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FibreDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionCriteria
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiberLocalRingDimensionChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionOpenness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingCovering
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import SchemeTheory.MorphismsOfSchemes.F6Rank128.FiberDimension
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts

/-!
# Morphisms and dimensions of fibres of algebraic spaces

Stacks 04NM attaches three numbers to a point `x` of a morphism `f : X ⟶ Y` of algebraic spaces
over a scheme `S`: the relative dimension of `f` at `x`, the dimension of the local ring of the
fibre of `f` at `x`, and the transcendence degree of `x` over `f x`. This file develops the
basic theory of the first of them: the dimension formula relating the three (Stacks 04NQ), the
behaviour of all three along a composite (Stacks 04NR), the
behaviour of all three under base change (Stacks 04NS), the topology of the
bounded-relative-dimension locus (Stacks 04NT and Stacks 04NU), the characterization of local
quasi-finiteness by relative dimension `0` (Stacks 04NV) and the resulting canonical locally
quasi-finite open subspace of the source (Stacks 04NW), of which Stacks 06LS is a consequence.

## Main definitions

* `AlgebraicGeometry.Space.locallyQuasiFinitePart` is the canonical open subspace of the source
  of a morphism locally of finite type over which that morphism is locally quasi-finite.

## Main results

* `AlgebraicGeometry.Space.exists_hasRelativeDimensionAt`: every point of the source of a
  morphism of algebraic spaces has a relative dimension there.
* `AlgebraicGeometry.Space.hasRelativeDimensionAt_zero_of_dimensionAtPoint_eq_zero`: a morphism
  whose target has subsingleton underlying scheme has relative dimension `0` wherever the source
  has dimension `0`. Stated for the morphism itself rather than for a point of a pullback, which
  is what a space already over the spectrum of a field needs — the pullback form forces an
  identification `X ≅ X ×_{h_T} Spec k` and a `dimensionAtPoint` transport along it.
* `Space.relativeDimensionAt_eq_fiberLocalRingDimension_add_transcendenceDegreeAt` is Stacks
  04NQ: the relative dimension at a point is the dimension of the local ring of the fibre there
  plus the transcendence degree of the point over its image.
* `AlgebraicGeometry.Space.hasRelativeDimensionAt_comp_of_isFlatAt_fibre` is part (2) of Stacks
  04NR: that bound is attained when the morphism of field-valued fibres over the image point is
  flat at a point above the given one;
  `AlgebraicGeometry.Space.hasRelativeDimensionAt_comp_of_isFlatAt` is the special case in which
  the first morphism itself is flat at the point.
* `AlgebraicGeometry.Space.hasTranscendenceDegreeAt_comp` is part (3) of Stacks 04NR: the
  transcendence degree at a point of a composite is the sum of the two transcendence degrees.
* `AlgebraicGeometry.Space.hasRelativeDimensionAt_iff_of_isPullback` is part (1) of Stacks
  04NS: relative dimension at a point is invariant under base change.
* `AlgebraicGeometry.Space.exists_fiberLocalRingDimension_add_eq_of_isPullback`
  is part (2) of Stacks 04NS: under base change the dimension gained by the local ring of the
  fibre at a point is the transcendence degree lost there, the common difference being
  nonnegative;
  `AlgebraicGeometry.Space.fiberLocalRingDimension_le_of_isPullback` and
  `AlgebraicGeometry.Space.transcendenceDegreeAt_le_of_isPullback` are the two inequalities it
  implies.
* `AlgebraicGeometry.Space.exists_point_preserving_fiberLocalRingDimension_and_trdeg`
  is part (3) of Stacks 04NS: a point of the source and a point of the new base with the same
  image have a common lift at which that common difference vanishes.
* `AlgebraicGeometry.Space.isRetrocompact_setOf_exists_hasRelativeDimensionAt_le` is Stacks
  04NU: the locus where the relative dimension is at most `n` is retrocompact when the morphism
  is locally of finite presentation. That this locus is open is Stacks 04NT,
  `AlgebraicGeometry.Space.isOpen_setOf_hasRelativeDimensionAt_le`, which this file imports and
  uses.
* Stacks 04NV, that a morphism locally of finite type is locally quasi-finite exactly when it
  has relative dimension `0` everywhere, is
  `AlgebraicGeometry.Space.isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero`, which
  this file imports and uses; it needs no algebraicity hypothesis and is not restated here.
* `AlgebraicGeometry.Space.mem_range_pointsMap_locallyQuasiFinitePart_iff`,
  `AlgebraicGeometry.Space.isLocallyQuasiFinite_locallyQuasiFinitePart`,
  `AlgebraicGeometry.Space.exists_one_le_hasRelativeDimensionAt_of_not_mem_locallyQuasiFinitePart`,
  `AlgebraicGeometry.Space.le_locallyQuasiFinitePart` and
  `AlgebraicGeometry.Space.locallyQuasiFinitePart_preimage_of_isPullback` are Stacks 04NW: the
  canonical open subspace is locally quasi-finite over the target, is the largest such open
  subspace, has relative dimension at least `1` at every point outside it, and its formation
  commutes with arbitrary base change.

## Implementation notes

All three invariants of Stacks 04NM are chart conditions on germs of schemes, so each statement
here is reduced to a statement about a morphism of schemes at a point by evaluating the chart
condition on one pointed étale chart (Stacks 04NC) and reading the germ property off the
morphism of charts. What the germ conditions say about that morphism of schemes is recorded by
three bridges — `AlgebraicGeometry.hasFiberDimensionAt_ofSchemeHom_iff`,
`AlgebraicGeometry.hasFiberLocalRingDimension_ofSchemeHom_iff` and
`AlgebraicGeometry.MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff` — each
of which says that the germ condition is the corresponding numerical statement about the scheme
morphism: the morphism restricted to the whole source is a representative of its own germ, and
every other representative is an open restriction of it near the point, which changes neither
the fibre nor the residue field there.

With the three numbers thus identified, Stacks 04NQ is the dimension formula of Stacks 02FX,
parts (1) and (2) of Stacks 04NR are the corresponding parts of Stacks 02JS, part (3) of Stacks
04NR is additivity of the transcendence degree of a tower of residue fields (Stacks 030H), the
three parts of Stacks 04NS are the three parts of Stacks 02FY, and Stacks 04NT and Stacks 04NU
are Stacks 02FZ and Stacks 02G0 transported along a surjective étale chart, which is
continuous, open and surjective on points by Stacks 03BX and Stacks 03H5.

The three parts of Stacks 04NS all read on one pair of compatible pointed charts, produced by
`AlgebraicGeometry.Space.exists_etaleChartAtPoint_pair_of_isPullback` from the compatible étale
charts of a fibre product; part (2) is stated with the common difference as an explicit summand
rather than as a difference, which is what makes its nonnegativity part of the statement
instead of an extra clause about truncated subtraction in `ℕ∞`.

All three parts of Stacks 04NR read on one commuting pair of chart morphisms, produced by
`AlgebraicGeometry.Space.exists_compatible_etale_charts_comp`; for parts (1) and (2) the
comparison of all three relative dimensions, and of flatness at the point, with the
corresponding germ conditions on those chart morphisms is
`AlgebraicGeometry.Space.exists_chartMorphisms_reading_comp`. The flatness hypothesis of part
(2) refers to the fibres over a field-valued representative of the image point, which are
presented by two cartesian squares rather than by chosen fibre-product objects; the relative
dimensions are carried to those fibres by part (1) of Stacks 04NS, so the general case follows
from the case of a morphism which is itself flat at the point.

Stacks 04NV identifies the chart condition for relative dimension `0` with the chart condition
for the germ form of local quasi-finiteness, which is quasi-finiteness at a point by Stacks
040Z; on a chart both are Stacks 0397. The canonical open subspace of Stacks 04NW is then the
open set of Stacks 04NT for `n = 0`, read as an open subspace through the order isomorphism of
Stacks 03BZ, and its base-change compatibility is part (1) of Stacks 04NS on points.

The bounded-dimension locus is written as the set of points at which *some* dimension value
`d ≤ n` is attained, rather than by a dimension function: the invariants of Stacks 04NM are
predicates, and quantifying over their values existentially is what makes the locus meaningful
without first proving that a value exists at every point.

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

/-! ### The residue-field transcendence degree, read on a morphism of schemes -/

namespace MorphismOfGerms

/-- The residue-field transcendence degree of the germ of a composite of morphisms of schemes
is the sum of the degrees of the germs of its two factors: the three residue fields form a
tower, and the transcendence degree of a tower is additive (Stacks 030H). -/
@[sga "6 X 1.5" "partial"]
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
      (X.residueField x) := IsScalarTower.of_algebraMap_eq fun z => by
    change ((f ≫ g).residueFieldMap x).hom z =
      (f.residueFieldMap x).hom ((g.residueFieldMap (f x)).hom z)
    rw [Scheme.residueFieldMap_comp]
    rfl
  have hadd := trdeg_add_eq (Z.residueField (g (f x))) (Y.residueField (f x))
    (A := X.residueField x)
  refine (hasResidueFieldTranscendenceDegree_ofSchemeHom_iff (f ≫ g) x (r + s)).mpr ?_
  change Cardinal.toENat (Algebra.trdeg (Z.residueField (g (f x))) (X.residueField x)) = r + s
  rw [← hadd, map_add,
    (hasResidueFieldTranscendenceDegree_ofSchemeHom_iff g (f x) s).mp hs,
    (hasResidueFieldTranscendenceDegree_ofSchemeHom_iff f x r).mp hr, add_comm]

end MorphismOfGerms

/-! ### Fibres over a subsingleton target -/

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for pullbacks of presheaves on the big fppf site over `S` is slow
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
private instance hasPullbacks_presheaf_fibreDimension :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out without
this shortcut). -/
private instance (priority := high) hasPullback_presheaf_fibreDimension
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- Every point of the source of a morphism of algebraic spaces over `S` has a relative
dimension. On a pointed étale chart at the point (Stacks 04NC) the relative dimension is the
local dimension of the fibre of the chart map, and that is not `⊥`, because the point lies in
every open neighbourhood whose dimension the defining infimum ranges over.

No finite-type hypothesis is needed: the invariant of Stacks 04NM is defined for an arbitrary
morphism. -/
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

/-- **Stacks 04NQ.** For a morphism of algebraic spaces over `S` which is locally of finite
type, the relative dimension at a point is the dimension of the local ring of the fibre there
plus the transcendence degree of the point over its image.

The three invariants of Stacks 04NM are chart conditions, so all three are read off one pointed
étale chart at the point (Stacks 04NC); on the resulting morphism of schemes the identity is
the dimension formula of Stacks 02FX. -/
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
  have hformula := topologicalKrullDimAt_fiber_eq_krullDimOfRing_stalk_add_trdeg f₀ u
  rw [hdim, hloc, htr] at hformula
  exact_mod_cast hformula

/-- **Additivity of the transcendence degree at a point**, part (3) of Stacks 04NR. For
composable morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of algebraic spaces over `S` and a point `x`
of `X`, the transcendence degree of `x` over its image under `f ≫ g` is the sum of the
transcendence degree of `x` over `f x` and of `f x` over `g (f x)`.

Compatible étale charts for the composite
(`AlgebraicGeometry.Space.exists_compatible_etale_charts_comp`) read all three transcendence
degrees on a single commuting pair of chart morphisms `α` and `β` of the site; on the resulting
morphisms of schemes the three residue fields form a tower and the transcendence degree of a
tower is additive.

The source assumes `f` and `g` locally of finite type; that is not needed, neither for the
chart comparison nor for the tower identity. -/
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
  let T := BigFppfOver.toScheme B S hS
  let t : Spec (.of p.carrier) := IsLocalRing.closedPoint p.carrier
  let pV := FieldValuedPoint.map B S hS (yoneda.obj U) (yoneda.map α) p
  have hpV : pV.class B S hS (yoneda.obj V) = v := hαu
  subst hpV
  let cα := etaleChartAtPointOfId B S hS U V α p t
  let cβ := etaleChartAtPointOfId B S hS V W β pV t
  let cαβ := etaleChartAtPointOfId B S hS U W (α ≫ β) p t
  let u₀ : T.obj U := cα.sourcePoint B S hS
  have hβsource : cβ.sourcePoint B S hS = T.map α u₀ :=
    schemePoint_map_yoneda B S hS α p
  have hα : MorphismOfGerms.HasResidueFieldTranscendenceDegree r
      (MorphismOfGerms.ofSchemeHom (T.map α) u₀) :=
    (holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS
      (@MorphismOfGerms.HasResidueFieldTranscendenceDegree.{u} r)
      (MorphismOfGerms.residueFieldTranscendenceDegree_isEtaleLocalOnSourceAndTarget r)
      (yoneda.map α) (p.class B S hS (yoneda.obj U)) cα).mp ((htα r).mp hr)
  have hβ : MorphismOfGerms.HasResidueFieldTranscendenceDegree s
      (MorphismOfGerms.ofSchemeHom (T.map β) (T.map α u₀)) := by
    rw [← hβsource]
    exact (holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS
      (@MorphismOfGerms.HasResidueFieldTranscendenceDegree.{u} s)
      (MorphismOfGerms.residueFieldTranscendenceDegree_isEtaleLocalOnSourceAndTarget s)
      (yoneda.map β) (pV.class B S hS (yoneda.obj V)) cβ).mp ((htβ s).mp hs)
  refine (htcomp (r + s)).mpr ((holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS
    (@MorphismOfGerms.HasResidueFieldTranscendenceDegree.{u} (r + s))
    (MorphismOfGerms.residueFieldTranscendenceDegree_isEtaleLocalOnSourceAndTarget (r + s))
    (yoneda.map (α ≫ β)) (p.class B S hS (yoneda.obj U)) cαβ).mpr ?_)
  change MorphismOfGerms.HasResidueFieldTranscendenceDegree (r + s)
    (MorphismOfGerms.ofSchemeHom (T.map (α ≫ β)) u₀)
  rw [T.map_comp]
  exact MorphismOfGerms.hasResidueFieldTranscendenceDegree_comp_ofSchemeHom
    (T.map α) (T.map β) u₀ r s hα hβ

/-! ### Base change -/

/-- **Compatible pointed étale charts for a morphism and its base change.** In a cartesian
square of algebraic spaces over `S` whose right vertical arrow `f` is locally of finite type, a
point `x'` of the source of the base change `f'` has a pointed étale chart of `f` at the
image of `x'` and a pointed étale chart of `f'` at `x'` whose two chart morphisms sit in a
cartesian square of schemes, the scheme point selected by the second lying over the scheme
point selected by the first, and the two source charts commuting with the horizontal arrow of
the original square.

Compatible étale charts for the square (`AlgebraicGeometry.Space.exists_compatible_etale_charts`)
give a cartesian square of schemes `U ×_V V' ⟶ U` over `V' ⟶ V` whose top corner is a
surjective étale chart of the fibre product; a field-valued point of that chart lying over `x'`
turns the two squares into the two pointed charts, with corresponding selected scheme points.

The fourth corner `X'` need not be algebraic: the charts are produced from an atlas of the
other three corners and transported along the canonical isomorphism `X' ≅ X ×_Y Y'`. -/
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
  let T := BigFppfOver.toScheme B S hS
  let Q := MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) T
  have _ : Q.IsStableUnderBaseChange :=
    inverseImage_isStableUnderBaseChange B S hS Etale.etale_isStableUnderBaseChange
  have _ : Q.IsStableUnderComposition :=
    inverseImage_isStableUnderComposition B S hS etale_isStableUnderComposition.{u}
  have _ : Q.presheaf.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange Q
  have _ : Q.presheaf.IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition Q
  obtain ⟨U, V, U', V', p, q, pU, pV', v, a, b, c, hcharts, hap, _, hcX, hcY,
      _, hvEtale, _, haEtale, _, hbEtale, hcSurj, hcEtale⟩ :=
    exists_compatible_etale_charts B S hS
      (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
      (ObjectProperty.homMk g : (⟨Y', hY'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
  simp only [ObjectProperty.homMk_hom] at hap hcX hcY
  let e : X' ≅ pullback f g := sq.isoPullback
  obtain ⟨z, hz⟩ :=
    (surjective_iff_surjective_pointsMap B S hS (pullback f g)
      (isAlgebraicSpace_pullback B S hS f g hX hY' hY) U' c).mp hcSurj
      (pointsMap B S hS X' e.hom x')
  obtain ⟨r, rfl⟩ := Quot.exists_rep z
  have hAEtale : Q.presheaf (a ≫ pullback.snd v f) :=
    MorphismProperty.IsStableUnderComposition.comp_mem a (pullback.snd v f) haEtale
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback v f) hvEtale)
  have hBEtale : Q.presheaf (b ≫ pullback.snd v g) :=
    MorphismProperty.IsStableUnderComposition.comp_mem b (pullback.snd v g) hbEtale
      (MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback v g) hvEtale)
  have hcXEtale : Q.presheaf (c ≫ e.inv) :=
    have _ : Q.presheaf.RespectsIso := inferInstance
    MorphismProperty.RespectsIso.postcomp Q.presheaf e.inv c hcEtale
  have hcommF : yoneda.map p ≫ v = (a ≫ pullback.snd v f) ≫ f := by
    calc
      yoneda.map p ≫ v = (a ≫ pullback.fst v f) ≫ v := by rw [← hap]
      _ = (a ≫ pullback.snd v f) ≫ f := by
        simp only [Category.assoc, pullback.condition]
  have hcommF' : yoneda.map pV' ≫ (b ≫ pullback.snd v g) = (c ≫ e.inv) ≫ f' := by
    calc
      yoneda.map pV' ≫ (b ≫ pullback.snd v g) = c ≫ pullback.snd f g := by
        simpa only [Category.assoc] using hcY.symm
      _ = (c ≫ e.inv) ≫ f' := by
        rw [← IsPullback.isoPullback_inv_snd sq]
        simp only [e, Category.assoc]
  let chartF : EtaleChartAtPoint B S hS f (pointsMap B S hS X' g' x') :=
    { U := U
      V := V
      a := a ≫ pullback.snd v f
      b := v
      h := p
      a_etale := hAEtale
      b_etale := hvEtale
      comm := hcommF
      representative := FieldValuedPoint.map B S hS (yoneda.obj U') (yoneda.map pU) r
      point := IsLocalRing.closedPoint r.carrier
      maps_to := by
        change pointsMap B S hS (yoneda.obj U) (a ≫ pullback.snd v f)
          (pointsMap B S hS (yoneda.obj U') (yoneda.map pU)
            (r.class B S hS (yoneda.obj U'))) = pointsMap B S hS X' g' x'
        calc
          _ = pointsMap B S hS (yoneda.obj U') (c ≫ pullback.fst f g)
              (r.class B S hS (yoneda.obj U')) := by
            rw [hcX]
            exact congrFun (pointsMap_comp B S hS (yoneda.obj U') (yoneda.map pU)
              (a ≫ pullback.snd v f)).symm _
          _ = pointsMap B S hS X' (e.hom ≫ pullback.fst f g) x' := by
            rw [pointsMap_comp, pointsMap_comp]
            exact congrArg (pointsMap B S hS (pullback f g) (pullback.fst f g)) hz
          _ = pointsMap B S hS X' g' x' := by rw [IsPullback.isoPullback_hom_fst] }
  let chartF' : EtaleChartAtPoint B S hS f' x' :=
    { U := U'
      V := V'
      a := c ≫ e.inv
      b := b ≫ pullback.snd v g
      h := pV'
      a_etale := hcXEtale
      b_etale := hBEtale
      comm := hcommF'
      representative := r
      point := IsLocalRing.closedPoint r.carrier
      maps_to := by
        calc
          _ = pointsMap B S hS (pullback f g) e.inv
              (pointsMap B S hS (yoneda.obj U') c (r.class B S hS (yoneda.obj U'))) :=
            congrFun (pointsMap_comp B S hS (yoneda.obj U') c e.inv) _
          _ = pointsMap B S hS (pullback f g) e.inv
              (pointsMap B S hS X' e.hom x') := by rw [hz]
          _ = x' := by
            rw [← Function.comp_apply (f := pointsMap B S hS (pullback f g) e.inv),
              ← pointsMap_comp, e.hom_inv_id, pointsMap_id, id_eq] }
  refine ⟨chartF, chartF', pU, q, hcharts,
    hf U V (a ≫ pullback.snd v f) v p hAEtale hvEtale hcommF,
    schemePoint_map_yoneda B S hS pU r, ?_⟩
  change (c ≫ e.inv) ≫ g' = yoneda.map pU ≫ a ≫ pullback.snd v f
  rw [Category.assoc, show e.inv ≫ g' = pullback.fst f g from
    IsPullback.isoPullback_inv_fst sq]
  exact hcX

/-- **Invariance of relative dimension under base change**, part (1) of Stacks 04NS. In a
cartesian square of algebraic spaces over `S` whose right vertical arrow `f` is locally of
finite type, the relative dimension of the base change `f'` at a point `x'` of its source is
the relative dimension of `f` at the image of `x'`.

Read on the compatible pointed charts of
`AlgebraicGeometry.Space.exists_etaleChartAtPoint_pair_of_isPullback`, each side is the
dimension of the fibre of a morphism of schemes at corresponding points of a cartesian square,
which is part (1) of Stacks 02FY.

The source assumes all four corners of the square algebraic; the fourth corner `X'` need not
be, because the two chart conditions are compared on charts supplied as data rather than on
charts produced from an atlas. -/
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

/-- A cartesian square of presheaves with algebraic corners is cartesian among algebraic spaces. -/
private theorem isPullback_homMk {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y) :
    IsPullback
      (ObjectProperty.homMk g' : (⟨X', hX'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩)
      (ObjectProperty.homMk f' : (⟨X', hX'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y', hY'⟩)
      (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
      (ObjectProperty.homMk g : (⟨Y', hY'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩) :=
  IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) sq

/-- The base change of a morphism locally of finite type, in a cartesian square of algebraic
spaces, is locally of finite type. -/
private theorem isLocallyOfFiniteType_of_isPullback' {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y)
    (hf : IsLocallyOfFiniteType B S hS f) : IsLocallyOfFiniteType B S hS f' :=
  (isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback
    (isPullback_homMk B S hS sq hX' hX hY' hY) hf

/-- The dimension of the local ring of the fibre plus the transcendence degree at a point takes
the same value for the base change `f'` at a point `x'` as for `f` at the image of `x'`: both
sums are the relative dimension by Stacks 04NQ, and the relative dimension is the same on the
two sides by part (1) of Stacks 04NS. -/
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
    isLocallyOfFiniteType_of_isPullback' B S hS sq hX' hX hY' hY hf
  obtain ⟨d, hd⟩ := exists_hasRelativeDimensionAt B S hS hX hY f (pointsMap B S hS X' g' x')
  have hd' : HasRelativeDimensionAt d B S hS f' x' :=
    (hasRelativeDimensionAt_iff_of_isPullback B S hS sq hX hY' hY hf x' d).1 hd
  rw [← relativeDimensionAt_eq_fiberLocalRingDimension_add_transcendenceDegreeAt B S hS hX hY
      f (pointsMap B S hS X' g' x') hf d e r hd he hr,
    ← relativeDimensionAt_eq_fiberLocalRingDimension_add_transcendenceDegreeAt B S hS hX' hY'
      f' x' hf' d e' r' hd' he' hr']

/-- The transcendence degree at a point of the source of a morphism of algebraic spaces over
`S` which is locally of finite type is finite: on a pointed étale chart it is the transcendence
degree of a residue-field extension which is essentially of finite type. -/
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

/-- **Part (2) of Stacks 04NS.** In a cartesian square of algebraic spaces over `S` whose right
vertical arrow `f` is locally of finite type, the dimension gained by the local ring of the
fibre at a point `x'` of the source of the base change, over its value for `f` at the image of
`x'`, is the transcendence degree lost there; in particular the common difference is
nonnegative, which is why it is recorded as a summand `n` rather than as a difference.

The transcendence degrees are compared on the compatible pointed charts of
`AlgebraicGeometry.Space.exists_etaleChartAtPoint_pair_of_isPullback`, where the drop is part
(2) of Stacks 02FY for the resulting cartesian square of schemes; the sum of the two invariants
is the relative dimension (Stacks 04NQ) and so agrees on the two sides by part (1) of Stacks
04NS, which turns that drop into the gain of the other invariant. The transcendence degree at
`x'` is finite, so it cancels. -/
@[stacks 04NS "part (2): the gain in the dimension of the local ring of the fibre is the loss \
in transcendence degree"]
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
    isLocallyOfFiniteType_of_isPullback' B S hS sq hX' hX hY' hY hf
  have hle : r' ≤ r := by
    obtain ⟨c, c', pU, q, hsq, hft, hpoint, -⟩ :=
      exists_etaleChartAtPoint_pair_of_isPullback B S hS sq hX hY' hY hf x'
    let T := BigFppfOver.toScheme B S hS
    have _ : LocallyOfFiniteType (T.map c.h) := hft
    have hrc : MorphismOfGerms.HasResidueFieldTranscendenceDegree r
        (MorphismOfGerms.ofSchemeHom (T.map c.h)
          (T.map pU (c'.sourcePoint B S hS))) := by
      rw [← hpoint]
      exact hr c
    let _ : Algebra
        ((T.obj c.V).residueField ((T.map c.h) (T.map pU (c'.sourcePoint B S hS))))
        ((T.obj c.U).residueField (T.map pU (c'.sourcePoint B S hS))) :=
      ((T.map c.h).residueFieldMap (T.map pU (c'.sourcePoint B S hS))).hom.toAlgebra
    let _ : Algebra ((T.obj c'.V).residueField ((T.map c'.h) (c'.sourcePoint B S hS)))
        ((T.obj c'.U).residueField (c'.sourcePoint B S hS)) :=
      ((T.map c'.h).residueFieldMap (c'.sourcePoint B S hS)).hom.toAlgebra
    have htr := (MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff
      (T.map c.h) (T.map pU (c'.sourcePoint B S hS)) r).mp hrc
    have htr' := (MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff
      (T.map c'.h) (c'.sourcePoint B S hS) r').mp (hr' c')
    rw [← htr, ← htr']
    exact OrderHomClass.mono Cardinal.toENat
      (trdeg_residueField_le_of_baseChange hsq (c'.sourcePoint B S hS))
  obtain ⟨n, hn⟩ := exists_add_of_le hle
  have hsum := fiberLocalRingDimension_add_transcendenceDegreeAt_eq_of_isPullback B S hS sq
    hX' hX hY' hY hf x' e r e' r' he hr he' hr'
  have hcancel : e + n + r' = e' + r' := by
    rw [add_right_comm, add_assoc, ← hn, hsum]
  exact ⟨n, WithTop.add_right_cancel
    (transcendenceDegreeAt_ne_top B S hS hX' hY' f' hf' x' r' hr') hcancel, hn.symm⟩

/-- **Part (2) of Stacks 04NS.** Base change does not increase the transcendence degree of a
point over its image. -/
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

/-! ### The bounded relative-dimension locus -/

attribute [local instance] pointTopology

/-! ### The locally quasi-finite part -/

/-- Relative dimension at a point is unchanged by restricting the source to an open subspace
containing the point: a pointed chart for the restriction is a pointed chart for the morphism
and conversely, both squares having the same chart map. -/
private theorem hasRelativeDimensionAt_iff_of_isOpenSubspace
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (U : Subfunctor X) (hU : IsOpenSubspace B S hS U)
    (f : X ⟶ Y) (x' : points B S hS U.toFunctor) (d : ℕ∞) :
    HasRelativeDimensionAt d B S hS f (pointsMap B S hS U.toFunctor U.ι x') ↔
      HasRelativeDimensionAt d B S hS (U.ι ≫ f) x' := by
  refine ⟨fun hdim c => hdim (etaleChartAtPointOfOpenSubspace B S hS U hU f c), fun hdim => ?_⟩
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hU.1 hY (U.ι ≫ f) x'
  exact (holdsOnEveryEtaleChartAtPoint_iff_some B S hS (@HasFiberDimensionAt.{u} d)
    (fiberDimensionAt_isEtaleLocalOnSourceAndTarget d) hX hY f
    (pointsMap B S hS U.toFunctor U.ι x')).2
    ⟨etaleChartAtPointOfOpenSubspace B S hS U hU f c, hdim c⟩

/-- A point of the source of a morphism lies in the point set of the inverse image of a
subfunctor exactly when its image lies in the point set of that subfunctor. -/
private alias mem_range_pointsMap_preimage_iff :=
  AlgebraicGeometry.Space.mem_pointsRange_preimage_iff

/-- The point set of an open subspace, in the coerced form in which the order isomorphism of
Stacks 03BZ presents it. -/
private theorem coe_openSubspacesOrderIso (hF : IsAlgebraicSpace B S hS F)
    (U : {U : Subfunctor F // IsOpenSubspace B S hS U}) :
    ((openSubspacesOrderIso B S hS F hF U : TopologicalSpace.Opens (points B S hS F)) :
        Set (points B S hS F)) =
      Set.range (pointsMap B S hS U.1.toFunctor U.1.ι) :=
  openSubspacesOrderIso_apply B S hS F hF U

/-- **Stacks 04NW, the canonical open subspace.** The open subspace of the source of a morphism
of algebraic spaces over `S` which is locally of finite type cut out by the points of relative
dimension `0`; it is an open subspace by Stacks 04NT and Stacks 03BZ. -/
@[stacks 04NW "the canonical open subspace"]
noncomputable def locallyQuasiFinitePart (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f) :
    {U : Subfunctor F // IsOpenSubspace B S hS U} :=
  (openSubspacesOrderIso B S hS F hF).symm
    ⟨{x | ∃ d : ℕ∞, d ≤ (0 : ℕ∞) ∧ HasRelativeDimensionAt d B S hS f x},
      isOpen_setOf_hasRelativeDimensionAt_le B S hS hF hG f hf 0⟩

/-- **Stacks 04NW, the points of the canonical open subspace.** A point of the source lies in
the point set of `AlgebraicGeometry.Space.locallyQuasiFinitePart` exactly when the relative
dimension there is `0`. -/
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
  refine ⟨fun ⟨d, hd, hdim⟩ => ?_, fun hdim => ⟨0, le_rfl, hdim⟩⟩
  simpa only [le_antisymm hd bot_le] using hdim

/-- **Stacks 04NW, local quasi-finiteness of the restriction.** The restriction of the morphism
to `AlgebraicGeometry.Space.locallyQuasiFinitePart` is locally quasi-finite.

Every point of the open subspace has relative dimension `0` for the restricted morphism,
because relative dimension is unchanged by restricting the source to an open subspace, so this
is Stacks 04NV for the restriction. -/
@[stacks 04NW "local quasi-finiteness of the restriction"]
theorem isLocallyQuasiFinite_locallyQuasiFinitePart (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f) :
    IsLocallyQuasiFinite B S hS ((locallyQuasiFinitePart B S hS hF hG f hf).1.ι ≫ f) := by
  set U := locallyQuasiFinitePart B S hS hF hG f hf with hU
  have hft : IsLocallyOfFiniteType B S hS (U.1.ι ≫ f) :=
    isLocallyOfFiniteType_comp B S hS U.2.1 hF hG U.1.ι f
      (isLocallyOfFiniteType_of_isEtale B S hS hF (isEtale_ι_of_isOpenSubspace U.2)) hf
  refine (isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero B S hS
    (U.1.ι ≫ f) hft).2 fun x' => ?_
  exact (hasRelativeDimensionAt_iff_of_isOpenSubspace B S hS hF hG U.1 U.2 f x' 0).1
    ((mem_range_pointsMap_locallyQuasiFinitePart_iff B S hS hF hG f hf _).1 ⟨x', rfl⟩)

/-- **Stacks 04NW, maximality.** Every open subspace of the source over which the morphism is
locally quasi-finite is contained in
`AlgebraicGeometry.Space.locallyQuasiFinitePart`; together with
`AlgebraicGeometry.Space.isLocallyQuasiFinite_locallyQuasiFinitePart` this is what makes it
canonical. -/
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

/-- **Stacks 04NW, compatibility with arbitrary base change.** In a cartesian square of
algebraic spaces over `S` whose right vertical arrow is locally of finite type, the base change
is locally of finite type and its locally quasi-finite part is the inverse image of the locally
quasi-finite part of the morphism.

On points both sides are the relative-dimension-zero locus, and relative dimension at a point
is invariant under base change by part (1) of Stacks 04NS. -/
@[stacks 04NW "compatibility with arbitrary base change", sga "3 V 7.4" "more general"]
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
    isLocallyOfFiniteType_of_isPullback' B S hS sq hX' hX hY' hY hf
  have hiso : locallyQuasiFinitePart B S hS hX' hY' f' hf' =
      ⟨(locallyQuasiFinitePart B S hS hX hY f hf).1.preimage g',
        isOpenSubspace_preimage B S hS g' (locallyQuasiFinitePart B S hS hX hY f hf).1 hX hX'
          (locallyQuasiFinitePart B S hS hX hY f hf).2⟩ := by
    refine (openSubspacesOrderIso B S hS X' hX').injective (TopologicalSpace.Opens.ext ?_)
    rw [coe_openSubspacesOrderIso, coe_openSubspacesOrderIso]
    ext x'
    rw [mem_range_pointsMap_locallyQuasiFinitePart_iff,
      mem_range_pointsMap_preimage_iff,
      mem_range_pointsMap_locallyQuasiFinitePart_iff,
      hasRelativeDimensionAt_iff_of_isPullback B S hS sq hX hY' hY hf x' 0]
  exact ⟨hf', congrArg Subtype.val hiso⟩

end Space

end AlgebraicGeometry

end
