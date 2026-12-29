/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/ConstructibleSets.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.Nagata
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.SetTheory.Cardinal.ENat
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ConstructiblePoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionLocalRings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Normalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import Preliminaries.CommutativeAlgebra.Nagata.CompleteLocalRing
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType

/-!
# Constructible sets, Nagata algebraic spaces and the dimension formula

Three permanence sections of the chapter on morphisms of algebraic spaces.

*Constructible sets.* Étale-local constructibility of a subset of the points of an algebraic
space over `S` (`AlgebraicGeometry.Space.IsEtaleLocallyConstructible`, Stacks 0ECU) is stable
under inverse image along an arbitrary morphism, and — this is Chevalley's theorem for
algebraic spaces — under image along a quasi-compact morphism locally of finite presentation.

*Nagata spaces.* An algebraic space over `S` is *Nagata* when the scheme property
`IsNagataScheme` holds étale-locally on it, that is when
`AlgebraicGeometry.Space.HasEtaleLocalProperty` holds for it (Stacks 03E6). Being Nagata
passes from the target of a morphism locally of finite type to its source, which specialises
to the five classes of Nagata algebraic spaces the source lists.

*The dimension formula.* For a morphism `f : X ⟶ Y` of algebraic spaces over `S` which is
locally of finite type and has locally Noetherian target, the dimension of the local ring of
`X` at a point `x` is bounded by the dimension of the local ring of `Y` at the image of `x`
plus the largest transcendence degree of `f` at a codimension-zero point of `X` specializing to
`x`, minus the transcendence degree of `f` at `x`; and the dimension of `X` is bounded by the
dimension of `Y` plus the supremum of those transcendence degrees over all codimension-zero
points of `X`.

## Main definitions

* `AlgebraicGeometry.Space.residueFieldTranscendenceDegreeAt` is the transcendence degree of
  the residue-field extension of a morphism of algebraic spaces at a point, as a number rather
  than as the chartwise predicate of Stacks 04NM.
* `AlgebraicGeometry.Space.genericResidueFieldTranscendenceDegreeAt` is the supremum of those
  degrees over the codimension-zero points specializing to a given point.

## Main results

* `AlgebraicGeometry.Space.isNagata_of_isLocallyOfFiniteType_over_nagataScheme` and its four
  specialisations `..._over_field`, `..._over_completeLocalRing`, `..._over_int` and
  `..._over_dedekindDomain`: **Stacks 0BAV**.
* `AlgebraicGeometry.Space.localRingDimension_add_residueFieldTranscendenceDegree_le`,
  `AlgebraicGeometry.Space.finite_zeroDimensionalSpecializations` and
  `AlgebraicGeometry.Space.exists_genericResidueFieldTranscendenceDegreeAt_eq`: **Stacks 0BAX**.

## Implementation notes

Both constructibility statements are reduced to the corresponding statement for schemes by
clause (1) of Stacks 03BX, `AlgebraicGeometry.Space.schemePointsHomeomorph`: the points of a
represented presheaf are homeomorphic to the points of the representing scheme, so a
condition on an étale chart is a condition on a subset of a scheme. For the inverse image the
chart of the target is lifted to one of the source by Stacks 02X1 and the statement is
Stacks 054I; the conclusion is then read off that single surjective chart by Stacks 0ECT. For
the image the test chart is taken affine, again by Stacks 0ECT, the base change of `f` along
it is covered by an affine scheme because `f` is quasi-compact (Stacks 03H6), and the induced
morphism of affine schemes is of finite presentation, so Chevalley's theorem for schemes
applies. That the image of the chart of the base change is the whole of the preimage of the
image is Stacks 03H4.

Being Nagata is a *smooth*-local property of schemes (Stacks 036E,
`AlgebraicGeometry.isNagataScheme_isLocal_smooth`); the étale locality which
`AlgebraicGeometry.Space.HasEtaleLocalProperty` asks for follows because an étale morphism is
smooth. Stacks 0BAU is then the same chart-lifting argument as Stacks 04ZK, with the Nagata
property of the source of a locally finite type morphism of schemes (Stacks 035A,
`AlgebraicGeometry.isNagataScheme_of_locallyOfFiniteType`) in place of Noetherianity.

The base of the four special cases of Stacks 0BAV is an object of the big fppf site whose
underlying scheme is isomorphic to the spectrum of the relevant ring; "over `ℤ`" is read, as
in `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/UniversallyCatenaryExamples.lean`, as
"over the terminal scheme of the ambient universe", which is `Spec (ULift ℤ)`. The four ring
classes are Nagata rings by `IsNagataRing.of_field`,
`IsNagataRing.of_isPrecomplete_maximalIdeal`, `Int.isNagataRing` together with
`IsNagataRing.of_finiteType`, and `IsNagataRing.of_isDedekindDomain_of_charZero`. Only the
passage from a Nagata ring to a Nagata scheme is needed on top of those, and the private
`isNagataScheme_of_iso_spec` below supplies it; `AlgebraicGeometry.isNagataScheme_spec_of_field`
in `library/SchemeTheory/MorphismsOfSchemes/NagataNormalization/FiniteType.lean` is its special case
for
a field, and is where a general form would belong.

The transcendence degree at a point of a morphism of algebraic spaces is defined in Stacks 04NM
as a predicate tested on étale charts, `AlgebraicGeometry.Space.HasTranscendenceDegreeAt`; since
the dimension formula does arithmetic with it, it is converted here into a number by taking the
supremum of the values the predicate holds at, exactly as Stacks 04NA turns the chartwise local
dimension into `AlgebraicGeometry.Space.localRingDimension`. The predicate holds at exactly one
value for a morphism of algebraic spaces, which is
`AlgebraicGeometry.Space.residueFieldTranscendenceDegreeAt_eq_iff`: it holds at the numerical
residue-field degree of the chart morphism by Stacks 04NK, hence on every chart by Stacks 04NC,
and no two values can both satisfy it because the germ-level degree is unique.

Both inequalities are read on a single pointed étale chart of Stacks 04NC: there the two local
dimensions are the Krull dimensions of the two chart stalks by Stacks 0BAM, the transcendence
degrees are those of the chart morphism of schemes by Stacks 04NK, and the inequality is the
dimension formula for schemes, Stacks 0BAE. The one point needing care is that the generic
points of the chart through the chart point do not exhaust the codimension-zero points of `X`
specializing to `x`, only enough of them: each of them maps to such a point by Stacks 0BAQ and
Stacks 0A4H, which bounds the chart's maximum by the one in the statement, and that is the
direction the inequality needs.

Stacks 0BAX asserts that its maximum really is a maximum. That is the content of
`AlgebraicGeometry.Space.finite_zeroDimensionalSpecializations` and
`AlgebraicGeometry.Space.exists_genericResidueFieldTranscendenceDegreeAt_eq`: the source of a
locally finite type morphism with locally Noetherian target is locally Noetherian by
Stacks 04ZK, hence has locally finite irreducible components by Stacks 0GMB, hence every
quasi-compact algebraic space étale over it has finitely many codimension-zero points by
Stacks 0BB1; an affine étale chart through `x` is such a space, and its image on points is open
by Stacks 03BX, so it already contains every point specializing to `x`. The affine étale chart
is `AlgebraicGeometry.Space.exists_affine_etale_chart_of_point`, which carries no decency
hypothesis despite the module it is stated in.

## References

* [Stacks Project, Tag 0ECW](https://stacks.math.columbia.edu/tag/0ECW)
* [Stacks Project, Tag 0ECX](https://stacks.math.columbia.edu/tag/0ECX)
* [Stacks Project, Tag 0BAU](https://stacks.math.columbia.edu/tag/0BAU)
* [Stacks Project, Tag 0BAV](https://stacks.math.columbia.edu/tag/0BAV)
* [Stacks Project, Tag 0BAX](https://stacks.math.columbia.edu/tag/0BAX)
* [Stacks Project, Tag 0BAY](https://stacks.math.columbia.edu/tag/0BAY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
private instance (priority := high) hasPullback_presheaf_constructibleSets
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### The dimension formula -/

/-- The germ property of Stacks 04NK at the germ of a morphism of schemes, phrased with the
numerical residue-field transcendence degree used by the dimension formula for schemes. -/
private theorem hasResidueFieldTranscendenceDegree_ofSchemeHom_iff_eq {U V : Scheme.{u}}
    (r : ℕ∞) (g : U ⟶ V) (u : U) :
    MorphismOfGerms.HasResidueFieldTranscendenceDegree r (MorphismOfGerms.ofSchemeHom g u) ↔
      residueFieldTranscendenceDegree g u = r :=
  MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff g u r

/-- The transcendence degree of the residue-field extension of a morphism of algebraic spaces
over `S` at a point of its source, as an element of `ℕ∞`.

This reads the chartwise predicate `AlgebraicGeometry.Space.HasTranscendenceDegreeAt` of
Stacks 04NM as a number; for a morphism of algebraic spaces exactly one value satisfies that
predicate, which is `AlgebraicGeometry.Space.residueFieldTranscendenceDegreeAt_eq_iff`. -/
noncomputable def residueFieldTranscendenceDegreeAt (f : X ⟶ Y) (x : points B S hS X) : ℕ∞ :=
  sSup {r : ℕ∞ | HasTranscendenceDegreeAt B S hS f x r}

/-- The numerical residue-field transcendence degree at a point of a morphism of algebraic
spaces over `S` is the unique value at which the chartwise predicate of Stacks 04NM holds: it
holds at the residue-field degree of the morphism of charts by Stacks 04NK, hence on every
chart by Stacks 04NC, and two values at which it holds agree because the germ-level degree is
unique. -/
theorem residueFieldTranscendenceDegreeAt_eq_iff (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (x : points B S hS X) (r : ℕ∞) :
    residueFieldTranscendenceDegreeAt B S hS f x = r ↔
      HasTranscendenceDegreeAt B S hS f x r := by
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hX hY f x
  set r₀ := residueFieldTranscendenceDegree ((BigFppfOver.toScheme B S hS).map c.h)
    (c.sourcePoint B S hS) with hr₀
  have hchart : MorphismOfGerms.HasResidueFieldTranscendenceDegree r₀
      (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map c.h)
        (c.sourcePoint B S hS)) :=
    (hasResidueFieldTranscendenceDegree_ofSchemeHom_iff_eq r₀ _ _).2 hr₀.symm
  have hevery : HasTranscendenceDegreeAt B S hS f x r₀ :=
    (holdsOnEveryEtaleChartAtPoint_iff_some B S hS
      (@MorphismOfGerms.HasResidueFieldTranscendenceDegree.{u} r₀)
      (MorphismOfGerms.residueFieldTranscendenceDegree_isEtaleLocalOnSourceAndTarget r₀)
      hX hY f x).mpr ⟨c, hchart⟩
  have hunique (t : ℕ∞) (ht : HasTranscendenceDegreeAt B S hS f x t) : t = r₀ :=
    MorphismOfGerms.hasResidueFieldTranscendenceDegree_unique (ht c) hchart
  rw [residueFieldTranscendenceDegreeAt,
    show {t : ℕ∞ | HasTranscendenceDegreeAt B S hS f x t} = {r₀} from
      Set.ext fun t => ⟨hunique t, fun ht => ht ▸ hevery⟩,
    sSup_singleton]
  exact ⟨fun h => h ▸ hevery, fun h => (hunique r h).symm⟩

/-- The supremum of the residue-field transcendence degrees of a morphism of algebraic spaces
over `S` at the codimension-zero points of its source specializing to a given point.

This is the quantity written `E` in Stacks 0BAX; it really is a maximum, by
`AlgebraicGeometry.Space.finite_zeroDimensionalSpecializations` and
`AlgebraicGeometry.Space.exists_genericResidueFieldTranscendenceDegreeAt_eq`. -/
noncomputable def genericResidueFieldTranscendenceDegreeAt (f : X ⟶ Y)
    (x : points B S hS X) : ℕ∞ :=
  ⨆ ξ : {ξ : points B S hS X // x ∈ closure {ξ} ∧ localRingDimension B S hS ξ = 0},
    residueFieldTranscendenceDegreeAt B S hS f ξ.1

/-- The image on points, under an étale chart `a`, of a generic point of the chart is a
codimension-zero point of the space, specializing to the image of any point it specializes to. -/
private theorem pointsMap_symm_mem_closure_and_localRingDimension_eq_zero
    (hX : IsAlgebraicSpace B S hS X) (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X)
    (ha : IsEtale B S hS a) (η : (BigFppfOver.toScheme B S hS).obj U)
    (hηgen : η ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj U))
    (y : points B S hS (yoneda.obj U)) (hηy : η ⤳ pointsToScheme B S hS U y) :
    pointsMap B S hS (yoneda.obj U) a y ∈
        closure {pointsMap B S hS (yoneda.obj U) a ((schemePointsHomeomorph B S hS U).symm η)} ∧
      localRingDimension B S hS
        (pointsMap B S hS (yoneda.obj U) a ((schemePointsHomeomorph B S hS U).symm η)) = 0 := by
  have hyη : pointsToScheme B S hS U ((schemePointsHomeomorph B S hS U).symm η) = η :=
    (schemePointsHomeomorph B S hS U).apply_symm_apply η
  have hsy : (schemePointsHomeomorph B S hS U).symm (pointsToScheme B S hS U y) = y := by
    rw [← schemePointsHomeomorph_apply, Homeomorph.symm_apply_apply]
  have hspec := hηy.map (schemePointsHomeomorph B S hS U).symm.continuous
  rw [hsy] at hspec
  refine ⟨specializes_iff_mem_closure.mp (hspec.map (continuous_pointsMap B S hS a)), ?_⟩
  refine (localRingDimension_eq_zero_iff_exists_etale_genericPoint B S hS hX _).2
    ⟨U, a, η, ha, ?_, hηgen⟩
  have hcp := chartPoint_pointsToScheme B S hS U a ((schemePointsHomeomorph B S hS U).symm η)
  rwa [hyη] at hcp

/-- The numerical residue-field transcendence degree of a morphism of algebraic spaces at the
image of a point of an étale chart is the numerical residue-field transcendence degree of the
induced morphism of charts at that point. -/
private theorem residueFieldTranscendenceDegreeAt_chart (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (U V : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X) (b : yoneda.obj V ⟶ Y) (h : U ⟶ V)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf b)
    (hcomm : yoneda.map h ≫ b = a ≫ f) (z : points B S hS (yoneda.obj U)) :
    residueFieldTranscendenceDegreeAt B S hS f (pointsMap B S hS (yoneda.obj U) a z) =
      residueFieldTranscendenceDegree ((BigFppfOver.toScheme B S hS).map h)
        (pointsToScheme B S hS U z) := by
  obtain ⟨q, hq⟩ := Quot.exists_rep z
  subst hq
  let c : EtaleChartAtPoint B S hS f
      (pointsMap B S hS (yoneda.obj U) a (q.class B S hS (yoneda.obj U))) :=
    { U := U
      V := V
      a := a
      b := b
      h := h
      a_etale := ha
      b_etale := hb
      comm := hcomm
      representative := q
      point := IsLocalRing.closedPoint q.carrier
      maps_to := rfl }
  exact ((hasResidueFieldTranscendenceDegree_ofSchemeHom_iff_eq _ _ _).1
    ((residueFieldTranscendenceDegreeAt_eq_iff B S hS f hX hY _ _).1 rfl c)).symm

/-- **Stacks 0BAX, the dimension inequality.** For a morphism of algebraic spaces over `S`
locally of finite type with locally Noetherian target, the dimension of the local ring at a
point plus the residue-field transcendence degree there is at most the dimension of the local
ring at the image point plus the largest residue-field transcendence degree at a
codimension-zero point specializing to the given one.

Everything is read on one pointed étale chart of Stacks 04NC: the two local dimensions are the
Krull dimensions of the two chart stalks by Stacks 0BAM, the two residue-field degrees are
those of the morphism of charts by Stacks 04NK, and the inequality between them is the
dimension formula for schemes, Stacks 0BAE. The chart's own maximum is bounded by the one in
the statement because each generic point of the chart through the chart point maps to a
codimension-zero point of the source specializing to the given one, by Stacks 0BAQ and
Stacks 0A4H. -/
@[stacks 0BAX "dimension inequality", ega "IV 5.6.5" "more general"]
theorem localRingDimension_add_residueFieldTranscendenceDegree_le (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hNoeth : HasEtaleLocalProperty B S hS Y (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (hf : IsLocallyOfFiniteType B S hS f) (x : points B S hS X) :
    (localRingDimension B S hS x : WithBot ℕ∞) +
        (residueFieldTranscendenceDegreeAt B S hS f x : WithBot ℕ∞) ≤
      (localRingDimension B S hS (pointsMap B S hS X f x) : WithBot ℕ∞) +
        (genericResidueFieldTranscendenceDegreeAt B S hS f x : WithBot ℕ∞) := by
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hX hY f x
  have hpt : (IsLocalRing.closedPoint c.representative.carrier :
      Spec (CommRingCat.of c.representative.carrier)) = c.point := Subsingleton.elim _ _
  have hsource : pointsToScheme B S hS c.U (c.representative.class B S hS (yoneda.obj c.U)) =
      c.sourcePoint B S hS :=
    congrArg ((BigFppfOver.toScheme B S hS).map c.representative.value) hpt
  -- the two local dimensions, read on the chart
  have hdimX : (localRingDimension B S hS x : WithBot ℕ∞) =
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj c.U).presheaf.stalk
        (c.sourcePoint B S hS)) := by
    refine localRingDimension_eq_of_chartPoint B S hS hX c.U c.a c.a_etale _ x ?_
    have hcp := chartPoint_pointsToScheme B S hS c.U c.a
      (c.representative.class B S hS (yoneda.obj c.U))
    rwa [hsource, c.maps_to] at hcp
  have hdimY : (localRingDimension B S hS (pointsMap B S hS X f x) : WithBot ℕ∞) =
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj c.V).presheaf.stalk
        ((BigFppfOver.toScheme B S hS).map c.h (c.sourcePoint B S hS))) := by
    refine localRingDimension_eq_of_chartPoint B S hS hY c.V c.b c.b_etale _ _ ?_
    have hcp := chartPoint_pointsToScheme B S hS c.V c.b
      (pointsMap B S hS (yoneda.obj c.U) (yoneda.map c.h)
        (c.representative.class B S hS (yoneda.obj c.U)))
    rwa [pointsToScheme_pointsMap, hsource, ← pointsMap_comp_apply, c.comm,
      pointsMap_comp_apply, c.maps_to] at hcp
  -- the hypotheses of the dimension formula on the chart
  have hNoethV : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj c.V) :=
    (exists_atlas_iff_forall_etale B S hS Y
      (fun W : Scheme.{u} => IsLocallyNoetherian W) hY).mp hNoeth c.V c.b c.b_etale
  have hLft : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map c.h) :=
    hf c.U c.V c.a c.b c.h c.a_etale c.b_etale c.comm
  -- the two residue-field degrees, read on the chart
  have hdegx := residueFieldTranscendenceDegreeAt_chart B S hS f hX hY c.U c.V c.a c.b c.h
    c.a_etale c.b_etale c.comm (c.representative.class B S hS (yoneda.obj c.U))
  rw [c.maps_to, hsource] at hdegx
  have hgeneric : _root_.AlgebraicGeometry.genericResidueFieldTranscendenceDegreeAt
      ((BigFppfOver.toScheme B S hS).map c.h) (c.sourcePoint B S hS) ≤
      genericResidueFieldTranscendenceDegreeAt B S hS f x := by
    unfold _root_.AlgebraicGeometry.genericResidueFieldTranscendenceDegreeAt
      genericResidueFieldTranscendenceDegreeAt
    refine iSup_le ?_
    rintro ⟨⟨ηpt, hηgen⟩, hηspec⟩
    have hyη : pointsToScheme B S hS c.U
        ((schemePointsHomeomorph B S hS c.U).symm ηpt) = ηpt :=
      (schemePointsHomeomorph B S hS c.U).apply_symm_apply ηpt
    obtain ⟨hξx, hξdim⟩ := pointsMap_symm_mem_closure_and_localRingDimension_eq_zero B S hS hX
      c.U c.a ((isEtale_iff_presheaf_of_yoneda B S hS c.a).mpr c.a_etale) ηpt hηgen _
      (hsource ▸ specializes_iff_mem_closure.mpr hηspec)
    rw [c.maps_to] at hξx
    have hdeg := residueFieldTranscendenceDegreeAt_chart B S hS f hX hY c.U c.V c.a c.b c.h
      c.a_etale c.b_etale c.comm ((schemePointsHomeomorph B S hS c.U).symm ηpt)
    rw [hyη] at hdeg
    rw [← hdeg]
    exact le_iSup_of_le ⟨_, hξx, hξdim⟩ le_rfl
  calc (localRingDimension B S hS x : WithBot ℕ∞) +
        (residueFieldTranscendenceDegreeAt B S hS f x : WithBot ℕ∞)
      = ringKrullDim (((BigFppfOver.toScheme B S hS).obj c.U).presheaf.stalk
            (c.sourcePoint B S hS)) +
          (residueFieldTranscendenceDegree ((BigFppfOver.toScheme B S hS).map c.h)
            (c.sourcePoint B S hS) : WithBot ℕ∞) := by rw [hdimX, hdegx]
    _ ≤ ringKrullDim (((BigFppfOver.toScheme B S hS).obj c.V).presheaf.stalk
            ((BigFppfOver.toScheme B S hS).map c.h (c.sourcePoint B S hS))) +
          (_root_.AlgebraicGeometry.genericResidueFieldTranscendenceDegreeAt
            ((BigFppfOver.toScheme B S hS).map c.h)
            (c.sourcePoint B S hS) : WithBot ℕ∞) :=
      ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le _ _
    _ ≤ _ := add_le_add hdimY.symm.le (WithBot.coe_le_coe.mpr hgeneric)

end AlgebraicGeometry.Space

end
