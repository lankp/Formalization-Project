/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/ConstructibleSets.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Normalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionLocalRings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchemePointsNaturality
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.SetTheory.Cardinal.ENat
public import Preliminaries.CommutativeAlgebra.Nagata.CompleteLocalRing
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Constructible.Homeomorph
public import SchemeTheory.Descent.LocalProperties.Nagata
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# The dimension formula for morphisms of algebraic spaces

Let $f \colon X \to Y$ be a morphism of algebraic spaces over `S` that is locally of finite type,
with `Y` locally Noetherian, and let `x` be a point of `X` with image `y`.  The dimension of the
local ring at `x` plus the transcendence degree of $x/y$ is at most the dimension of the local ring
at `y` plus the supremum of the transcendence degrees at the points of codimension zero that
specialize to `x`.

## Main definitions

* `AlgebraicGeometry.Space.residueFieldTranscendenceDegreeAt`: the transcendence degree of a
  morphism at a point.
* `AlgebraicGeometry.Space.genericResidueFieldTranscendenceDegreeAt`: the supremum of the
  transcendence degrees at the points of codimension zero that specialize to a given point.

## Main results

* `AlgebraicGeometry.Space.localRingDimension_add_residueFieldTranscendenceDegree_le`: the
  dimension formula.

## Implementation notes

`AlgebraicGeometry.Space.HasTranscendenceDegreeAt` says on étale charts that the transcendence
degree is a given value.  Exactly one value has this property
(`AlgebraicGeometry.Space.residueFieldTranscendenceDegreeAt_eq_iff`).

## References

* [Stacks Project, Tag 04NM](https://stacks.math.columbia.edu/tag/04NM)
* [Stacks Project, Tag 0BAX](https://stacks.math.columbia.edu/tag/0BAX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The germ of a morphism of schemes at a point has the transcendence degree of the residue fields
there. -/
private theorem hasResidueFieldTranscendenceDegree_ofSchemeHom_iff_eq {U V : Scheme.{u}}
    (r : ℕ∞) (g : U ⟶ V) (u : U) :
    MorphismOfGerms.HasResidueFieldTranscendenceDegree r (MorphismOfGerms.ofSchemeHom g u) ↔
      residueFieldTranscendenceDegree g u = r :=
  MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff g u r

/-- The transcendence degree of the residue field extension of a morphism of algebraic spaces at a
point of its source [Stacks Project, Tag 04NM]. -/
noncomputable def residueFieldTranscendenceDegreeAt (f : X ⟶ Y) (x : points B S hS X) : ℕ∞ :=
  sSup {r : ℕ∞ | HasTranscendenceDegreeAt B S hS f x r}

/-- The transcendence degree at a point is the unique value that the étale charts give. -/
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
      Set.ext fun t ↦ ⟨hunique t, fun ht ↦ ht ▸ hevery⟩,
    sSup_singleton]
  exact ⟨fun h ↦ h ▸ hevery, fun h ↦ (hunique r h).symm⟩

/-- The supremum of the transcendence degrees of a morphism of algebraic spaces at the points of
codimension zero that specialize to a given point. -/
noncomputable def genericResidueFieldTranscendenceDegreeAt (f : X ⟶ Y)
    (x : points B S hS X) : ℕ∞ :=
  ⨆ ξ : {ξ : points B S hS X // x ∈ closure {ξ} ∧ localRingDimension B S hS ξ = 0},
    residueFieldTranscendenceDegreeAt B S hS f ξ.1

/-- The image of a generic point of an étale chart is a point of codimension zero, and it
specializes to the image of every point to which the generic point specializes. -/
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

/-- The transcendence degree at the image of a point of an étale chart is that of the morphism of
charts. -/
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

/-- The point of the scheme of a chart at `x` that the representative of `x` gives. -/
private theorem pointsToScheme_representative {f : X ⟶ Y} {x : points B S hS X}
    (c : EtaleChartAtPoint B S hS f x) :
    pointsToScheme B S hS c.U (c.representative.class B S hS (yoneda.obj c.U)) =
      c.sourcePoint B S hS :=
  congrArg ((BigFppfOver.toScheme B S hS).map c.representative.value)
    (Subsingleton.elim (α := Spec (CommRingCat.of c.representative.carrier)) _ _)

/-- The dimension of the local ring at `x` is the dimension of the stalk on a chart at `x`. -/
private theorem localRingDimension_eq_ringKrullDim_source {f : X ⟶ Y}
    (hX : IsAlgebraicSpace B S hS X) {x : points B S hS X} (c : EtaleChartAtPoint B S hS f x) :
    (localRingDimension B S hS x : WithBot ℕ∞) =
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj c.U).presheaf.stalk
        (c.sourcePoint B S hS)) := by
  refine localRingDimension_eq_of_chartPoint B S hS hX c.U c.a c.a_etale _ x ?_
  have h := chartPoint_pointsToScheme B S hS c.U c.a
    (c.representative.class B S hS (yoneda.obj c.U))
  rwa [pointsToScheme_representative, c.maps_to] at h

/-- The dimension of the local ring at the image of `x` is the dimension of the stalk on a chart
at `x`. -/
private theorem localRingDimension_eq_ringKrullDim_target {f : X ⟶ Y}
    (hY : IsAlgebraicSpace B S hS Y) {x : points B S hS X} (c : EtaleChartAtPoint B S hS f x) :
    (localRingDimension B S hS (pointsMap B S hS X f x) : WithBot ℕ∞) =
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj c.V).presheaf.stalk
        ((BigFppfOver.toScheme B S hS).map c.h (c.sourcePoint B S hS))) := by
  refine localRingDimension_eq_of_chartPoint B S hS hY c.V c.b c.b_etale _ _ ?_
  have h := chartPoint_pointsToScheme B S hS c.V c.b
    (pointsMap B S hS (yoneda.obj c.U) (yoneda.map c.h)
      (c.representative.class B S hS (yoneda.obj c.U)))
  rwa [pointsToScheme_pointsMap_yoneda, pointsToScheme_representative, ← pointsMap_comp_apply,
    c.comm,
    pointsMap_comp_apply, c.maps_to] at h

/-- The supremum of the transcendence degrees at the generic points of a chart at `x` is at most the
one at the points of codimension zero that specialize to `x`. -/
private theorem genericResidueFieldTranscendenceDegreeAt_chart_le {f : X ⟶ Y}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {x : points B S hS X}
    (c : EtaleChartAtPoint B S hS f x) :
    _root_.AlgebraicGeometry.genericResidueFieldTranscendenceDegreeAt
        ((BigFppfOver.toScheme B S hS).map c.h) (c.sourcePoint B S hS) ≤
      genericResidueFieldTranscendenceDegreeAt B S hS f x := by
  refine iSup_le ?_
  rintro ⟨⟨η, hηgen⟩, hη⟩
  obtain ⟨hξx, hξdim⟩ := pointsMap_symm_mem_closure_and_localRingDimension_eq_zero B S hS hX
    c.U c.a ((isEtale_iff_presheaf_of_yoneda B S hS c.a).mpr c.a_etale) η hηgen _
    (pointsToScheme_representative B S hS c ▸ specializes_iff_mem_closure.mpr hη)
  rw [c.maps_to] at hξx
  have hdeg := residueFieldTranscendenceDegreeAt_chart B S hS f hX hY c.U c.V c.a c.b c.h
    c.a_etale c.b_etale c.comm ((schemePointsHomeomorph B S hS c.U).symm η)
  rw [show pointsToScheme B S hS c.U ((schemePointsHomeomorph B S hS c.U).symm η) = η from
    (schemePointsHomeomorph B S hS c.U).apply_symm_apply η] at hdeg
  rw [← hdeg]
  exact le_iSup_of_le ⟨_, hξx, hξdim⟩ le_rfl

/-- The dimension formula.  For a morphism locally of finite type with locally Noetherian target,
the dimension of the local ring at a point plus the transcendence degree there is at most the
dimension of the local ring at the image plus the supremum of the transcendence degrees at the
points of codimension zero that specialize to the given one. -/
@[stacks 0BAX "dimension inequality", ega "IV 5.6.5" "more general"]
theorem localRingDimension_add_residueFieldTranscendenceDegree_le (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hNoeth : HasEtaleLocalProperty B S hS Y (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hf : IsLocallyOfFiniteType B S hS f) (x : points B S hS X) :
    (localRingDimension B S hS x : WithBot ℕ∞) +
        (residueFieldTranscendenceDegreeAt B S hS f x : WithBot ℕ∞) ≤
      (localRingDimension B S hS (pointsMap B S hS X f x) : WithBot ℕ∞) +
        (genericResidueFieldTranscendenceDegreeAt B S hS f x : WithBot ℕ∞) := by
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hX hY f x
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj c.V) :=
    (exists_atlas_iff_forall_etale B S hS Y
      (fun W : Scheme.{u} ↦ IsLocallyNoetherian W) hY).mp hNoeth c.V c.b c.b_etale
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map c.h) :=
    hf c.U c.V c.a c.b c.h c.a_etale c.b_etale c.comm
  have hdeg := residueFieldTranscendenceDegreeAt_chart B S hS f hX hY c.U c.V c.a c.b c.h
    c.a_etale c.b_etale c.comm (c.representative.class B S hS (yoneda.obj c.U))
  rw [c.maps_to, pointsToScheme_representative] at hdeg
  rw [localRingDimension_eq_ringKrullDim_source B S hS hX c, hdeg,
    localRingDimension_eq_ringKrullDim_target B S hS hY c]
  exact (ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le _ _).trans
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr
      (genericResidueFieldTranscendenceDegreeAt_chart_le B S hS hX hY c)))

end AlgebraicGeometry.Space

end
