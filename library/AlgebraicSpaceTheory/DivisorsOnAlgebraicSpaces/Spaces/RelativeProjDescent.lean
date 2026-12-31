/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafPresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictedQuotientOpenImmersion
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuotientByFiniteRelation
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.SitesAndSheaves.Representable.CoproductYonedaDesc
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Étale descent of an object over an étale presentation of an algebraic space

Let `(U, R)` be an étale presentation of an algebraic space `X`, `P_U` a scheme over `U` and `P_R` a
scheme over `R` that is the base change of `P_U` along both maps `R ⇉ U`, such that `P_R ⇉ P_U` is
an equivalence relation. The quotient of `P_U` by `P_R` is an algebraic space over `X`. For the
relative `Proj` over `U` and `R` of a graded algebra on `X` it is the relative `Proj` over `X`.

## Main definitions

* `AlgebraicGeometry.Space.ProjDescentData`: the data above.
* `AlgebraicGeometry.Space.ProjDescentData.relativeProj`: the quotient of `P_U` by `P_R`.
* `AlgebraicGeometry.Space.ProjDescentData.chart` and
  `AlgebraicGeometry.Space.ProjDescentData.toBase`: its étale chart `P_U` and its morphism to `X`.

## Main results

* `AlgebraicGeometry.Space.ProjDescentData.isAlgebraicSpace_relativeProj`: the quotient is an
  algebraic space.
* `AlgebraicGeometry.Space.ProjDescentData.chart_comp_toBase`: the composite `P_U ⟶ X` is
  `P_U ⟶ U ⟶ X`.

## References

* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

open DCAG.Groupoids

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Descent data over an algebraic space `X`: an étale presentation `(U, R)` of `X`, an object `P_U`
over `U` and an object `P_R` over `R` that is the base change of `P_U` along both maps `R ⇉ U`, such
that `P_R ⇉ P_U` is an equivalence relation. -/
structure ProjDescentData (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) where
  /-- An étale presentation of the base. -/
  presentation : Presentation B S hS X hX
  /-- The object `P_U` over the chart, as an object of the site. -/
  projChart : BigFppfOver B S hS
  /-- Its structure morphism to the chart. -/
  projChartHom : projChart ⟶ presentation.U
  /-- The object `P_R` over the relation scheme, as an object of the site. -/
  projRelation : BigFppfOver B S hS
  /-- Its structure morphism to the relation scheme. -/
  projRelationHom : projRelation ⟶ presentation.R
  /-- The target projection `P_R ⟶ P_U`. -/
  projTarget : projRelation ⟶ projChart
  /-- The source projection `P_R ⟶ P_U`. -/
  projSource : projRelation ⟶ projChart
  /-- `P_R` is the base change of `P_U` along the target map of the relation. -/
  isPullback_projTarget :
    IsPullback projTarget projRelationHom projChartHom presentation.target
  /-- `P_R` is the base change of `P_U` along the source map of the relation. -/
  isPullback_projSource :
    IsPullback projSource projRelationHom projChartHom presentation.source
  /-- The two projections of `P_R` onto `P_U` form an equivalence relation. -/
  projIsEquivalenceRelation : CategoryTheory.IsEquivalenceRelation
    ((Over.post B.inclusion).map projTarget) ((Over.post B.inclusion).map projSource)

/-- The source map of the relation of an étale presentation is étale. -/
theorem etale_toScheme_map_presentation_source {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
    (P : Presentation B S hS X hX) : Etale ((BigFppfOver.toScheme B S hS).map P.source) := by
  have h := P.isEtaleEquivalenceRelation.etale_source
  have e : PreRelation.source (prod.lift ((Over.post B.inclusion).map P.target)
      ((Over.post B.inclusion).map P.source)) =
      (Over.post B.inclusion).map P.source := prod.lift_snd _ _
  rwa [e] at h

/-- The target map of the relation of an étale presentation is étale. -/
theorem etale_toScheme_map_presentation_target {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
    (P : Presentation B S hS X hX) : Etale ((BigFppfOver.toScheme B S hS).map P.target) := by
  have h := P.isEtaleEquivalenceRelation.etale_target
  have e : PreRelation.target (prod.lift ((Over.post B.inclusion).map P.target)
      ((Over.post B.inclusion).map P.source)) =
      (Over.post B.inclusion).map P.target := prod.lift_fst _ _
  rwa [e] at h

namespace ProjDescentData

variable {B S hS} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
  (d : ProjDescentData B S hS X hX)

/-- The pre-relation on `P_U` given by the two projections of `P_R`. -/
noncomputable abbrev pre : PreRelation ((Over.post B.inclusion).obj d.projRelation)
    ((Over.post B.inclusion).obj d.projChart) :=
  relation B S hS d.projSource d.projTarget

/-- The target map of the pre-relation on `P_U` is the first projection of `P_R`. -/
theorem pre_target : d.pre.target = (Over.post B.inclusion).map d.projTarget :=
  prod.lift_fst _ _

/-- The source map of the pre-relation on `P_U` is the second projection of `P_R`. -/
theorem pre_source : d.pre.source = (Over.post B.inclusion).map d.projSource :=
  prod.lift_snd _ _

/-- The base change of an étale morphism of the site is étale. -/
private theorem etale_map_of_isPullback {P Q T V : BigFppfOver B S hS} {f : P ⟶ Q} {g : P ⟶ T}
    {h : Q ⟶ V} {k : T ⟶ V} (hp : IsPullback f g h k)
    (hk : Etale ((BigFppfOver.toScheme B S hS).map k)) :
    Etale ((BigFppfOver.toScheme B S hS).map f) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (((BigFppfOver.toScheme B S hS).map_isPullback hp).flip) hk

/-- The source projection of `P_R` onto `P_U` is étale. -/
theorem etale_map_projSource :
    Etale ((BigFppfOver.toScheme B S hS).map d.projSource) :=
  etale_map_of_isPullback d.isPullback_projSource
    (etale_toScheme_map_presentation_source d.presentation)

/-- The target projection of `P_R` onto `P_U` is étale. -/
theorem etale_map_projTarget :
    Etale ((BigFppfOver.toScheme B S hS).map d.projTarget) :=
  etale_map_of_isPullback d.isPullback_projTarget
    (etale_toScheme_map_presentation_target d.presentation)

/-- The two projections of `P_R` onto `P_U` form an étale equivalence relation. -/
instance instIsEtaleEquivalenceRelationRelation :
    IsEtaleEquivalenceRelation (relation B S hS d.projSource d.projTarget) := by
  have hEq : CategoryTheory.IsEquivalenceRelation
      (PreRelation.target (relation B S hS d.projSource d.projTarget))
      (PreRelation.source (relation B S hS d.projSource d.projTarget)) := by
    rw [d.pre_target, d.pre_source]; exact d.projIsEquivalenceRelation
  have hs : Etale (PreRelation.source
      (relation B S hS d.projSource d.projTarget)).left := by
    rw [d.pre_source]; exact d.etale_map_projSource
  have ht : Etale (PreRelation.target
      (relation B S hS d.projSource d.projTarget)).left := by
    rw [d.pre_target]; exact d.etale_map_projTarget
  exact ⟨⟩

/-- The two projections of `P_R` have the same composite with `P_U ⟶ U ⟶ X`. -/
theorem map_comp_toSpace :
    yoneda.map d.projSource ≫ yoneda.map d.projChartHom ≫ d.presentation.toSpace =
      yoneda.map d.projTarget ≫ yoneda.map d.projChartHom ≫ d.presentation.toSpace := by
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, d.isPullback_projSource.w,
    d.isPullback_projTarget.w, Functor.map_comp_assoc, Functor.map_comp_assoc,
    d.presentation.isPullback.w]

section Quotient

/-- The quotient sheaf of `P_U` by the étale equivalence relation `P_R ⇉ P_U`. -/
noncomputable def relativeProj : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion)
    (relation B S hS d.projSource d.projTarget)).obj

/-- The quotient of `P_U` by `P_R` is an algebraic space. -/
theorem isAlgebraicSpace_relativeProj : IsAlgebraicSpace B S hS d.relativeProj :=
  isAlgebraicSpace_quotient B S hS d.projSource d.projTarget

/-- The étale chart `P_U ⟶ Q` of the quotient `Q`. -/
noncomputable def chart : yoneda.obj d.projChart ⟶ d.relativeProj :=
  quotientMap B S hS d.projSource d.projTarget

/-- The two projections of `P_R`, on the restricted functors of points, have the same composite with
`P_U ⟶ U ⟶ X`. -/
theorem sourceMap_comp :
    DCAG.Groupoids.sourceMap (Over.post B.inclusion)
          (relation B S hS d.projSource d.projTarget) ≫
        (inv (yonedaToPoints (Over.post B.inclusion) d.projChart) ≫
          yoneda.map d.projChartHom ≫ d.presentation.toSpace) =
      DCAG.Groupoids.targetMap (Over.post B.inclusion)
          (relation B S hS d.projSource d.projTarget) ≫
        (inv (yonedaToPoints (Over.post B.inclusion) d.projChart) ≫
          yoneda.map d.projChartHom ≫ d.presentation.toSpace) := by
  rw [← cancel_epi (yonedaToPoints (Over.post B.inclusion) d.projRelation), ← Category.assoc,
    yonedaToPoints_comp_sourceMap (Over.post B.inclusion) d.projSource d.pre_source,
    ← Category.assoc (yonedaToPoints (Over.post B.inclusion) d.projRelation),
    yonedaToPoints_comp_targetMap (Over.post B.inclusion) d.projTarget d.pre_target,
    Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc]
  exact d.map_comp_toSpace

/-- The morphism `Q ⟶ X` from the quotient given by `P_U ⟶ U ⟶ X`. -/
noncomputable def toBase : d.relativeProj ⟶ X :=
  (quotientSheafDesc (BigFppfOver.topology B S hS) (Over.post B.inclusion)
    (relation B S hS d.projSource d.projTarget) ⟨X, hX.isSheaf⟩
    (inv (yonedaToPoints (Over.post B.inclusion) d.projChart) ≫
      yoneda.map d.projChartHom ≫ d.presentation.toSpace) d.sourceMap_comp).hom

/-- The chart of the quotient is the quotient map of the restricted functor of points of `P_U`. -/
theorem chart_eq : d.chart = yonedaToPoints (Over.post B.inclusion) d.projChart ≫
    toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) d.pre :=
  yonedaEquiv_symm_app_toQuotientSheaf _ _ _ _

/-- The morphism `Q ⟶ X` is the descent of `P_U ⟶ U ⟶ X` along the quotient map. -/
theorem toBase_eq : d.toBase = (quotientSheafDesc (BigFppfOver.topology B S hS)
    (Over.post B.inclusion) d.pre ⟨X, hX.isSheaf⟩
    (inv (yonedaToPoints (Over.post B.inclusion) d.projChart) ≫
      yoneda.map d.projChartHom ≫ d.presentation.toSpace) d.sourceMap_comp).hom :=
  rfl

/-- The composite of the chart with `Q ⟶ X` is `P_U ⟶ U ⟶ X`. -/
theorem chart_comp_toBase :
    d.chart ≫ d.toBase = yoneda.map d.projChartHom ≫ d.presentation.toSpace := by
  rw [d.chart_eq, d.toBase_eq]
  exact (Category.assoc _ _ _).trans ((yonedaToPoints (Over.post B.inclusion) d.projChart ≫=
    toQuotientSheaf_quotientSheafDesc _ _ _ _ _ _).trans (IsIso.hom_inv_id_assoc _ _))

/-- The chart `P_U ⟶ Q` is surjective. -/
theorem chart_surjective : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS))) d.chart :=
  quotientMap_surjective B S hS d.projSource d.projTarget

/-- The chart `P_U ⟶ Q` is étale. -/
theorem chart_etale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS))) d.chart :=
  quotientMap_etale B S hS d.projSource d.projTarget

end Quotient

end ProjDescentData

end AlgebraicGeometry.Space
