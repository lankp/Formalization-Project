/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupAffineChartRees.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFinality
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
import Mathlib.Algebra.MvPolynomial.Cardinal
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
import Preliminaries.SetTheory.Affine
import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import SchemeTheory.MoreOnMorphisms.Thickenings
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import SchemeTheory.TopologiesOnSchemes.Fppf
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas

/-!
# The blowup of an algebraic space over an affine étale chart

Let `S` be a scheme, let `X` be an algebraic space over `S`, let `Z ⊆ X` be a closed subspace
with defining quasi-coherent sheaf of ideals `ℐ ⊆ 𝒪_X` and let `b : X' ⟶ X` be the blowup of `X`
in `Z`.  Let `U = Spec A` be an affine scheme of the site étale over `X` and let `I ⊆ A` be the
ideal corresponding to `ℐ|_U`.  Stacks 085R says that `U ×_X X'` is canonically the homogeneous
spectrum `Proj(⨁_{d ≥ 0} Iᵈ)` of the Rees algebra of `I` in `A`, as a scheme over `U`, and that
it has an affine open covering by the spectra of the affine blowup algebras `A[I/a]`, `a ∈ I`.
Both assertions are proved here.

## Main definitions

* `AlgebraicGeometry.Space.selfPresentation` is the presentation of the algebraic space of a
  scheme of the site by that scheme itself, with the identity for atlas and the diagonal for
  relation.
* `DCAG.Blowup.reesRelativeProjIsoProj` identifies, over an *affine* scheme, the relative
  `Proj` of the Rees algebra sheaf of a quasi-coherent sheaf of ideals with the ordinary `Proj`
  of the Rees algebra of its ideal of global sections.

## Main results

* `AlgebraicGeometry.Space.exists_iso_proj_reesGrading_affineChart` is **Stacks 085R, the
  canonical isomorphism**: the fibre product `U ×_X X'` is the algebraic space of a scheme of
  the site, by an isomorphism over `U`, and that scheme is `Proj` of the Rees algebra of `I`,
  again over `U`.
* `AlgebraicGeometry.Space.exists_iso_schemeSpace_reesProjChart_of_isEtale` is the engine of
  both, for an arbitrary -- not necessarily affine -- étale scheme chart.

## Implementation notes

**The route.**  The source reads the statement off the construction of Stacks 085Q.  Here it is
derived instead from the universal property of Stacks 085U together with flat base change,
Stacks 085S, both of which are in the library:

* blowing up commutes with flat base change and an étale morphism is flat, so the projection
  `q : U ×_X X' ⟶ U` is the blowup of `U` in the inverse image of `Z`
  (`AlgebraicGeometry.Space.isBlowupAlong_preimage_of_isPullback_of_isFlat`);
* the algebraic space of the scheme `U` is presented by `U` itself,
  `AlgebraicGeometry.Space.selfPresentation`, so the construction of Stacks 085Q applies to it
  and `AlgebraicGeometry.Space.isBlowupAlong_blowUpAlongHom'` (Stacks 085U) exhibits
  `AlgebraicGeometry.Space.blowUpAlong'` of that presentation as a blowup of `U` in the same
  centre;
* for that presentation the two projections `P_R ⇉ P_U` of the relation of relative `Proj`s are
  the *same* morphism -- both are the comparison morphism along the identity of `U` -- so the
  quotient defining the blowup is `P_U` itself, which is
  `AlgebraicGeometry.Space.exists_iso_relativeProj_of_projSource_eq`;
* any two blowups of `U` in the same centre are isomorphic over `U`,
  `AlgebraicGeometry.Space.IsBlowupAlong.exists_iso`, which gives the isomorphism.

**What the statements carry.**  The blowup `b` is named by the universal property of Stacks
085U rather than by the construction, exactly as elsewhere in this development, and the fibre
product is taken as a hypothesis in the form of a cartesian square.  The only side conditions
are the three `B.Contains` conditions on the relative `Proj`s of the chart's own
self-presentation; they are the set-theoretic conditions that the construction of Stacks 085Q,
`AlgebraicGeometry.Space.blowUpAlong'`, already takes.  No hypothesis asserts any part of what
the tag asserts.

**The affine step.**  Over an affine base the relative `Proj` of a Rees algebra sheaf is the
ordinary `Proj` of the Rees algebra of the ideal of global sections: the chart of
`DCAG.Blowup.blowUp` over the affine open `⊤` is the base change of the isomorphism `⊤ ⟶ Y`,
hence an isomorphism, and the two remaining comparisons of constructions are
`DCAG.Blowup.reesSituationBlowUpIso` and `AlgebraicGeometry.blowUpIso`.  This is where the
affineness of `U` is used, and it is the content of Stacks 0804.

The ideal `I` is passed as a named parameter together with the equation identifying it, because
the graded-ring instance on `DCAG.Blowup.reesGrading` is not found when the ideal is spelled
out as the large term `(reesChartIdeal …).ideal ⊤`.

## References

* [Stacks Project, Tag 085R](https://stacks.math.columbia.edu/tag/085R)
* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 085S](https://stacks.math.columbia.edu/tag/085S)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
* [Stacks Project, Tag 0263](https://stacks.math.columbia.edu/tag/0263)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### The diagonal is an equivalence relation -/

/-- The pair `(𝟙, 𝟙)` is an internal equivalence relation on any object: the diagonal. -/
def equivalenceRelationId {C : Type*} [Category C] (U : C) :
    CategoryTheory.EquivalenceRelation (𝟙 U) (𝟙 U) where
  right_cancellation _ _ _ _ := by simp
  r := 𝟙 U
  s := 𝟙 U
  c := (IsPullback.of_id_fst (f := 𝟙 U)).cone
  isLimit := (IsPullback.of_id_fst (f := 𝟙 U)).isLimit
  t := 𝟙 U
  transitivity₁ := by simp [IsPullback.cone]
  transitivity₂ := by simp [IsPullback.cone]

/-- The pair `(𝟙 U, 𝟙 U)` is an internal equivalence relation on `U`. -/
instance isEquivalenceRelationId {C : Type*} [Category C] (U : C) :
    CategoryTheory.IsEquivalenceRelation (𝟙 U) (𝟙 U) :=
  (equivalenceRelationId U).isEquivalenceRelation

/-! ### A scheme of the site presents itself -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The identity pre-relation on a scheme of the site is an étale equivalence relation. -/
theorem isEtaleEquivalenceRelation_id (V : BigFppfOver B S hS) :
    DCAG.Groupoids.IsEtaleEquivalenceRelation
      (prod.lift ((Over.post B.inclusion).map (𝟙 V)) ((Over.post B.inclusion).map (𝟙 V))) := by
  have hs : DCAG.Groupoids.PreRelation.source
      (prod.lift ((Over.post B.inclusion).map (𝟙 V)) ((Over.post B.inclusion).map (𝟙 V))) =
      𝟙 ((Over.post B.inclusion).obj V) :=
    (prod.lift_snd _ _).trans (CategoryTheory.Functor.map_id _ _)
  have ht : DCAG.Groupoids.PreRelation.target
      (prod.lift ((Over.post B.inclusion).map (𝟙 V)) ((Over.post B.inclusion).map (𝟙 V))) =
      𝟙 ((Over.post B.inclusion).obj V) :=
    (prod.lift_fst _ _).trans (CategoryTheory.Functor.map_id _ _)
  have _ : CategoryTheory.IsEquivalenceRelation
      (DCAG.Groupoids.PreRelation.target
        (prod.lift ((Over.post B.inclusion).map (𝟙 V)) ((Over.post B.inclusion).map (𝟙 V))))
      (DCAG.Groupoids.PreRelation.source
        (prod.lift ((Over.post B.inclusion).map (𝟙 V)) ((Over.post B.inclusion).map (𝟙 V)))) := by
    rw [hs, ht]; infer_instance
  have _ : Etale (DCAG.Groupoids.PreRelation.source
      (prod.lift ((Over.post B.inclusion).map (𝟙 V))
        ((Over.post B.inclusion).map (𝟙 V)))).left := by
    rw [hs]; exact inferInstanceAs (Etale (𝟙 _))
  have _ : Etale (DCAG.Groupoids.PreRelation.target
      (prod.lift ((Over.post B.inclusion).map (𝟙 V))
        ((Over.post B.inclusion).map (𝟙 V)))).left := by
    rw [ht]; exact inferInstanceAs (Etale (𝟙 _))
  exact ⟨⟩

/-- **A scheme of the site is presented by itself.**  The identity is a surjective étale atlas
of the algebraic space of a scheme, and its kernel pair is the diagonal. -/
abbrev selfPresentation (V : BigFppfOver B S hS) :
    Presentation B S hS (schemeSpace V).obj (schemeSpace V).property where
  U := V
  R := V
  target := 𝟙 V
  source := 𝟙 V
  isEtaleEquivalenceRelation := isEtaleEquivalenceRelation_id B S hS V
  toSpace := 𝟙 (yoneda.obj V)
  surjective :=
    have _ : MorphismProperty.ContainsIdentities
        (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsMultiplicative.toContainsIdentities
    have _ : MorphismProperty.ContainsIdentities
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)) :=
      MorphismProperty.ContainsIdentities.inverseImage (BigFppfOver.toScheme B S hS)
    have _ : MorphismProperty.RespectsIso
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)) :=
      MorphismProperty.RespectsIso.inverseImage _ (BigFppfOver.toScheme B S hS)
    MorphismProperty.presheaf_of_isIso _ (𝟙 (yoneda.obj V))
  etale :=
    have _ : MorphismProperty.ContainsIdentities
        (@Etale.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsMultiplicative.toContainsIdentities
    have _ : MorphismProperty.ContainsIdentities
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)) :=
      MorphismProperty.ContainsIdentities.inverseImage (BigFppfOver.toScheme B S hS)
    have _ : MorphismProperty.RespectsIso
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)) :=
      MorphismProperty.RespectsIso.inverseImage _ (BigFppfOver.toScheme B S hS)
    MorphismProperty.presheaf_of_isIso _ (𝟙 (yoneda.obj V))
  isPullback := by
    rw [CategoryTheory.Functor.map_id]
    exact IsPullback.of_id_fst (f := 𝟙 (yoneda.obj V))

/-! ### A relative Proj glued along the identity relation is its own chart -/

open DCAG.Groupoids in
/-- **If the two projections of the relation of relative Projs coincide, the quotient is the
chart.**  The quotient sheaf of a pre-relation whose source and target maps are equal is the
object itself: a map out of the chart identifying the two projections is any map at all, so the
chart has the universal property of the quotient. -/
theorem exists_iso_relativeProj_of_projSource_eq
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hX : IsAlgebraicSpace B S hS X}
    [HasSheafify (BigFppfOver.topology B S hS) (Type u)]
    (d : ProjDescentData B S hS X hX) (h : d.projSource = d.projTarget) :
    ∃ e : yoneda.obj d.projChart ≅ d.relativeProj, e.hom = d.chart := by
  obtain ⟨e, he⟩ := exists_iso_quotientSheaf_of_descent (BigFppfOver.topology B S hS)
    (Over.post B.inclusion) d.projSource d.projTarget (prod.lift_snd _ _) (prod.lift_fst _ _)
    (isAlgebraicSpace_yoneda B S hS d.projChart).isSheaf (𝟙 (yoneda.obj d.projChart))
    (by rw [h]) (fun _ k _ =>
      ⟨k, Category.id_comp k, fun m hm => (Category.id_comp m).symm.trans hm⟩)
  exact ⟨e, ((Category.id_comp _).symm.trans he).trans d.chart_eq.symm⟩

/-! ### The two projections of the relation coincide for a self-presentation -/

/-- For the self-presentation of a scheme the two projections `P_R ⇉ P_U` of the relation of
relative Projs are the *same* morphism: both are the comparison morphism of relative Projs
along the identity of the chart. -/
theorem reesProjSource_eq_reesProjTarget_self (V : BigFppfOver B S hS)
    (N : (SheafOfModules.unit (structureRingSheaf B S hS (schemeSpace V))).Submodule)
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    (hcU : B.Contains (reesChartSituation N hN (selfPresentation B S hS V)).relativeProj)
    (hcR : B.Contains (reesRelationSituation N hN (selfPresentation B S hS V)).relativeProj) :
    reesProjSource N hN (selfPresentation B S hS V) hcU hcR =
      reesProjTarget N hN (selfPresentation B S hS V) hcU hcR :=
  rfl

/-! ### The blowup over an affine étale chart -/

section AffineChart

variable {B S hS} [HasSheafify (BigFppfOver.topology B S hS) (Type u)]

/-- **The blowup of an algebraic space, pulled back to an étale scheme chart, is the relative
`Proj` of the Rees algebra of the induced sheaf of ideals on that chart.** -/
theorem exists_iso_schemeSpace_reesProjChart_of_isEtale
    {X X' W : AlgebraicSpaces B S hS} {Z : ClosedSubspaces B S hS X.obj}
    {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    (V : BigFppfOver B S hS) {a : schemeSpace V ⟶ X} (ha : IsEtale B S hS a.hom)
    (hcU : B.Contains (reesChartSituation (centreIdeal (preimageClosedSubspace a Z))
      (isCartesianOnAffineCharts_centreIdeal _) (selfPresentation B S hS V)).relativeProj)
    (hcR : B.Contains (reesRelationSituation (centreIdeal (preimageClosedSubspace a Z))
      (isCartesianOnAffineCharts_centreIdeal _) (selfPresentation B S hS V)).relativeProj)
    (hcRR : B.Contains (reesDoubleSituation (centreIdeal (preimageClosedSubspace a Z))
      (isCartesianOnAffineCharts_centreIdeal _) (selfPresentation B S hS V)).relativeProj)
    {q : W ⟶ schemeSpace V} {r : W ⟶ X'} (sq : IsPullback q r a b) :
    ∃ e : W ≅ schemeSpace (reesProjChart (centreIdeal (preimageClosedSubspace a Z))
        (isCartesianOnAffineCharts_centreIdeal _) (selfPresentation B S hS V) hcU),
      e.hom ≫ schemeSpaceMap (reesProjChartHom (centreIdeal (preimageClosedSubspace a Z))
        (isCartesianOnAffineCharts_centreIdeal _) (selfPresentation B S hS V) hcU) = q := by
  set P := selfPresentation B S hS V
  set ZV := preimageClosedSubspace a Z
  have hcart := isCartesianOnAffineCharts_centreIdeal ZV
  have hbW : IsBlowupAlong B S hS ZV q :=
    isBlowupAlong_preimage_of_isPullback_of_isFlat (isFlat_of_isEtale B S hS ha) hb sq
  obtain ⟨e₀, he₀⟩ := hbW.exists_iso (isBlowupAlong_blowUpAlongHom' ZV P hcU hcR hcRR)
  obtain ⟨e₁, he₁⟩ := exists_iso_relativeProj_of_projSource_eq B S hS
    (reesGlueingData (centreIdeal ZV) hcart P hcU hcR
      (isEquivalenceRelation_post_reesProj (centreIdeal ZV) hcart P hcU hcR
        hcRR)).toProjDescentData
    (reesProjSource_eq_reesProjTarget_self B S hS V (centreIdeal ZV) hcart hcU hcR)
  have hover : e₁.hom ≫ (reesGlueingData (centreIdeal ZV) hcart P hcU hcR
        (isEquivalenceRelation_post_reesProj (centreIdeal ZV) hcart P hcU hcR
          hcRR)).toProjDescentData.toBase =
      yoneda.map (reesProjChartHom (centreIdeal ZV) hcart P hcU) := by
    rw [he₁, ProjDescentData.chart_comp_toBase]
    exact Category.comp_id _
  let E : schemeSpace (reesProjChart (centreIdeal ZV) hcart P hcU) ≅
      blowUpAlong' ZV P hcU hcR hcRR :=
    { hom := ObjectProperty.homMk e₁.hom
      inv := ObjectProperty.homMk e₁.inv
      hom_inv_id := ObjectProperty.hom_ext _ e₁.hom_inv_id
      inv_hom_id := ObjectProperty.hom_ext _ e₁.inv_hom_id }
  have hEinv : E.inv ≫ schemeSpaceMap (reesProjChartHom (centreIdeal ZV) hcart P hcU) =
      blowUpAlongHom' ZV P hcU hcR hcRR :=
    E.inv_comp_eq.2 <| Eq.symm <| ObjectProperty.hom_ext _ hover
  refine ⟨e₀ ≪≫ E.symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hEinv, he₀]

end AffineChart

end AlgebraicGeometry.Space

namespace DCAG.Blowup

/-- The standard affine chart of `Proj` of the Rees algebra, followed by an isomorphism, is an
open immersion. -/
instance isOpenImmersion_specAffineBlowupι_comp {R : Type u} [CommRing R] (I : Ideal R) {a : R}
    (ha : a ∈ I) {T : Scheme.{u}} (g : AlgebraicGeometry.Proj (reesGrading I) ≅ T) :
    _root_.AlgebraicGeometry.IsOpenImmersion (specAffineBlowupι I a ha ≫ g.hom) :=
  _root_.AlgebraicGeometry.IsOpenImmersion.comp _ _

end DCAG.Blowup

namespace AlgebraicGeometry.Space

/-! ### The sheaf of ideals on an affine étale chart is a single ideal of `A` -/

variable {B S hS}

/-- The structure morphism of `P_U` over the chart is the structure morphism of that relative
`Proj`. -/
theorem toScheme_map_reesProjChartHom {X : AlgebraicSpaces B S hS}
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    (P : Presentation B S hS X.obj X.property)
    (hcU : B.Contains (reesChartSituation N hN P).relativeProj) :
    (BigFppfOver.toScheme B S hS).map (reesProjChartHom N hN P hcU) =
      (DCAG.Blowup.reesSituation (reesChartIdeal N hN P)).relativeProjToBase :=
  rfl

end AlgebraicGeometry.Space

end
