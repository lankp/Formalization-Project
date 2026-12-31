/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupFinality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjects
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import Preliminaries.SheavesOfModules.StalkExactness
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupCentreCartier
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupUniversalLift
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
import SchemeTheory.Divisors.ReesSituationComparison
public import SchemeTheory.Divisors.Transform.InverseImageCentre

/-!
# The universal property of the blowup of an algebraic space

Let `Z` be a closed subspace of an algebraic space `X`. The blowup of `X` in `Z` is final among the
algebraic spaces over `X` on which the inverse image of `Z` is an effective Cartier divisor.

## Main results

* `DCAG.Blowup.existsUnique_hom_relativeProj_reesSituation`: the universal property for schemes, for
  the relative `Proj` of the Rees algebra.
* `AlgebraicGeometry.Space.existsUnique_hom_blowUpAlong'`: the unique lift to the blowup of an
  algebraic space.
* `AlgebraicGeometry.Space.isBlowupAlong_blowUpAlongHom'`: the blowup has its universal property.

## References

* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
* [Stacks Project, Tag 0806](https://stacks.math.columbia.edu/tag/0806)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Blowup

variable {X : AlgebraicGeometry.Scheme.{u}} (I : X.IdealSheafData)

/-- Let `I` be a quasi-coherent sheaf of ideals on a scheme `X` and `q : W ⟶ X` a morphism along
which the inverse image of `I` is an effective Cartier divisor. Then `q` factors uniquely through
the relative `Proj` of the Rees algebra of `I`. -/
theorem existsUnique_hom_relativeProj_reesSituation {W : AlgebraicGeometry.Scheme.{u}}
    (q : W ⟶ X) (hq : DCAG.Divisors.IsEffectiveCartierDivisor (I.comap q)) :
    ∃! g : W ⟶ (reesSituation I).relativeProj,
      g ≫ (reesSituation I).relativeProjToBase = q := by
  have he := reesSituationBlowUpIso_hom_blowUpToBase I
  refine ⟨AlgebraicGeometry.blowUpLift I q hq ≫ (reesSituationBlowUpIso I).inv, ?_,
    fun g hg ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans <|
      (congrArg _ ((Iso.inv_comp_eq _).2 he.symm)).trans (AlgebraicGeometry.blowUpLift_comp I q hq)
  · rw [Iso.eq_comp_inv]
    refine AlgebraicGeometry.blowUpLift_unique I q hq _ ?_
    dsimp only at hg ⊢
    rw [Category.assoc, he]
    exact hg

end DCAG.Blowup

namespace AlgebraicGeometry.Space

open AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {X : AlgebraicSpaces B S hS}
  (Z : ClosedSubspaces B S hS X.obj) (P : Presentation B S hS X.obj X.property)
  (hcU : B.Contains (reesChartSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)
  (hcR : B.Contains (reesRelationSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)
  (hcRR : B.Contains (reesDoubleSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)

/-- Let `y : Y ⟶ X` be a morphism along which the inverse image of `Z` is an effective Cartier
divisor, `a : V ⟶ Y` an étale chart, and `w : V ⟶ U` a morphism to the presenting scheme over `X`.
Then the inverse image of `𝓘_Z|_U` along `w` is an effective Cartier divisor on `V`. -/
theorem isEffectiveCartierDivisor_comap_reesChartIdeal_of_chart {Y : AlgebraicSpaces B S hS}
    (y : Y ⟶ X) (hy : IsPullbackDefined B S hS y Z) {V : BigFppfOver B S hS} (w : V ⟶ P.U)
    (a : yoneda.obj V ⟶ Y.obj) (ha : IsEtale B S hS a)
    (hsq : yoneda.map w ≫ P.toSpace = a ≫ y.hom) :
    DCAG.Divisors.IsEffectiveCartierDivisor
      ((reesChartIdeal (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).comap
        ((BigFppfOver.toScheme B S hS).map w)) := by
  have hci : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd (yoneda.map w ≫ P.toSpace))) :=
    Z.2.2.property_snd _
  have hj : (Z.1.preimage y.hom).preimage a =
      Subfunctor.range (yoneda.map (Z.2.2.rep.snd (yoneda.map w ≫ P.toSpace))) := by
    rw [← Subfunctor.preimage_comp, ← hsq]
    exact preimage_eq_range_rep_snd B S hS X Z V (yoneda.map w ≫ P.toSpace)
  have hpull : HasEffectiveCartierEtalePullbacks B S hS Y
      ⟨Z.1.preimage y.hom,
        isClosedSubspace_preimage B S hS y.hom Z.1 X.2 Y.2 Z.2⟩ :=
    hasEffectiveCartierEtalePullbacks_of_isEffectiveCartier B S hS Y _ hy
  have hker := (isSchemeEffectiveCartierPullback_iff_ker B S hS Y
    ⟨Z.1.preimage y.hom, isClosedSubspace_preimage B S hS y.hom Z.1 X.2 Y.2 Z.2⟩ V _ a
    (Z.2.2.rep.snd (yoneda.map w ≫ P.toSpace)) hj).1 (hpull V a ha)
  rwa [ker_rep_snd_comp_presentation_toSpace Z P w] at hker

/-- Let `w : V ⟶ U` be a morphism to the presenting scheme along which the inverse image of `𝓘_Z|_U`
is an effective Cartier divisor. Then `w` factors uniquely through the chart of the blowup. -/
private theorem existsUnique_hom_projChart {V : BigFppfOver B S hS} (w : V ⟶ P.U)
    (hEC : DCAG.Divisors.IsEffectiveCartierDivisor
      ((reesChartIdeal (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).comap
        ((BigFppfOver.toScheme B S hS).map w))) :
    ∃! g : V ⟶ (blowUpGlueingData Z P hcU hcR hcRR).projChart,
      g ≫ (blowUpGlueingData Z P hcU hcR hcRR).projChartHom = w := by
  obtain ⟨gs, hgs, hgsu⟩ := DCAG.Blowup.existsUnique_hom_relativeProj_reesSituation _
    ((BigFppfOver.toScheme B S hS).map w) hEC
  have hwS : (BigFppfOver.toScheme B S hS).map w ≫ B.inclusion.map P.U.hom =
      B.inclusion.map V.hom :=
    (B.inclusion.map_comp w.left P.U.hom).symm.trans (congrArg B.inclusion.map (Over.w w))
  have hgsS : gs ≫ B.inclusion.map (blowUpGlueingData Z P hcU hcR hcRR).projChart.hom =
      B.inclusion.map V.hom :=
    (Category.assoc gs ((reesChartSituation (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProjToBase)
        (B.inclusion.map P.U.hom)).symm.trans
      ((congrArg (· ≫ B.inclusion.map P.U.hom) hgs).trans hwS)
  obtain ⟨ws, rfl⟩ := BigFppfOver.exists_hom_of_comp_eq B S hS (X := V)
    (Y := (blowUpGlueingData Z P hcU hcR hcRR).projChart) gs hgsS
  refine ⟨ws, BigFppfOver.map_toScheme_injective B S hS ?_,
    fun g hg ↦ BigFppfOver.map_toScheme_injective B S hS (hgsu _ ?_)⟩
  · exact ((BigFppfOver.toScheme B S hS).map_comp _ _).trans hgs
  · exact ((BigFppfOver.toScheme B S hS).map_comp _ _).symm.trans
      (congrArg (BigFppfOver.toScheme B S hS).map hg)

/-- Let `w : V ⟶ U` be a morphism to the presenting scheme along which the inverse image of `𝓘_Z|_U`
is an effective Cartier divisor. Then `V ⟶ U ⟶ X` factors uniquely through the blowup of `X` in
`Z`. -/
theorem existsUnique_hom_relativeProj_blowUpGlueingData {V : BigFppfOver B S hS} (w : V ⟶ P.U)
    (hEC : DCAG.Divisors.IsEffectiveCartierDivisor
      ((reesChartIdeal (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).comap
        ((BigFppfOver.toScheme B S hS).map w))) :
    ∃! l : yoneda.obj V ⟶ (blowUpGlueingData Z P hcU hcR hcRR).relativeProj,
      l ≫ (blowUpGlueingData Z P hcU hcR hcRR).toBase = yoneda.map w ≫ P.toSpace := by
  have hpb : IsPullback (blowUpGlueingData Z P hcU hcR hcRR).chart
      (yoneda.map (blowUpGlueingData Z P hcU hcR hcRR).projChartHom)
      (blowUpGlueingData Z P hcU hcR hcRR).toBase P.toSpace :=
    (blowUpGlueingData Z P hcU hcR hcRR).isPullback_chart_toBase
  obtain ⟨g, hg, hgu⟩ := existsUnique_hom_projChart Z P hcU hcR hcRR w hEC
  refine ⟨yoneda.map g ≫ (blowUpGlueingData Z P hcU hcR hcRR).chart, ?_, fun l hl ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans <| (congrArg _ hpb.w).trans <|
      (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ P.toSpace) <|
        (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map hg)
  · have hlift : yoneda.preimage (hpb.lift l (yoneda.map w) hl) = g := by
      refine hgu _ (yoneda.map_injective ?_)
      rw [Functor.map_comp, yoneda.map_preimage]
      exact hpb.lift_snd l (yoneda.map w) hl
    rw [← hlift, yoneda.map_preimage]
    exact (hpb.lift_fst l (yoneda.map w) hl).symm

/-- Every algebraic space over `X` has a surjective étale chart by a scheme which maps to the scheme
of a given étale presentation of `X`. -/
theorem exists_adapted_chart {Y : AlgebraicSpaces B S hS} (y : Y ⟶ X) :
    ∃ (V : BigFppfOver B S hS) (w : V ⟶ P.U) (a : yoneda.obj V ⟶ Y.obj),
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} :
          MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a ∧
        (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} :
            MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a ∧
          yoneda.map w ≫ P.toSpace = a ≫ y.hom := by
  obtain ⟨U₀, f₀, hf₀s, hf₀e⟩ := Y.property.exists_atlas
  have hrep : yoneda.relativelyRepresentable P.toSpace := P.etale.rep
  have hsqV : IsPullback (yoneda.map (hrep.fst' (f₀ ≫ y.hom)))
      (yoneda.map (hrep.snd (f₀ ≫ y.hom))) P.toSpace (f₀ ≫ y.hom) :=
    hrep.isPullback' (f₀ ≫ y.hom)
  have hδe : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map
      (hrep.snd (f₀ ≫ y.hom))) :=
    P.etale.property (f₀ ≫ y.hom) _ _ hsqV
  have hδs : AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map
      (hrep.snd (f₀ ≫ y.hom))) :=
    P.surjective.property (f₀ ≫ y.hom) _ _ hsqV
  have hbcS : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u}) := inferInstance
  have hmulS : MorphismProperty.IsStableUnderComposition
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have hinvS : MorphismProperty.IsStableUnderComposition
      (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} :
        MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) :=
    MorphismProperty.IsStableUnderComposition.inverseImage _
  have hscS : MorphismProperty.IsStableUnderComposition
      ((MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} :
        MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf) := inferInstance
  refine ⟨hrep.pullback (f₀ ≫ y.hom), hrep.fst' (f₀ ≫ y.hom),
    yoneda.map (hrep.snd (f₀ ≫ y.hom)) ≫ f₀, ?_, ?_, ?_⟩
  · exact MorphismProperty.comp_mem _ _ _
      (presheaf_yoneda_map_of_inverseImage B S hS hbcS _ hδs) hf₀s
  · exact etale_comp_of_scheme B S hS _ f₀ hδe hf₀e
  · exact hsqV.w.trans (Category.assoc _ _ _).symm

/-- Let `p : F ⟶ G` be a morphism of sheaves, `y : Y ⟶ G` a morphism from an algebraic space, and
`a` a surjective étale chart of `Y`. If `y` lifts uniquely through `p` on the chart, and lifts
through `p` are unique on schemes étale over the chart, then `y` lifts uniquely through `p`. -/
private theorem existsUnique_lift_of_surjective_etale {Y : AlgebraicSpaces B S hS}
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G) (p : F ⟶ G) (y : Y.obj ⟶ G)
    {V : BigFppfOver B S hS} (a : yoneda.obj V ⟶ Y.obj)
    (has : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    (hae : (MorphismProperty.inverseImage (@AlgebraicGeometry.Etale.{u} :
      MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)).presheaf a)
    (hV : ∃! l : yoneda.obj V ⟶ F, l ≫ p = a ≫ y)
    (hW : ∀ {W : BigFppfOver B S hS} (k : W ⟶ V),
      AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map k) →
      ∀ l l' : yoneda.obj W ⟶ F, l ≫ p = yoneda.map k ≫ a ≫ y →
        l' ≫ p = yoneda.map k ≫ a ≫ y → l = l') :
    ∃! l : Y.obj ⟶ F, l ≫ p = y := by
  obtain ⟨lV, hlV, hlVu⟩ := hV
  have hrep : yoneda.relativelyRepresentable a :=
    Functor.relativelyRepresentable.of_diag Y.property.diagonal_representable a
  have hpb : IsPullback (yoneda.map (hrep.fst' a)) (yoneda.map (hrep.snd a)) a a :=
    hrep.isPullback' a
  have hw : yoneda.map (hrep.fst' a) ≫ a ≫ y = yoneda.map (hrep.snd a) ≫ a ≫ y := by
    rw [← Category.assoc, hpb.w, Category.assoc]
  have hk : yoneda.map (hrep.fst' a) ≫ lV = yoneda.map (hrep.snd a) ≫ lV :=
    hW (hrep.fst' a) (hae.property a (yoneda.map (hrep.snd a)) (hrep.fst' a) hpb.flip) _ _
      (by rw [Category.assoc, hlV]) (by rw [Category.assoc, hlV, hw])
  obtain ⟨c, hc, hcu⟩ := AlgebraicGeometry.existsUnique_desc_of_surjective_etale_atlas
    B S hS Y.property.isSheaf a hpb has hae hF lV hk
  obtain ⟨_, _, hu⟩ := AlgebraicGeometry.existsUnique_desc_of_surjective_etale_atlas
    B S hS Y.property.isSheaf a hpb has hae hG (a ≫ y) hw
  have hcp : a ≫ c ≫ p = a ≫ y := by rw [← Category.assoc, hc, hlV]
  refine ⟨c, (hu (c ≫ p) hcp).trans (hu y rfl).symm, fun l hl ↦ hcu l (hlVu _ ?_)⟩
  exact (Category.assoc _ _ _).trans (congrArg (a ≫ ·) hl)

/-- A morphism `Y ⟶ X` along which the inverse image of `Z` is an effective Cartier divisor factors
uniquely through the blowup of `X` in `Z`. -/
theorem existsUnique_hom_blowUpAlong' {Y : AlgebraicSpaces B S hS} (y : Y ⟶ X)
    (hy : IsPullbackDefined B S hS y Z) :
    ∃! l : Y.obj ⟶ (blowUpGlueingData Z P hcU hcR hcRR).relativeProj,
      l ≫ (blowUpGlueingData Z P hcU hcR hcRR).toBase = y.hom := by
  have hlift : ∀ {V : BigFppfOver B S hS} (w : V ⟶ P.U) (a : yoneda.obj V ⟶ Y.obj),
      IsEtale B S hS a → yoneda.map w ≫ P.toSpace = a ≫ y.hom →
      ∃! l : yoneda.obj V ⟶ (blowUpGlueingData Z P hcU hcR hcRR).relativeProj,
        l ≫ (blowUpGlueingData Z P hcU hcR hcRR).toBase = yoneda.map w ≫ P.toSpace :=
    fun w a ha hsq ↦ existsUnique_hom_relativeProj_blowUpGlueingData Z P hcU hcR hcRR w
      (isEffectiveCartierDivisor_comap_reesChartIdeal_of_chart Z P y hy w a ha hsq)
  obtain ⟨V, w, a, has, hae, hsq⟩ := exists_adapted_chart P y
  refine existsUnique_lift_of_surjective_etale
    (blowUpGlueingData Z P hcU hcR hcRR).isAlgebraicSpace_relativeProj.isSheaf
    X.property.isSheaf _ y.hom a has hae
    (hsq ▸ hlift w a (isEtale_of_presheaf_etale B S hS hae) hsq) fun k hk l l' hl hl' ↦ ?_
  have hsqk : yoneda.map (k ≫ w) ≫ P.toSpace = (yoneda.map k ≫ a) ≫ y.hom := by
    rw [Functor.map_comp, Category.assoc, Category.assoc, hsq]
  have hka := isEtale_of_presheaf_etale B S hS (etale_comp_of_scheme B S hS k a hk hae)
  rw [← Category.assoc, ← hsqk] at hl hl'
  exact (hlift (k ≫ w) (yoneda.map k ≫ a) hka hsqk).unique hl hl'

/-- The blowup of an algebraic space `X` in a closed subspace `Z` is final among the algebraic
spaces over `X` on which the inverse image of `Z` is an effective Cartier divisor. -/
@[stacks 085U]
theorem isBlowupAlong_blowUpAlongHom' :
    IsBlowupAlong B S hS Z (blowUpAlongHom' Z P hcU hcR hcRR) := by
  refine isBlowupAlong_of_existsUnique_lift
    (isEffectiveCartierDivisor_exceptionalDivisor' Z P hcU hcR hcRR) fun Y y hy ↦ ?_
  obtain ⟨l, hl, hlu⟩ := existsUnique_hom_blowUpAlong' Z P hcU hcR hcRR y hy
  have h1 : (ObjectProperty.homMk l : Y ⟶ blowUpAlong' Z P hcU hcR hcRR) ≫
      blowUpAlongHom' Z P hcU hcR hcRR = y :=
    ObjectProperty.hom_ext _ hl
  have h2 : ∀ m : Y ⟶ blowUpAlong' Z P hcU hcR hcRR,
      m ≫ blowUpAlongHom' Z P hcU hcR hcRR = y →
        m = (ObjectProperty.homMk l : Y ⟶ blowUpAlong' Z P hcU hcR hcRR) := by
    intro m hm
    exact ObjectProperty.hom_ext _
      (hlu m.hom (congrArg (fun k : Y ⟶ X ↦ k.hom) hm))
  exact ⟨ObjectProperty.homMk l, h1, h2⟩

end AlgebraicGeometry.Space

end
