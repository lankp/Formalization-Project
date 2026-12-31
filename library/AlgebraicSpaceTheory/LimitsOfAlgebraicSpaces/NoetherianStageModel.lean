/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/NoetherianStageModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.ProperGeometricallyConnectedGlobalFunctions
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.TranscendenceDegreeBound
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatnessOnChartDiagrams
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.SurjectiveChartDiagram
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.Quotient
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.QuasiAffineClosedInFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ModuleSupportProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartOfIsEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartStructureMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerPullbackMultiplication
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.SitesAndSheaves.RelocalizationMorphism
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.ProperLimitStage.NoetherianChow
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjF1DegreeOneChart.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMultTransport.Structural
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.GroupoidSchemes.EquivalenceRelation.Slice
public import SchemeTheory.LimitsOfSchemes.FiniteTypeApproximation.MapToFiniteType
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.LimitsOfSchemes.ProperImageSystemModels
public import SchemeTheory.LimitsOfSchemes.RelationModel
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.NonFlatLocusFibreDimension
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecInjective
public import SchemeTheory.PropertiesOfSchemes.TensorSheafSpellingIso.Strict
public import SchemeTheory.TopologiesOnSchemes.Fppf.SliceFiniteProducts
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk

/-!
# Models of an algebraic space of finite presentation over a ring of finite type over `ℤ`

Let `X` be an algebraic space of finite presentation over `Spec A`. Write `Spec A` as the limit
of the spectra `Spec A_λ` of the subrings of `A` generated by its finite subsets. Then `X` is the
base change of an algebraic space `X_λ` of finite presentation over some `Spec A_λ`, which is
separated if `X` is, and flat if `X` is.

## Main results

* `AlgebraicGeometry.Space.exists_relation_stage`: the same for étale equivalence relations.
* `AlgebraicGeometry.Space.exists_stageModel`: the space `X_λ`.

## References

* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
* [Stacks Project, Tag 03I4](https://stacks.math.columbia.edu/tag/03I4)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A jointly monic pair of morphisms has a monic pairing. -/
lemma mono_prodLift_of_jointlyMono₂ {C : Type*} [Category* C] [HasBinaryProducts C] {R W : C}
    {s t : R ⟶ W} (h : JointlyMono₂ s t) : Mono (prod.lift s t) :=
  ⟨fun a b hab ↦ h.right_cancellation a b (by simpa using hab =≫ prod.fst)
    (by simpa using hab =≫ prod.snd)⟩

/-! ### An étale atlas of finite presentation -/

variable (B : BigFppfSite.{u}) {A : Type u} [CommRing A] {hA : B.Contains (Spec (.of A))}
  {X : (BigFppfOver B (Spec (.of A)) hA)ᵒᵖ ⥤ Type u}

include B in
/-- Let `X` be an algebraic space of finite presentation over `Spec A` and `c : W ⟶ X` an étale
morphism from an affine scheme.  Then `W` is of finite presentation over `Spec A`, and `W ×_X W` is
a quasi-compact scheme.  If `X` is separated, `W ×_X W ⟶ W ×_A W` is a closed immersion, and if `X`
is flat, so is `W`. -/
theorem exists_relation_of_chart (hX : IsAlgebraicSpace B (Spec (.of A)) hA X)
    (f : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hA))))
    (hfp : IsFinitePresentation B (Spec (.of A)) hA f) {W : BigFppfOver B (Spec (.of A)) hA}
    (c : yoneda.obj W ⟶ X) (hW : IsAffine ((BigFppfOver.toScheme B (Spec (.of A)) hA).obj W))
    (hpe : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B (Spec (.of A)) hA)).presheaf c) :
    ∃ (R : BigFppfOver B (Spec (.of A)) hA) (r₁ r₂ : R ⟶ W),
      IsPullback (yoneda.map r₁) (yoneda.map r₂) c c ∧
      FinitePresentation (B.inclusion.map W.hom) ∧
      CompactSpace ((BigFppfOver.toScheme B (Spec (.of A)) hA).obj R) ∧
      (IsSeparated B (Spec (.of A)) hA f →
        _root_.AlgebraicGeometry.IsClosedImmersion
          ((BigFppfOver.toScheme B (Spec (.of A)) hA).map (prod.lift r₁ r₂))) ∧
      (IsFlat B (Spec (.of A)) hA f → Flat (B.inclusion.map W.hom)) := by
  let hq := hX.diagonal_representable.of_diag c
  have hR : IsPullback (yoneda.map (hq.fst' c)) (yoneda.map (hq.snd c)) c c := hq.isPullback' c
  have hWfp : FinitePresentation (B.inclusion.map W.hom) := by
    have : IsAffine (B.inclusion.obj W.left) := hW
    have : IsAffine (B.inclusion.obj (B.obj hA)) := inferInstanceAs (IsAffine (Spec (.of A)))
    have : LocallyOfFinitePresentation (B.inclusion.map W.hom) :=
      holdsOnEveryEtaleChart_structure_chart B _ f hfp.1 c hpe
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have hT : IsAbsolutelyQuasiSeparated B (Spec (.of A)) hA
      (yoneda.obj (Over.mk (𝟙 (B.obj hA)))) :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B (Spec (.of A)) hA _
      ⟨_, inferInstanceAs (QuasiSeparatedSpace (Spec (.of A))),
        ⟨Functor.RepresentableBy.yoneda _⟩⟩
  have hXqs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B (Spec (.of A)) hA hX hT
    hfp.2.2
  have hWqc : IsQuasiCompactSpace B (Spec (.of A)) hA (yoneda.obj W) :=
    isQuasiCompactSpace_yoneda_obj B (Spec (.of A)) hA
      (have : IsAffine ((BigFppfOver.toScheme B (Spec (.of A)) hA).obj W) := hW; inferInstance)
  have hRqc : CompactSpace ((BigFppfOver.toScheme B (Spec (.of A)) hA).obj (hq.pullback c)) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B (Spec (.of A)) hA
      ((isQuasiCompactSpace_pullback B (Spec (.of A)) hA c c
        (isAlgebraicSpace_yoneda B _ hA W) hX hWqc hWqc hXqs).of_iso B (Spec (.of A)) hA
          hR.isoPullback.symm)
  refine ⟨hq.pullback c, hq.fst' c, hq.snd c, hR, hWfp, hRqc, fun hsep ↦ ?_,
    fun hflat ↦ holdsOnEveryEtaleChart_structure_chart B _ f hflat c hpe⟩
  have hsep' : IsSeparatedOver B (Spec (.of A)) hA X :=
    (isSeparatedOver_iff_isSeparated_of_isTerminal B (Spec (.of A)) hA
      (isTerminalYonedaTerminalObj B (Spec (.of A)) hA) f).2 hsep
  exact isClosedImmersion_kernelPairToProd_of_isSeparatedOver B (Spec (.of A)) hA hsep' hq

/-- Let `t : R ⟶ W` and the étale `s : R ⟶ W` give a monomorphism `R ⟶ W ×_S W`, where `S` is affine
and `W` is of finite presentation over `S`.  If `R` is quasi-compact, it is of finite
presentation over `S`. -/
theorem finitePresentation_hom_of_mono_prodLift {S : Scheme.{u}} [IsAffine S] {W R : Over S}
    (s t : R ⟶ W) [Etale s.left] [Mono (prod.lift s t).left]
    [CompactSpace R.left] (hW : FinitePresentation W.hom) : FinitePresentation R.hom := by
  have : LocallyOfFinitePresentation W.hom := hW.1
  have : QuasiSeparated (W ⨯ W).hom := (finitePresentation_prod_hom hW hW).2.2
  refine ⟨?_, inferInstance, ?_⟩
  · rw [← Over.w s]; infer_instance
  · rw [← Over.w (prod.lift s t)]; infer_instance

/-! ### The model over a stage -/

/-- The spectrum of a finitely generated subring of `A` lies in the site, since it is of finite type
over `ℤ`. -/
lemma contains_specAdjoinFinsetDiagram_obj (i : (Finset A)ᵒᵖ) :
    B.Contains ((specAdjoinFinsetDiagram A).obj i) :=
  have := locallyOfFiniteType_terminal_from_specAdjoinFinsetDiagram_obj A i
  have := quasiCompact_of_compactSpace (terminal.from ((specAdjoinFinsetDiagram A).obj i))
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (terminal.from _) B.contains_terminal

/-- A scheme of finite presentation over a scheme in the site lies in the site. -/
theorem contains_of_finitePresentation {S Y : Scheme.{u}} (hS : B.Contains S) {f : Y ⟶ S}
    (hf : FinitePresentation f) : B.Contains Y :=
  have := hf.1
  have := hf.2.1
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f hS

/-- Let `p : W ⟶ X` be an étale surjective chart of an algebraic space over `S` with kernel pair
`r₁, r₂ : R ⟶ W`, and `W₀/R₀` a presentation of an algebraic space `X₀` over `S₀`.  If the base
change of the relation `R₀ ⟶ W₀` along `g : S ⟶ S₀` is the relation `R ⟶ W`, then `X` is the base
change of `X₀` along `g`. -/
theorem nonempty_iso_relocalizeRestrict_of_presentation {S S₀ : Scheme.{u}} {hS : B.Contains S}
    {h₀ : B.Contains S₀} (g : B.obj hS ⟶ B.obj h₀) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {W R : BigFppfOver B S hS} {p : yoneda.obj W ⟶ X}
    {r₁ r₂ : R ⟶ W} (hR : IsPullback (yoneda.map r₁) (yoneda.map r₂) p p)
    (hps : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    (hpe : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    {X₀ : (BigFppfOver B S₀ h₀)ᵒᵖ ⥤ Type u} {hX₀ : IsAlgebraicSpace B S₀ h₀ X₀}
    (P₀ : Presentation B S₀ h₀ X₀ hX₀) (φ : (Over.pullback g).obj P₀.U ≅ W)
    (ψ : (Over.pullback g).obj P₀.R ≅ R)
    (h₁ : (Over.pullback g).map P₀.target ≫ φ.hom = ψ.hom ≫ r₁)
    (h₂ : (Over.pullback g).map P₀.source ≫ φ.hom = ψ.hom ≫ r₂) :
    Nonempty (X ≅ (OverShriek.relocalizeRestrict g).obj X₀) := by
  let P₁ := baseChangePresentation B S S₀ hS h₀ g P₀
  let φ₁ : P₁.U ≅ W := φ
  have : (MorphismProperty.inverseImage (@Surjective.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  have : MorphismProperty.RespectsIso (@Etale.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : (MorphismProperty.inverseImage (@Etale.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  have hφ : P₁.toSpace ≫ 𝟙 _ = yoneda.map φ₁.hom ≫ (yoneda.mapIso φ₁).inv ≫ P₁.toSpace :=
    (Category.comp_id _).trans ((yoneda.mapIso φ₁).hom_inv_id_assoc _).symm
  have hk : IsPullback (yoneda.map r₁) (yoneda.map r₂)
      ((yoneda.mapIso φ₁).inv ≫ P₁.toSpace) ((yoneda.mapIso φ₁).inv ≫ P₁.toSpace) :=
    P₁.isPullback.of_iso (yoneda.mapIso ψ) (yoneda.mapIso φ₁) (yoneda.mapIso φ₁) (Iso.refl _)
      ((yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map h₁).trans (yoneda.map_comp _ _)))
      ((yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map h₂).trans (yoneda.map_comp _ _)))
      hφ hφ
  obtain ⟨e, -⟩ := exists_iso_of_common_presentation B S hS hR hk hX
    (isAlgebraicSpace_relocalizeRestrict B S S₀ hS h₀ g X₀ hX₀) hps hpe
    (MorphismProperty.RespectsIso.precomp _ _ _ P₁.surjective)
    (MorphismProperty.RespectsIso.precomp _ _ _ P₁.etale)
  exact ⟨e⟩

/-- An étale equivalence relation `s, t : R ⟶ W` of schemes over an affine scheme `S`, with `W`
affine of finite presentation over `S` and `R` quasi-compact, has a quotient of finite presentation
over `S`. -/
theorem exists_isFinitePresentation_quotient {S : Scheme.{u}} [IsAffine S] {hS : B.Contains S}
    {W R : BigFppfOver B S hS} {s t : R ⟶ W} (hWa : IsAffine ((BigFppfOver.toScheme B S hS).obj W))
    (hR : CompactSpace ((BigFppfOver.toScheme B S hS).obj R))
    (hW : FinitePresentation (B.inclusion.map W.hom))
    (hs : Etale ((BigFppfOver.toScheme B S hS).map s))
    (ht : Etale ((BigFppfOver.toScheme B S hS).map t))
    (hm : JointlyMono₂ ((Over.post (X := B.obj hS) B.inclusion).map s)
      ((Over.post (X := B.obj hS) B.inclusion).map t)) (hst : IsGroupoidRelation s t) :
    ∃ (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (_ : IsAlgebraicSpace B S hS X)
      (q : yoneda.obj W ⟶ X) (f : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS)))),
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf q ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf q ∧
      IsPullback (yoneda.map s) (yoneda.map t) q q ∧ IsFinitePresentation B S hS f := by
  obtain ⟨refl, symm, comp, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hst
  obtain ⟨X, hX, q, f, hqs, hqe, hqk, -, hf⟩ := exists_finitePresentation_quotient B S hS
    (isAlgebraicSpace_yoneda B S hS (Over.mk (𝟙 (B.obj hS))))
    (isQuasiCompactSpace_yoneda_obj B S hS (inferInstanceAs (CompactSpace S)))
    (isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS _
      ⟨_, inferInstanceAs (QuasiSeparatedSpace S), ⟨Functor.RepresentableBy.yoneda _⟩⟩)
    hWa s t hs ht hm refl h₁ h₂ symm h₃ h₄ comp h₅ h₆
    (yoneda.map (Over.homMk W.hom (Category.comp_id _) : W ⟶ Over.mk (𝟙 (B.obj hS))))
    ((isTerminalYonedaTerminalObj B S hS).hom_ext _ _)
    (isFinitePresentation_yoneda_map B S hS _ hW) (isQuasiCompactSpace_yoneda_obj B S hS hR)
  exact ⟨X, hX, q, f, hqs, hqe, hqk, hf⟩

/-- An algebraic space with an étale surjective chart `q : W ⟶ X` whose kernel pair `s, t : R ⟶ W`
gives a closed immersion `R ⟶ W ×_S W` is separated. -/
theorem isSeparatedOver_of_isClosedImmersion_prodLift {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {W R : BigFppfOver B S hS} {q : yoneda.obj W ⟶ X} {s t : R ⟶ W}
    (hqs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hqe : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hR : IsPullback (yoneda.map s) (yoneda.map t) q q)
    (h : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (prod.lift s t))) : IsSeparatedOver B S hS X := by
  let hq := hX.diagonal_representable.of_diag q
  let e := Yoneda.fullyFaithful.preimageIso (hR.isoIsPullback _ _ (hq.isPullback' q))
  have he : yoneda.map e.hom = (hR.isoIsPullback _ _ (hq.isPullback' q)).hom :=
    Yoneda.fullyFaithful.map_preimage _
  have h₁ : e.hom ≫ hq.fst' q = s := yoneda.map_injective <| by
    rw [Functor.map_comp, he, IsPullback.isoIsPullback_hom_fst]
  have h₂ : e.hom ≫ hq.snd q = t := yoneda.map_injective <| by
    rw [Functor.map_comp, he, IsPullback.isoIsPullback_hom_snd]
  refine isSeparatedOver_of_isClosedImmersion_kernelPairToProd B S hS hX hqs hqe ?_
  have hk : kernelPairToProd B S hS hq = e.inv ≫ prod.lift s t := by
    rw [Iso.eq_inv_comp]
    exact prod.hom_ext (by simp [kernelPairToProd, h₁]) (by simp [kernelPairToProd, h₂])
  rw [hk, Functor.map_comp]
  infer_instance

/-- An algebraic space over `S` with an étale surjective chart by a flat scheme over `S` is flat
over `S`. -/
theorem isFlat_of_flat_chart {S : Scheme.{u}} {hS : B.Contains S}
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {W : BigFppfOver B S hS} {q : yoneda.obj W ⟶ X}
    (hqs : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (hqe : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) (h : Flat (B.inclusion.map W.hom))
    (f : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hS)))) : IsFlat B S hS f :=
  (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS _ Flat.isEtaleLocalOnSourceAndTarget hX
    (isAlgebraicSpace_yoneda B S hS _) f).2
    ⟨W, Over.mk (𝟙 (B.obj hS)), q, 𝟙 _, Over.homMk W.hom (Category.comp_id _), hqe,
      presheaf_inverseImage_id_yoneda B S hS (@Etale.{u}) (fun q hq ↦ by
        have := hq; infer_instance) _, hqs, (isTerminalYonedaTerminalObj B S hS).hom_ext _ _, h⟩

/-! ### The base change of a relation over a stage -/

/-- Let `g : S ⟶ S₀` be a morphism of the site.  Isomorphisms of schemes over `S` between the base
changes of `W₀` and `R₀` along `g` and `W` and `R`, which carry two morphisms `s, t : R₀ ⟶ W₀` to
`r₁, r₂ : R ⟶ W`, come from the site. -/
theorem exists_overPullback_iso {S S₀ : Scheme.{u}} {hS : B.Contains S} {h₀ : B.Contains S₀}
    (g : B.obj hS ⟶ B.obj h₀) {m : B.inclusion.obj (B.obj hS) ⟶ B.inclusion.obj (B.obj h₀)}
    (hm : B.inclusion.map g = m) {W₀ R₀ : BigFppfOver B S₀ h₀} {W R : BigFppfOver B S hS}
    {s t : R₀ ⟶ W₀} {r₁ r₂ : R ⟶ W}
    (e : (Over.pullback m).obj ((Over.post (X := B.obj h₀) B.inclusion).obj W₀) ≅
      (Over.post (X := B.obj hS) B.inclusion).obj W)
    (e' : (Over.pullback m).obj ((Over.post (X := B.obj h₀) B.inclusion).obj R₀) ≅
      (Over.post (X := B.obj hS) B.inclusion).obj R)
    (h₁ : (Over.pullback m).map ((Over.post (X := B.obj h₀) B.inclusion).map s) ≫ e.hom =
      e'.hom ≫ (Over.post (X := B.obj hS) B.inclusion).map r₁)
    (h₂ : (Over.pullback m).map ((Over.post (X := B.obj h₀) B.inclusion).map t) ≫ e.hom =
      e'.hom ≫ (Over.post (X := B.obj hS) B.inclusion).map r₂) :
    ∃ (φ : (Over.pullback g).obj W₀ ≅ W) (ψ : (Over.pullback g).obj R₀ ≅ R),
      (Over.pullback g).map s ≫ φ.hom = ψ.hom ≫ r₁ ∧
      (Over.pullback g).map t ≫ φ.hom = ψ.hom ≫ r₂ := by
  subst hm
  have hF := fullyFaithfulOverPostBigFppfInclusion B S hS
  let Θ := Over.postPullbackIso B.inclusion g
  have key {a : R₀ ⟶ W₀} {b : R ⟶ W}
      (h : (Over.pullback (B.inclusion.map g)).map
        ((Over.post (X := B.obj h₀) B.inclusion).map a) ≫ e.hom =
          e'.hom ≫ (Over.post (X := B.obj hS) B.inclusion).map b) :
      (Over.pullback g).map a ≫ (hF.preimageIso (Θ.app W₀ ≪≫ e)).hom =
        (hF.preimageIso (Θ.app R₀ ≪≫ e')).hom ≫ b := by
    refine hF.map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage,
      Functor.FullyFaithful.map_preimage]
    exact ((Θ.hom.naturality_assoc a e.hom).trans (congrArg (Θ.hom.app R₀ ≫ ·) h)).trans
      (Category.assoc _ _ _).symm
  exact ⟨_, _, key h₁, key h₂⟩

/-- An étale equivalence relation `r₁, r₂ : R ⟶ W` of schemes of finite presentation over `Spec A`,
with `W` affine, has a model over `Spec A₀` for a finitely generated subring `A₀ ⊆ A`, which is an
étale equivalence relation too. -/
theorem exists_relationModel {W R : BigFppfOver B (Spec (.of A)) hA} (r₁ r₂ : R ⟶ W)
    [IsAffine ((BigFppfOver.toScheme B _ hA).obj W)]
    [CompactSpace ((BigFppfOver.toScheme B _ hA).obj R)]
    (hW : FinitePresentation (B.inclusion.map W.hom))
    [Etale ((BigFppfOver.toScheme B _ hA).map r₁)] [Etale ((BigFppfOver.toScheme B _ hA).map r₂)]
    (hr : IsEquivalenceRelation ((Over.post (X := B.obj hA) B.inclusion).map r₁)
      ((Over.post (X := B.obj hA) B.inclusion).map r₂)) :
    ∃ M : RelationModel (specAdjoinFinsetCone A)
        (R := (Over.post (X := B.obj hA) B.inclusion).obj R)
        (W := (Over.post (X := B.obj hA) B.inclusion).obj W)
        ((Over.post (X := B.obj hA) B.inclusion).map r₁)
        ((Over.post (X := B.obj hA) B.inclusion).map r₂),
      Etale M.s₀.left ∧ Etale M.t₀.left ∧ JointlyMono₂ M.s₀ M.t₀ ∧ IsAffine M.W₀.left ∧
      IsGroupoidRelation M.s₀ M.t₀ ∧
      (_root_.AlgebraicGeometry.IsClosedImmersion
          (prod.lift ((Over.post (X := B.obj hA) B.inclusion).map r₁)
            ((Over.post (X := B.obj hA) B.inclusion).map r₂)).left →
        _root_.AlgebraicGeometry.IsClosedImmersion (prod.lift M.s₀ M.t₀).left) ∧
      (Flat (B.inclusion.map W.hom) → Flat M.W₀.hom) := by
  let F := Over.post (X := B.obj hA) B.inclusion
  let W' : Over (specAdjoinFinsetCone A).pt := F.obj W
  let R' : Over (specAdjoinFinsetCone A).pt := F.obj R
  let s' : R' ⟶ W' := F.map r₁
  let t' : R' ⟶ W' := F.map r₂
  have : IsAffine (specAdjoinFinsetCone A).pt := inferInstanceAs (IsAffine (Spec (.of A)))
  have : IsAffine W'.left := ‹IsAffine ((BigFppfOver.toScheme B _ hA).obj W)›
  have : CompactSpace R'.left := ‹CompactSpace ((BigFppfOver.toScheme B _ hA).obj R)›
  have : Etale s'.left := ‹Etale ((BigFppfOver.toScheme B _ hA).map r₁)›
  have : Etale t'.left := ‹Etale ((BigFppfOver.toScheme B _ hA).map r₂)›
  have : Mono (prod.lift s' t') :=
    mono_prodLift_of_jointlyMono₂ hr.nonempty_equivalenceRelation.some.toJointlyMono₂
  obtain ⟨M, hs, ht, hm, hW₀, hM⟩ := RelationModel.exists_etaleEquivalenceRelation
    (isLimitSpecAdjoinFinsetCone A) s' t' hW
    (finitePresentation_hom_of_mono_prodLift s' t' hW)
    (IsGroupoidRelation.of_isEquivalenceRelation hr)
  have : IsAffine ((specAdjoinFinsetDiagram A).obj M.stage) :=
    isAffine_specAdjoinFinsetDiagram_obj A M.stage
  exact ⟨M, hs, ht, AlgebraicGeometry.jointlyMono₂_of_mono_prodLift _ _
    (Over.mono_of_mono_left (prod.lift M.s₀ M.t₀)), isAffine_of_isAffineHom M.W₀.hom, hM⟩

/-- Let `r₁, r₂ : R ⟶ W` be an étale equivalence relation of schemes of finite presentation over
`Spec A`, with `W` affine.  It is the base change of such a relation `s, t : R₀ ⟶ W₀` over
`Spec A₀` for a finitely generated subring `A₀ ⊆ A`.  If `R ⟶ W ×_A W` is a closed immersion or `W`
is flat, the same holds over `A₀`. -/
theorem exists_relation_stage {W R : BigFppfOver B (Spec (.of A)) hA} (r₁ r₂ : R ⟶ W)
    [IsAffine ((BigFppfOver.toScheme B _ hA).obj W)]
    [CompactSpace ((BigFppfOver.toScheme B _ hA).obj R)]
    (hW : FinitePresentation (B.inclusion.map W.hom))
    [Etale ((BigFppfOver.toScheme B _ hA).map r₁)] [Etale ((BigFppfOver.toScheme B _ hA).map r₂)]
    (hr : IsEquivalenceRelation ((Over.post (X := B.obj hA) B.inclusion).map r₁)
      ((Over.post (X := B.obj hA) B.inclusion).map r₂)) :
    ∃ (i : (Finset A)ᵒᵖ) (W₀ R₀ : BigFppfOver B _ (contains_specAdjoinFinsetDiagram_obj B i))
      (s t : R₀ ⟶ W₀), FinitePresentation (B.inclusion.map W₀.hom) ∧
      CompactSpace ((BigFppfOver.toScheme B _ _).obj R₀) ∧
      IsAffine ((BigFppfOver.toScheme B _ _).obj W₀) ∧
      Etale ((BigFppfOver.toScheme B _ _).map s) ∧ Etale ((BigFppfOver.toScheme B _ _).map t) ∧
      JointlyMono₂ ((Over.post (X := B.obj _) B.inclusion).map s)
        ((Over.post (X := B.obj _) B.inclusion).map t) ∧ IsGroupoidRelation s t ∧
      (_root_.AlgebraicGeometry.IsClosedImmersion
          ((BigFppfOver.toScheme B _ hA).map (prod.lift r₁ r₂)) →
        _root_.AlgebraicGeometry.IsClosedImmersion
          ((BigFppfOver.toScheme B _ _).map (prod.lift s t))) ∧
      (Flat (B.inclusion.map W.hom) → Flat (B.inclusion.map W₀.hom)) ∧
      ∀ (g : B.obj hA ⟶ B.obj (contains_specAdjoinFinsetDiagram_obj B i)),
        B.inclusion.map g = (specAdjoinFinsetCone A).π.app i →
        ∃ (φ : (Over.pullback g).obj W₀ ≅ W) (ψ : (Over.pullback g).obj R₀ ≅ R),
          (Over.pullback g).map s ≫ φ.hom = ψ.hom ≫ r₁ ∧
          (Over.pullback g).map t ≫ φ.hom = ψ.hom ≫ r₂ := by
  let F := Over.post (X := B.obj hA) B.inclusion
  have : PreservesFiniteProducts F := preservesFiniteProducts_overPost_bigFppfInclusion B _ hA
  obtain ⟨M, hs, ht, hj, hW₀, hG, hci, hfl⟩ := exists_relationModel B r₁ r₂ hW hr
  have h₀ := contains_specAdjoinFinsetDiagram_obj B (A := A) M.stage
  let G := Over.post (X := B.obj h₀) B.inclusion
  have hGF : G.FullyFaithful := fullyFaithfulOverPostBigFppfInclusion B _ h₀
  have : PreservesFiniteProducts G := preservesFiniteProducts_overPost_bigFppfInclusion B _ h₀
  let W₀ := siteObject B _ h₀ (contains_of_finitePresentation B h₀ M.finitePresentation_W₀)
    M.W₀.hom
  let R₀ := siteObject B _ h₀ (contains_of_finitePresentation B h₀ M.finitePresentation_R₀)
    M.R₀.hom
  obtain ⟨s, hs'⟩ : ∃ s : R₀ ⟶ W₀, G.map s = M.s₀ :=
    ⟨_, hGF.map_preimage (X := R₀) (Y := W₀) M.s₀⟩
  obtain ⟨t, ht'⟩ : ∃ t : R₀ ⟶ W₀, G.map t = M.t₀ :=
    ⟨_, hGF.map_preimage (X := R₀) (Y := W₀) M.t₀⟩
  have h₁ := M.hs
  have h₂ := M.ht
  rw [← hs'] at hs hj hG hci h₁
  rw [← ht'] at ht hj hG hci h₂
  refine ⟨M.stage, W₀, R₀, s, t, M.finitePresentation_W₀, M.compactSpace_R₀,
    hW₀, hs, ht, hj, IsGroupoidRelation.of_map hGF hG,
    fun h ↦ ?_, hfl, fun g hg ↦ ?_⟩
  · exact (prop_prodLift_map_iff @_root_.AlgebraicGeometry.IsClosedImmersion G s t).1
      (hci ((prop_prodLift_map_iff @_root_.AlgebraicGeometry.IsClosedImmersion F r₁ r₂).2 h))
  · exact exists_overPullback_iso B g hg (W₀ := W₀) (R₀ := R₀) M.eW M.eR h₁ h₂

/-- Let `X` be an algebraic space of finite presentation over `Spec A`.  For some finitely generated
subring `A₀ ⊆ A` there is an algebraic space `X₀` of finite presentation over `Spec A₀` whose base
change to `Spec A` is `X`.  If `X` is separated or flat over `Spec A`, so is `X₀` over `Spec A₀`. -/
theorem exists_stageModel (hX : IsAlgebraicSpace B (Spec (.of A)) hA X)
    (f : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hA))))
    (hfp : IsFinitePresentation B (Spec (.of A)) hA f) :
    ∃ (i : (Finset A)ᵒᵖ) (X₀ : (BigFppfOver B ((specAdjoinFinsetDiagram A).obj i)
        (contains_specAdjoinFinsetDiagram_obj B i))ᵒᵖ ⥤ Type u)
      (_ : IsAlgebraicSpace B _ (contains_specAdjoinFinsetDiagram_obj B i) X₀)
      (f₀ : X₀ ⟶ yoneda.obj (Over.mk (𝟙 (B.obj (contains_specAdjoinFinsetDiagram_obj B i))))),
      IsFinitePresentation B _ _ f₀ ∧
      (IsSeparated B (Spec (.of A)) hA f → IsSeparated B _ _ f₀) ∧
      (IsFlat B (Spec (.of A)) hA f → IsFlat B _ _ f₀) ∧
      ∀ (g : B.obj hA ⟶ B.obj (contains_specAdjoinFinsetDiagram_obj B i)),
        B.inclusion.map g = (specAdjoinFinsetCone A).π.app i →
        Nonempty (X ≅ (OverShriek.relocalizeRestrict g).obj X₀) := by
  obtain ⟨W, p, hWa, hps, hpe'⟩ :=
    exists_isAffine_isEtale_isSurjective_chart_of_isQuasiCompact B _ hA hX f hfp.2.1
  have hpe := presheaf_etale_of_isEtale B _ hA hpe'
  obtain ⟨R, r₁, r₂, hR, hW, hRc, hsep, hflat⟩ := exists_relation_of_chart B hX f hfp p hWa hpe
  have : Etale ((BigFppfOver.toScheme B _ hA).map r₁) :=
    hpe.property p (yoneda.map r₂) r₁ hR.flip
  have : Etale ((BigFppfOver.toScheme B _ hA).map r₂) := hpe.property p (yoneda.map r₁) r₂ hR
  obtain ⟨i, W₀, R₀, s, t, hW₀, hR₀, hW₀a, hs, ht, hm, hst, hci, hfl, hpb⟩ :=
    exists_relation_stage B r₁ r₂ hW (isEquivalenceRelation_of_isPullback B _ hA p r₁ r₂ hR)
  have : IsAffine ((specAdjoinFinsetDiagram A).obj i) := isAffine_specAdjoinFinsetDiagram_obj A i
  obtain ⟨X₀, hX₀, q, f₀, hqs, hqe, hqk, hf₀⟩ :=
    exists_isFinitePresentation_quotient B hW₀a hR₀ hW₀ hs ht hm hst
  refine ⟨i, X₀, hX₀, f₀, hf₀, fun h ↦ isSeparated_of_isSeparatedOver B _ _
    (isSeparatedOver_of_isClosedImmersion_prodLift B hX₀ hqs hqe hqk (hci (hsep h))) f₀,
    fun h ↦ isFlat_of_flat_chart B hX₀ hqs hqe (hfl (hflat h)) f₀, fun g hg ↦ ?_⟩
  obtain ⟨φ, ψ, h₁, h₂⟩ := hpb g hg
  obtain ⟨refl, symm, comp, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hst
  exact nonempty_iso_relocalizeRestrict_of_presentation B g hX hR hps hpe (hX₀ := hX₀)
    { U := W₀
      R := R₀
      target := s
      source := t
      isEtaleEquivalenceRelation := isEtaleEquivalenceRelation_of_witnesses B _ _ s t hs ht hm
        refl h₃ h₄ symm h₅ h₆ comp h₇ h₈
      toSpace := q
      surjective := hqs
      etale := hqe
      isPullback := hqk } φ ψ h₁ h₂

end AlgebraicGeometry.Space
