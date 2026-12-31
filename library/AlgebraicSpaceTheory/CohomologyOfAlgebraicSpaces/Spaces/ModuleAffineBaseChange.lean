/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleAffineBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeQuasicoherent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Separated
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FibreDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedMonoCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceDeterminedByPoints
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingModulesFlatBaseChange
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Base change of the direct image along an affine morphism

## References

* [Stacks Project, Tag 07U8](https://stacks.math.columbia.edu/tag/07U8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace LinearMap

/-- Let `i : N ⟶ P` and `θ : A' ⊗ P ⟶ P'` be bijective and `i' : M' ⟶ P'` injective. If a linear map
`μ : N ⟶ M'` satisfies `i' (μ n) = θ (1 ⊗ i n)`, then `A' ⊗ N ⟶ M'` is bijective. -/
theorem bijective_liftBaseChange_of_bijective_of_injective {A A' : Type*} [CommRing A]
    [CommRing A'] [Algebra A A'] {N P : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P]
    [Module A P] {M' P' : Type*} [AddCommGroup M'] [Module A' M'] [Module A M']
    [IsScalarTower A A' M'] [AddCommGroup P'] [Module A' P']
    (i : N →ₗ[A] P) (hi : Function.Bijective i) (i' : M' →ₗ[A'] P')
    (hi' : Function.Injective i') (θP : A' ⊗[A] P →ₗ[A'] P') (hθP : Function.Bijective θP)
    (μ : N →ₗ[A] M') (hμ : ∀ n, i' (μ n) = θP (1 ⊗ₜ i n)) :
    Function.Bijective (μ.liftBaseChange A') := by
  have hcomp : ∀ z, i' (μ.liftBaseChange A' z) = θP (i.baseChange A' z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul r n =>
      rw [liftBaseChange_tmul, baseChange_tmul, map_smul, hμ, ← map_smul, smul_tmul',
        smul_eq_mul, mul_one]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have hiA : Function.Bijective (i.baseChange A') :=
    ((LinearEquiv.ofBijective i hi).baseChange A A' N P).bijective
  refine ⟨fun x y hxy ↦ hiA.1 (hθP.1 (by rw [← hcomp, ← hcomp, hxy])), fun m ↦ ?_⟩
  obtain ⟨z, hz⟩ := hθP.2 (i' m)
  obtain ⟨w, rfl⟩ := hiA.2 z
  exact ⟨w, hi' ((hcomp w).trans hz)⟩

end LinearMap

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Chart

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- Let `f : X ⟶ Y` be affine and `V` an affine chart of `Y`. Then `V ×_Y X` is an affine chart of
`X`. -/
theorem exists_affine_chart_isIso_chartLift (hf : IsAffineHom B S hS f.hom)
    (V : SmallEtale B S hS Y.1) (hV : IsAffine (chartScheme V)) :
    ∃ (W : SmallEtale B S hS X.1)
      (b : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
      (hb : W.1.hom ≫ f.hom = yoneda.map b ≫ V.1.hom),
      IsAffine (chartScheme W) ∧ IsIso (chartLift B S hS f ⟨W, V, b, hb⟩) := by
  obtain ⟨W₀, p, q, hpq⟩ := hf ⟨V.1.left, hV⟩ V.1.hom
  have P1 := AlgebraicSpaces.isPullback_hom B S hS (isPullback_chartBaseChangeInclusion B S hS f V)
  let p₀ := (hpq.isoIsPullback _ _ P1).hom
  let W : SmallEtale B S hS X.1 :=
    ⟨CostructuredArrow.mk (p₀ ≫ (chartBaseChangeInclusion B S hS f V).hom),
      presheaf_etale_of_isEtale B S hS (isEtale_comp B S hS (isEtale_of_isIso B S hS p₀)
        (isEtale_chartBaseChangeInclusion B S hS f V))⟩
  let b : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj V :=
    yoneda.preimage (show yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W) ⟶
      yoneda.obj ((SmallEtale.toOver B S hS Y.1).obj V) from
        p₀ ≫ (chartBaseChangeProjection B S hS f V).hom)
  have hyb : yoneda.map b = p₀ ≫ (chartBaseChangeProjection B S hS f V).hom :=
    yoneda.map_preimage _
  have hb : W.1.hom ≫ f.hom = yoneda.map b ≫ V.1.hom := by
    rw [hyb]
    exact (Category.assoc _ _ _).trans ((congrArg (p₀ ≫ ·) P1.w).trans
      (Category.assoc _ _ _).symm)
  let c₀ : (comparisonFunctor B S hS X).obj W ⟶ chartBaseChange B S hS f V :=
    ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk p₀) rfl)
  refine ⟨W, b, hb, W₀.property, ?_⟩
  rw [← chartLift_eq B S hS f ⟨W, V, b, hb⟩ c₀ (ObjectProperty.hom_ext _ hyb.symm)]
  let F := SpacesEtale.toSpaces B S hS X ⋙ ObjectProperty.ι _
  have : IsIso (F.map c₀) := inferInstanceAs (IsIso p₀)
  exact isIso_of_reflects_iso c₀ F

/-- If `W ⟶ V ×_Y X` is an isomorphism, then it is surjective. -/
private theorem isSurjective_chartLift_of_isIso (e : ChartDiagram B S hS X.1 Y.1 f.hom)
    [IsIso (chartLift B S hS f e)] :
    IsSurjective B S hS ((SpacesEtale.toSpaces B S hS X).map (chartLift B S hS f e)).hom :=
  isSurjective_of_isIso B S hS ((SpacesEtale.toSpaces B S hS X ⋙ ObjectProperty.ι _).map
    (chartLift B S hS f e))

/-- If `U ≅ V ×_Y X`, then the sections of `f_* F` over `V` are those of `F` over `U`. -/
theorem bijective_modulePushforwardCounitApp_of_isIso_chartLift
    (F : Modules.{u, u} B S hS X.1 X.2) (e : ChartDiagram B S hS X.1 Y.1 f.hom)
    [IsIso (chartLift B S hS f e)] :
    Function.Bijective (modulePushforwardCounitApp B S hS f F e) := by
  have hsurj := isSurjective_chartLift_of_isIso f e
  have hpb : IsPullback ((comparisonFunctor B S hS X).map (𝟙 e.U))
      ((comparisonFunctor B S hS X).map (𝟙 e.U)) (chartLift B S hS f e) (chartLift B S hS f e) := by
    rw [CategoryTheory.Functor.map_id]
    exact IsKernelPair.id_of_mono _
  have hk : IsSurjective B S hS
      ((SpacesEtale.toSpaces B S hS X).map ((comparisonFunctor B S hS X).map (𝟙 e.U))).hom := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact isSurjective_of_isIso B S hS (𝟙 _)
  exact ⟨injective_modulePushforwardCounitApp f F e hsurj, fun p ↦
    exists_modulePushforwardCounitApp_eq f F e hsurj (𝟙 e.U) (𝟙 e.U) hpb (𝟙 e.U) hk p rfl⟩

end Chart

section Main

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X}

/-- The direct image of a quasi-coherent module along an affine morphism is quasi-coherent. -/
private theorem isQuasicoherentOnSite_modulePushforward_of_isAffineHom
    (hf : IsAffineHom B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) :
    ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS f
    (isQuasiCompact_of_isAffineHom B S hS f.hom X.2 Y.2 hf)
    (isQuasiSeparated_of_isSeparated B S hS (isSeparated_of_isAffineHom B S hS f.hom X.2 Y.2 hf))
    F hF

/-- A linear map from the sections of `g^* N`, composed with the pullback of sections of `N`. -/
private def chartSectionComp (N : Modules.{u, u} B S hS Y.1 Y.2)
    (d : ChartDiagram B S hS Y'.1 Y.1 g.hom) {Q : Type*} [AddCommGroup Q]
    [Module (chartRing B S hS Y'.1 Y'.2 d.U) Q]
    (β : ((modulePullback B S hS g).obj N).val.obj (op d.U) →ₗ[chartRing B S hS Y'.1 Y'.2 d.U] Q) :
    letI := Module.compHom Q (chartDiagramRestrict B S hS g d)
    N.val.obj (op d.V) →ₗ[chartRing B S hS Y.1 Y.2 d.V] Q :=
  letI := Module.compHom Q (chartDiagramRestrict B S hS g d)
  { toFun := fun n ↦ β (modulePullbackChartSection B S hS g N d n)
    map_add' := fun x y ↦ by rw [modulePullbackChartSection_add, map_add]
    map_smul' := fun r x ↦ by
      rw [modulePullbackChartSection_smul]
      exact map_smul β _ _ }

/-- The sections of `f_* F` over `V` map linearly to those of `F` over a chart above `V`. -/
private def counitLinearMap {X Y : AlgebraicSpaces B S hS} {f : X ⟶ Y}
    (F : Modules.{u, u} B S hS X.1 X.2) (e : ChartDiagram B S hS X.1 Y.1 f.hom) :
    letI := Module.compHom (F.val.obj (op e.U)) (chartDiagramRestrict B S hS f e)
    ((modulePushforward B S hS f).obj F).val.obj (op e.V) →ₗ[chartRing B S hS Y.1 Y.2 e.V]
      F.val.obj (op e.U) :=
  letI := Module.compHom (F.val.obj (op e.U)) (chartDiagramRestrict B S hS f e)
  ⟨⟨modulePushforwardCounitApp B S hS f F e, modulePushforwardCounitApp_add B S hS f F e⟩,
    modulePushforwardCounitApp_smul B S hS f F e⟩

/-- The morphism `g^* f_* F ⟶ f'_* (g')^* F` is bijective over an affine chart `V` of `Y` with
`V ×_Y X` an affine chart of `X`. -/
private theorem bijective_moduleBaseChangeMap_app_val_app_of_isIso_chartLift
    (sq : IsPullback g' f' f g) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (hN : ((modulePushforward B S hS f).obj F).IsQuasicoherentOnSite)
    (d : ChartDiagram B S hS Y'.1 Y.1 g.hom)
    (hU : IsAffine (chartScheme d.U)) (hV : IsAffine (chartScheme d.V)) {W : SmallEtale B S hS X.1}
    (b : (SmallEtale.toOver B S hS X.1).obj W ⟶ (SmallEtale.toOver B S hS Y.1).obj d.V)
    (hb : W.1.hom ≫ f.hom = yoneda.map b ≫ d.V.1.hom) (hWa : IsAffine (chartScheme W))
    [IsIso (chartLift B S hS f ⟨W, d.V, b, hb⟩)] :
    Function.Bijective (((moduleBaseChangeMap f g f' g' sq.w).app F).val.app (op d.U)).hom := by
  let e : ChartDiagram B S hS X.1 Y.1 f.hom := ⟨W, d.V, b, hb⟩
  let e' := chartBaseChangeAlongDiagram sq d.g d.comm b hb
  let N := (modulePushforward B S hS f).obj F
  let F' := (modulePullback B S hS g').obj F
  let M := (modulePushforward B S hS f').obj F'
  let iAA' := chartDiagramAlgebra B S hS g d
  let mP := Module.compHom (F.val.obj (op W)) (chartDiagramRestrict B S hS f e)
  let mP' := Module.compHom (F'.val.obj (op e'.U)) (chartDiagramRestrict B S hS f' e')
  let mM := Module.compHom (M.val.obj (op d.U)) (chartDiagramRestrict B S hS g d)
  have : IsScalarTower (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS Y'.1 Y'.2 d.U)
      (M.val.obj (op d.U)) := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  obtain ⟨θP, hθP, hθPt⟩ := exists_bijective_liftBaseChange_unitSection sq F hF d hU hV b hb hWa
  let iL := counitLinearMap F e
  let iL' := counitLinearMap F' e'
  let β : ((modulePullback B S hS g).obj N).val.obj (op d.U) ⟶ M.val.obj (op d.U) :=
    ((moduleBaseChangeMap f g f' g' sq.w).app F).val.app (op d.U)
  let μ := chartSectionComp N d β.hom
  have hi' : Function.Injective iL' := injective_modulePushforwardCounitApp f' F' e'
    (isSurjective_chartLift_chartBaseChangeAlongDiagram sq d.g d.comm b hb
      (isSurjective_chartLift_of_isIso f e))
  exact LinearMap.bijective_of_comp_liftBaseChange (A' := chartRing B S hS Y'.1 Y'.2 d.U)
    (modulePullbackChartBaseChange B S hS g N d) β.hom μ
    (fun n ↦ congrArg β.hom ((modulePullbackChartBaseChange_tmul B S hS g N d 1 n).trans
      (one_smul _ _)))
    (bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS g N hN d hU hV)
    (LinearMap.bijective_liftBaseChange_of_bijective_of_injective
      (A' := chartRing B S hS Y'.1 Y'.2 d.U) iL
      (bijective_modulePushforwardCounitApp_of_isIso_chartLift f F e) iL' hi' θP hθP μ fun n ↦
        (modulePushforwardCounitApp_moduleBaseChangeMap_chartSection sq F d b hb n).trans
          ((one_smul _ _).symm.trans (hθPt 1 (iL n)).symm))

/-- For an affine `f` and a quasi-coherent `F`, the morphism `g^* f_* F ⟶ f'_* (g')^* F` is
bijective over affine charts. -/
theorem bijective_moduleBaseChangeMap_app_val_app_of_isAffineHom (sq : IsPullback g' f' f g)
    (hf : IsAffineHom B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (d : ChartDiagram B S hS Y'.1 Y.1 g.hom)
    (hU : IsAffine (chartScheme d.U)) (hV : IsAffine (chartScheme d.V)) :
    Function.Bijective (((moduleBaseChangeMap f g f' g' sq.w).app F).val.app (op d.U)).hom := by
  obtain ⟨W, b, hb, hWa, hiso⟩ := exists_affine_chart_isIso_chartLift f hf d.V hV
  exact bijective_moduleBaseChangeMap_app_val_app_of_isIso_chartLift sq F hF
    (isQuasicoherentOnSite_modulePushforward_of_isAffineHom hf F hF) d hU hV b hb hWa

/-- For a cartesian square with `f : X ⟶ Y` affine and a quasi-coherent `F` on `X`, the morphism
`g^* f_* F ⟶ f'_* (g')^* F` is an isomorphism. -/
@[stacks 07U8 "base change"]
theorem isIso_moduleBaseChangeMap_app_of_isAffineHom (sq : IsPullback g' f' f g)
    (hf : IsAffineHom B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) :
    IsIso ((moduleBaseChangeMap f g f' g' sq.w).app F) :=
  isIso_of_bijective_affineChartDiagram B S hS g _ fun d hU hV ↦
    bijective_moduleBaseChangeMap_app_val_app_of_isAffineHom sq hf F hF d hU hV

/-- For a cartesian square with `f` affine and a quasi-coherent `F`, the modules `f'_* (g')^* F` and
`g^* f_* F` are isomorphic. -/
theorem nonempty_iso_modulePushforward_modulePullback_of_isAffineHom (sq : IsPullback g' f' f g)
    (hf : IsAffineHom B S hS f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) :
    Nonempty ((modulePushforward B S hS f').obj ((modulePullback B S hS g').obj F) ≅
      (modulePullback B S hS g).obj ((modulePushforward B S hS f).obj F)) :=
  have := isIso_moduleBaseChangeMap_app_of_isAffineHom sq hf F hF
  ⟨(asIso ((moduleBaseChangeMap f g f' g' sq.w).app F)).symm⟩

end Main

end AlgebraicGeometry.Space
