/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleBaseChangeAffineSpaceChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDirectImageCartesian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctionsPushforward
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicQuasicoherent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicRepresentableComparison
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMapChartFormula
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineBijective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Globalization
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Base change of modules along a morphism of affine schemes

Let $X' = X \times_Y Y'$ for a morphism $g \colon Y' \to Y$ of affine schemes and a morphism $f
\colon X \to Y$ of algebraic spaces, with projections $f' \colon X' \to Y'$ and $g' \colon X' \to
X$. For a quasi-coherent module $M$ on $Y'$, $f^*g_*M \cong g'_*f'^*M$.

## Main results

* `AlgebraicGeometry.Space.isIso_moduleBaseChangeMap_app_of_isAffineSpace`: this isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Counit

variable {X Y : AlgebraicSpaces B S hS}

/-- For a representable morphism $f \colon X \to Y$ and an étale chart $V$ of $Y$, $(f_*F)(V) \cong
F(X \times_Y V)$. -/
theorem bijective_modulePushforwardCounitApp_baseChangeChartDiagram (f : X ⟶ Y)
    (hr : yoneda.relativelyRepresentable f.hom) (F : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS Y.1) :
    Function.Bijective (modulePushforwardCounitApp B S hS f F
      (baseChangeChartDiagram B S hS f hr V)) := by
  have hd : baseChangeChartDiagram B S hS f hr V =
      chartDiagramOfIndex B S hS f V (chartBaseChangeArrow B S hS f hr V) :=
    ChartDiagram.ext B S hS _ _ rfl rfl
      (heq_of_eq (chartBaseChangeMap_chartBaseChangeArrow B S hS f hr V).symm)
  rw [hd]
  let j := indexOfChartDiagram B S hS f
    (chartDiagramOfIndex B S hS f V (chartBaseChangeArrow B S hS f hr V))
  have hπ : IsIso ((ranChartCone B S hS X (moduleSetSheaf B S hS X F).obj
      (chartBaseChange B S hS f V)).π.app j) :=
    (ranChartIsLimit B S hS X _ _).isIso_π_app_of_isInitial _
      ((chartBaseChangeArrowIsInitial B S hS f hr V).ofIso
        (eqToIso (indexOfChartDiagram_chartDiagramOfIndex B S hS f V _).symm))
  have hi : IsIso (((smallEtaleDirectImageRanIso B S hS f).hom.app
      (moduleSetSheaf B S hS X F)).hom.app (op V)) := inferInstance
  have e : modulePushforwardCounitApp B S hS f F
      (chartDiagramOfIndex B S hS f V (chartBaseChangeArrow B S hS f hr V)) =
      ((ranChartCone B S hS X (moduleSetSheaf B S hS X F).obj
        (chartBaseChange B S hS f V)).π.app j) ∘
      (((smallEtaleDirectImageRanIso B S hS f).hom.app
        (moduleSetSheaf B S hS X F)).hom.app (op V)) :=
    funext fun x ↦ moduleChartProjection_app B S hS f V j _ x
  rw [e]
  exact ((isIso_iff_bijective _).1 hπ).comp ((isIso_iff_bijective _).1 hi)

end Counit

section CounitEquiv

variable {X Y : AlgebraicSpaces B S hS}

/-- For étale charts $U \to V$ over $f$, the map $(f_*F)(V) \to F(U)$ as an additive equivalence, if
it is bijective. -/
def modulePushforwardCounitAddEquiv (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : Function.Bijective (modulePushforwardCounitApp B S hS f F d)) :
    ((modulePushforward B S hS f).obj F).val.obj (op d.V) ≃+ F.val.obj (op d.U) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (modulePushforwardCounitApp B S hS f F d)
    (modulePushforwardCounitApp_add B S hS f F d)) h

/-- The equivalence $(f_*F)(V) \cong F(U)$ is semilinear over $\mathcal O(V) \to \mathcal O(U)$. -/
theorem modulePushforwardCounitAddEquiv_smul (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (h : Function.Bijective (modulePushforwardCounitApp B S hS f F d))
    (r : chartRing B S hS Y.1 Y.2 d.V)
    (x : ((modulePushforward B S hS f).obj F).val.obj (op d.V)) :
    letI := chartDiagramAlgebra B S hS f d
    modulePushforwardCounitAddEquiv f F d h (r • x) =
      algebraMap (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 d.U) r •
        modulePushforwardCounitAddEquiv f F d h x :=
  modulePushforwardCounitApp_smul B S hS f F d r x

end CounitEquiv

/-- Let $S \otimes_R A \cong A'$ for commutative rings, let $P$, $Q_0$, $N$, $N'$ and $Q$ be modules
over $R$, $S$, $A$, $A'$ and $S$, with $S \otimes_R P \cong Q_0$ and $A' \otimes_A N \cong N'$, and
let $P \cong N$ and $Q \cong N'$ be semilinear bijections. A linear map $Q_0 \to Q$ compatible with
these isomorphisms is bijective. -/
private theorem bijective_of_isPushout_of_addEquiv {R S' A A' : Type u} [CommRing R] [CommRing S']
    [CommRing A] [CommRing A'] [Algebra R S'] [Algebra R A] [Algebra A A'] [Algebra S' A']
    (hpo : IsPushout (CommRingCat.ofHom (algebraMap R A)) (CommRingCat.ofHom (algebraMap R S'))
      (CommRingCat.ofHom (algebraMap A A')) (CommRingCat.ofHom (algebraMap S' A')))
    {P Q₀ N N' Q : Type*} [AddCommGroup P] [AddCommGroup Q₀] [AddCommGroup N] [AddCommGroup N']
    [AddCommGroup Q] [Module R P] [Module R Q₀] [Module S' Q₀] [IsScalarTower R S' Q₀] [Module A N]
    [Module A N'] [Module A' N'] [IsScalarTower A A' N'] [Module S' Q]
    (σ : P →ₗ[R] Q₀) (hσ : Function.Bijective (σ.liftBaseChange S'))
    (τ : N →ₗ[A] N') (hτ : Function.Bijective (τ.liftBaseChange A')) (ψ : Q₀ →ₗ[S'] Q)
    (eP : P ≃+ N) (eQ : Q ≃+ N') (hP : ∀ (r : R) p, eP (r • p) = algebraMap R A r • eP p)
    (hQ : ∀ (s : S') q, eQ (s • q) = algebraMap S' A' s • eQ q)
    (hc : ∀ p, eQ (ψ (σ p)) = τ (eP p)) : Function.Bijective ψ := by
  let : Algebra R A' := ((algebraMap S' A').comp (algebraMap R S')).toAlgebra
  have : IsScalarTower R A A' :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (congrArg (fun φ ↦ φ.hom r) hpo.w).symm
  have : IsScalarTower R S' A' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsPushout R S' A A' := (CommRingCat.isPushout_iff_isPushout.1 hpo).symm
  let : Module R Q := Module.compHom _ (algebraMap R S')
  have : IsScalarTower R S' Q := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hL := Algebra.IsPushout.bijective_liftBaseChange_of_addEquiv τ hτ
    (ψ.restrictScalars R ∘ₗ σ) eP eQ hP hQ hc
  have h : ψ ∘ₗ σ.liftBaseChange S' = (ψ.restrictScalars R ∘ₗ σ).liftBaseChange S' := by
    ext x
    simp
  refine (Function.Bijective.of_comp_iff ψ hσ).1 ?_
  rw [← LinearMap.coe_comp, h]
  exact hL

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
  (g' : X' ⟶ X)

/-- The base change map $f^*g_*M \to g'_*f'^*M$ sends the pullback of a section $s$ of $g_*M$ to the
pullback of $s$, as a section of $M$. -/
theorem modulePushforwardCounitApp_moduleBaseChangeMap_chartSection_of_comm
    (comm : f' ≫ g = g' ≫ f)
    (M : Modules.{u, u} B S hS Y'.1 Y'.2)
    {Z : SmallEtale B S hS X.1} {V : SmallEtale B S hS Y.1} {U : SmallEtale B S hS Y'.1}
    {U' : SmallEtale B S hS X'.1}
    (b : (SmallEtale.toOver B S hS X.1).obj Z ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (hb : Z.1.hom ≫ f.hom = yoneda.map b ≫ V.1.hom)
    (c : (SmallEtale.toOver B S hS Y'.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (hc : U.1.hom ≫ g.hom = yoneda.map c ≫ V.1.hom)
    (a : (SmallEtale.toOver B S hS X'.1).obj U' ⟶ (SmallEtale.toOver B S hS X.1).obj Z)
    (ha : U'.1.hom ≫ g'.hom = yoneda.map a ≫ Z.1.hom)
    (t : (SmallEtale.toOver B S hS X'.1).obj U' ⟶ (SmallEtale.toOver B S hS Y'.1).obj U)
    (ht : U'.1.hom ≫ f'.hom = yoneda.map t ≫ U.1.hom) (hat : t ≫ c = a ≫ b)
    (s : ((modulePushforward B S hS g).obj M).val.obj (op V)) :
    modulePushforwardCounitApp B S hS g' ((modulePullback B S hS f').obj M) ⟨U', Z, a, ha⟩
        (((moduleBaseChangeMap g f g' f' comm).app M).val.app (op Z)
          (modulePullbackChartSection B S hS f ((modulePushforward B S hS g).obj M)
            ⟨Z, V, b, hb⟩ s)) =
      modulePullbackChartSection B S hS f' M ⟨U', U, t, ht⟩
        (modulePushforwardCounitApp B S hS g M ⟨U, V, c, hc⟩ s) := by
  rw [← modulePullbackUnitSection_eq_modulePullbackChartSection,
    ← modulePullbackUnitSection_eq_modulePullbackChartSection]
  exact modulePushforwardCounitApp_moduleBaseChangeMap_unitSection comm M t c a b ht hc ha hb hat s

/-- Let $Z \to V$ and $U \to V$ be morphisms of affine étale charts over $f$ and $g$, and $U'$ the
affine étale chart $U \times_V Z$ of $X'$. Then $f^*g_*M \to g'_*f'^*M$ is bijective on the sections
over $Z$. -/
theorem bijective_moduleBaseChangeMap_app_of_chartSquare (comm : f' ≫ g = g' ≫ f)
    (M : Modules.{u, u} B S hS Y'.1 Y'.2) (hM : M.IsQuasicoherentOnSite)
    (hgM : ((modulePushforward B S hS g).obj M).IsQuasicoherentOnSite)
    {Z : SmallEtale B S hS X.1} {V : SmallEtale B S hS Y.1} {U : SmallEtale B S hS Y'.1}
    {U' : SmallEtale B S hS X'.1}
    (b : (SmallEtale.toOver B S hS X.1).obj Z ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (hb : Z.1.hom ≫ f.hom = yoneda.map b ≫ V.1.hom)
    (c : (SmallEtale.toOver B S hS Y'.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (hc : U.1.hom ≫ g.hom = yoneda.map c ≫ V.1.hom)
    (a : (SmallEtale.toOver B S hS X'.1).obj U' ⟶ (SmallEtale.toOver B S hS X.1).obj Z)
    (ha : U'.1.hom ≫ g'.hom = yoneda.map a ≫ Z.1.hom)
    (t : (SmallEtale.toOver B S hS X'.1).obj U' ⟶ (SmallEtale.toOver B S hS Y'.1).obj U)
    (ht : U'.1.hom ≫ f'.hom = yoneda.map t ≫ U.1.hom) (hat : t ≫ c = a ≫ b)
    (hZ : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj Z))
    (hV : IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj V))
    (hU : IsAffine ((SmallEtale.toOver B S hS Y'.1 ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hU' : IsAffine ((SmallEtale.toOver B S hS X'.1 ⋙ BigFppfOver.toScheme B S hS).obj U'))
    (hcU : Function.Bijective (modulePushforwardCounitApp B S hS g M ⟨U, V, c, hc⟩))
    (haU : Function.Bijective (modulePushforwardCounitApp B S hS g'
      ((modulePullback B S hS f').obj M) ⟨U', Z, a, ha⟩))
    (hpo : IsPushout (CommRingCat.ofHom (chartDiagramRestrict B S hS g ⟨U, V, c, hc⟩))
      (CommRingCat.ofHom (chartDiagramRestrict B S hS f ⟨Z, V, b, hb⟩))
      (CommRingCat.ofHom (chartDiagramRestrict B S hS f' ⟨U', U, t, ht⟩))
      (CommRingCat.ofHom (chartDiagramRestrict B S hS g' ⟨U', Z, a, ha⟩))) :
    Function.Bijective (((moduleBaseChangeMap g f g' f' comm).app M).val.app (op Z)).hom := by
  let := chartDiagramAlgebra B S hS f ⟨Z, V, b, hb⟩
  let := chartDiagramAlgebra B S hS g ⟨U, V, c, hc⟩
  let := chartDiagramAlgebra B S hS f' ⟨U', U, t, ht⟩
  let := chartDiagramAlgebra B S hS g' ⟨U', Z, a, ha⟩
  let := modulePullbackChartSectionModule B S hS f' M ⟨U', U, t, ht⟩
  have := modulePullbackChart_isScalarTower B S hS f' M ⟨U', U, t, ht⟩
  let N := (modulePushforward B S hS g).obj M
  let := modulePullbackChartSectionModule B S hS f N ⟨Z, V, b, hb⟩
  have := modulePullbackChart_isScalarTower B S hS f N ⟨Z, V, b, hb⟩
  refine bijective_of_isPushout_of_addEquiv hpo
    (modulePullbackChartSectionLinear B S hS f N ⟨Z, V, b, hb⟩)
    (bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS f N hgM
      ⟨Z, V, b, hb⟩ hZ hV)
    (modulePullbackChartSectionLinear B S hS f' M ⟨U', U, t, ht⟩)
    (bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS f' M hM
      ⟨U', U, t, ht⟩ hU' hU)
    (((moduleBaseChangeMap g f g' f' comm).app M).val.app (op Z)).hom
    (modulePushforwardCounitAddEquiv g M ⟨U, V, c, hc⟩ hcU)
    (modulePushforwardCounitAddEquiv g' ((modulePullback B S hS f').obj M) ⟨U', Z, a, ha⟩ haU)
    (modulePushforwardCounitAddEquiv_smul g M ⟨U, V, c, hc⟩ hcU)
    (modulePushforwardCounitAddEquiv_smul g' ((modulePullback B S hS f').obj M) ⟨U', Z, a, ha⟩
      haU) ?_
  intro s
  have hs : modulePullbackChartSectionLinear B S hS f N ⟨Z, V, b, hb⟩ s =
      modulePullbackChartSection B S hS f N ⟨Z, V, b, hb⟩ s := rfl
  rw [hs]
  exact modulePushforwardCounitApp_moduleBaseChangeMap_chartSection_of_comm f g f' g' comm M
    b hb c hc a ha t ht hat s

/-- For a cartesian square with $g$ representable and a morphism $b \colon Z \to V$ of étale charts
over $f$, the chart $Z \times_X X'$ of $X'$ is the fibre product of $Z$ and $V \times_Y Y'$ over
$V$, so for affine charts the rings of functions form a pushout. -/
private theorem exists_isPushout_chartDiagramRestrict (sq : IsPullback g'.hom f'.hom f.hom g.hom)
    (hr : yoneda.relativelyRepresentable g.hom) (hr' : yoneda.relativelyRepresentable g'.hom)
    {Z : SmallEtale B S hS X.1} {V : SmallEtale B S hS Y.1}
    (b : (SmallEtale.toOver B S hS X.1).obj Z ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (hb : Z.1.hom ≫ f.hom = yoneda.map b ≫ V.1.hom)
    (hZ : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj Z))
    (hV : IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj V))
    (hU : IsAffine ((SmallEtale.toOver B S hS Y'.1 ⋙ BigFppfOver.toScheme B S hS).obj
      ((smallBaseChange B S hS g hr).obj V))) :
    ∃ (t : (SmallEtale.toOver B S hS X'.1).obj ((smallBaseChange B S hS g' hr').obj Z) ⟶
        (SmallEtale.toOver B S hS Y'.1).obj ((smallBaseChange B S hS g hr).obj V))
      (ht : ((smallBaseChange B S hS g' hr').obj Z).1.hom ≫ f'.hom =
        yoneda.map t ≫ ((smallBaseChange B S hS g hr).obj V).1.hom),
      t ≫ hr.snd V.1.hom = hr'.snd Z.1.hom ≫ b ∧
      IsPushout
        (CommRingCat.ofHom (chartDiagramRestrict B S hS g (baseChangeChartDiagram B S hS g hr V)))
        (CommRingCat.ofHom (chartDiagramRestrict B S hS f ⟨Z, V, b, hb⟩))
        (CommRingCat.ofHom (chartDiagramRestrict B S hS f' ⟨_, _, t, ht⟩))
        (CommRingCat.ofHom
          (chartDiagramRestrict B S hS g' (baseChangeChartDiagram B S hS g' hr' Z))) := by
  have hcond : (hr'.fst Z.1.hom ≫ f'.hom) ≫ g.hom = yoneda.map (hr'.snd Z.1.hom ≫ b) ≫ V.1.hom := by
    rw [Category.assoc, ← sq.w, ← Category.assoc, hr'.w Z.1.hom, Category.assoc, hb,
      Functor.map_comp, Category.assoc]
  have ht := hr.lift_fst _ _ hcond
  have hat := hr.lift_snd _ _ hcond
  refine ⟨hr.lift _ _ hcond, ht.symm, hat, ?_⟩
  have hbig := (hr'.isPullback Z.1.hom).paste_horiz sq.flip
  rw [← ht, hb] at hbig
  have hpb := IsPullback.of_right hbig (by rw [← Functor.map_comp, ← Functor.map_comp, hat])
    (hr.isPullback V.1.hom)
  let : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_preservesLimitsOfShape _ _
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj Z.1.left) := hZ
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left) := hV
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (hr.pullback V.1.hom)) := hU
  have hpush := isPushout_appTop_of_isPullback
    ((IsPullback.of_map_of_faithful yoneda hpb).map (BigFppfOver.toScheme B S hS))
  exact hpush

/-- Let $X' = X \times_Y Y'$ for a morphism $g \colon Y' \to Y$ of affine schemes and a morphism
$f \colon X \to Y$ of algebraic spaces.  For a quasi-coherent module $M$ on $Y'$ the base change map
$f^*g_*M \to g'_*f'^*M$ is an isomorphism. -/
theorem isIso_moduleBaseChangeMap_app_of_isAffineSpace (sq : IsPullback g' f' f g)
    (hY : IsAffineSpace B S hS Y.1) (hY' : IsAffineSpace B S hS Y'.1)
    (M : Modules.{u, u} B S hS Y'.1 Y'.2) (hM : M.IsQuasicoherentOnSite) :
    IsIso ((moduleBaseChangeMap g f g' f' sq.w.symm).app M) := by
  have sqh := AlgebraicSpaces.isPullback_hom B S hS sq
  have hg : IsAffineHom B S hS g.hom := isAffineHom_of_isAffineSpace B S hS g.hom hY' hY
  have hg' : IsAffineHom B S hS g'.hom := isAffineHom_of_isPullback sqh.flip hg
  have hr := relativelyRepresentable_of_isAffineHom B S hS g hg
  have hr' := relativelyRepresentable_of_isAffineHom B S hS g' hg'
  obtain ⟨T, hT, ⟨e⟩⟩ := hY
  let V : SmallEtale B S hS Y.1 :=
    ⟨CostructuredArrow.mk e.inv, isEtaleChart_of_isIso B S hS T e.inv⟩
  have hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)) :=
    hT
  refine SmallEtale.isIso_of_bijective_app_of_isAffineChart B S hS X.1 X.2 _ fun Z hZ ↦ ?_
  let b : (SmallEtale.toOver B S hS X.1).obj Z ⟶ (SmallEtale.toOver B S hS Y.1).obj V :=
    yoneda.preimage (Z.1.hom ≫ f.hom ≫ e.hom)
  have hb : Z.1.hom ≫ f.hom = yoneda.map b ≫ V.1.hom := by
    change _ = yoneda.map (yoneda.preimage _) ≫ e.inv
    rw [Functor.map_preimage, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hU := isAffine_smallBaseChange_obj B S hS g hr hg V hV
  obtain ⟨t, ht, hat, hpo⟩ := exists_isPushout_chartDiagramRestrict f g f' g' sqh hr hr' b hb
    hZ hV hU
  exact bijective_moduleBaseChangeMap_app_of_chartSquare f g f' g' sq.w.symm M hM
    (isQuasicoherentOnSite_modulePushforward_of_isAffineHom B S hS g hg M hM)
    b hb _ (hr.w V.1.hom) _ (hr'.w Z.1.hom) t ht hat hZ hV hU
    (isAffine_smallBaseChange_obj B S hS g' hr' hg' Z hZ)
    (bijective_modulePushforwardCounitApp_baseChangeChartDiagram g hr M V)
    (bijective_modulePushforwardCounitApp_baseChangeChartDiagram g' hr' _ Z) hpo

end Square

end AlgebraicGeometry.Space
