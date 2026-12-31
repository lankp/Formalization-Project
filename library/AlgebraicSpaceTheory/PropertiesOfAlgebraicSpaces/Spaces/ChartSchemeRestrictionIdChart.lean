/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeRestrictionIdChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Restriction to an étale chart and the étale pullback

Let $V$ be an étale chart of an algebraic space $X$. The restriction of a module to the Zariski site
of $V$ is the restriction of its pullback along $V \to X$ at the identity chart of $V$.

## Main results

* `AlgebraicGeometry.Space.restrictToChartScheme_eq_atIdEtaleChart`: the two restrictions are equal.
-/

public section

open CategoryTheory TopologicalSpace

universe v u

namespace AlgebraicGeometry.Space

/-- The restriction of presheaves of modules along $G$, followed by that along $K$ with a change of
rings, is the restriction along $G \circ K$. -/
private theorem pushforward_id_comp_eq {C : Type*} [Category C] {D : Type*} [Category D] {E : Type*}
    [Category E] {R : Eᵒᵖ ⥤ RingCat.{u}} {G : D ⥤ E} {P : Cᵒᵖ ⥤ RingCat.{u}} {K : C ⥤ D}
    (φ : P ⟶ K.op ⋙ (G.op ⋙ R)) :
    PresheafOfModules.pushforward.{v} (F := G) (𝟙 (G.op ⋙ R)) ⋙
        PresheafOfModules.pushforward.{v} (F := K) φ =
      PresheafOfModules.pushforward.{v} (F := K ⋙ G) φ :=
  rfl

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The sheaf of modules associated to a presheaf of modules on a scheme. -/
private noncomputable def zariskiSheafify (T : Scheme.{u})
    (P : PresheafOfModules.{u} T.ringCatSheaf.obj) : SheafOfModules.{u} T.ringCatSheaf := by
  let : HasSheafify (Opens.grothendieckTopology T) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite _ _
  let : (Opens.grothendieckTopology T).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _
  exact (PresheafOfModules.sheafification.{u} (𝟙 T.ringCatSheaf.obj)).obj P

/-- The sections of a presheaf of modules on the opens of an étale chart $U$. -/
private noncomputable def chartZariskiPresheafOf {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (U : SmallEtale B S hS Y)
    (Q : PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y hY).O)).obj) :
    PresheafOfModules.{u} (chartScheme U).ringCatSheaf.obj :=
  let catY : Category (PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y hY).O)).obj) :=
    inferInstance
  let catU : Category (PresheafOfModules.{u} (chartScheme U).ringCatSheaf.obj) := inferInstance
  @Functor.obj _ catY _ catU
    (PresheafOfModules.pushforward.{u} (chartSchemeRestrictionRingHom B S hS Y U)) Q

/-- The restriction of a module to an étale chart $U$ is the sheaf associated to its sections on the
opens of $U$. -/
private theorem restrictToChartScheme_eq_zariskiSheafify {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (U : SmallEtale B S hS Y)
    (N : Modules.{u, u} B S hS Y hY) :
    restrictToChartScheme B S hS Y hY N U =
      zariskiSheafify (chartScheme U)
        (chartZariskiPresheafOf B S hS hY U (SheafOfModules.uliftForPresentation N).val) :=
  rfl

section Etale

variable {X' X : AlgebraicSpaces B S hS} (p : X' ⟶ X) (hp : IsEtale B S hS p.hom)

/-- The restriction of a presheaf of modules on $X$ along an étale morphism $X' \to X$. -/
private noncomputable def etalePresheafPullback
    (Q : PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj) :
    PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X'.1 X'.2).O)).obj :=
  let catX : Category (PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj) :=
    inferInstance
  let catX' : Category (PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X'.1 X'.2).O)).obj) :=
    inferInstance
  @Functor.obj _ catX _ catX'
    (PresheafOfModules.pushforward.{u} (F := smallEtalePostcomp B S hS p hp)
      (𝟙 ((smallEtalePostcomp B S hS p hp).op ⋙
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj))) Q

/-- The restriction along an étale morphism commutes with the change of the universe of the
sections. -/
private theorem uliftForPresentation_etaleModulePullback_val (F : Modules.{u, u} B S hS X.1 X.2) :
    (SheafOfModules.uliftForPresentation ((etaleModulePullback B S hS p hp).obj F)).val =
      etalePresheafPullback B S hS p hp (SheafOfModules.uliftForPresentation F).val :=
  rfl

end Etale

section IdChart

variable (X : AlgebraicSpaces B S hS) (V : SmallEtale B S hS X.1)

/-- The restriction of a presheaf along $V \to X$ has the same sections on the opens of $V$ as the
presheaf. -/
private theorem chartZariskiPresheafOf_etalePresheafPullback
    (Q : PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj) :
    chartZariskiPresheafOf B S hS (chartSpace B S hS X V).2
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V))
        (etalePresheafPullback B S hS (chartToSpace B S hS X V)
          (isEtale_chartToSpace B S hS X V) Q) =
      chartZariskiPresheafOf B S hS X.2 V Q :=
  Functor.congr_obj
    (pushforward_id_comp_eq.{u, u}
      (R := ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj)
      (G := smallEtalePostcomp B S hS (chartToSpace B S hS X V)
        (isEtale_chartToSpace B S hS X V))
      (K := openChartFunctor B S hS (chartSpace B S hS X V).1
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V)))
      (chartSchemeRestrictionRingHom B S hS (chartSpace B S hS X V).1
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V))))
    Q

/-- The restriction of a module on $X$ to an étale chart $V$ is the restriction of its pullback
along $V \to X$ at the identity chart of $V$. -/
theorem restrictToChartScheme_eq_atIdEtaleChart (F : Modules.{u, u} B S hS X.1 X.2) :
    restrictToChartScheme B S hS X.1 X.2 F V =
      restrictToChartScheme B S hS (chartSpace B S hS X V).1 (chartSpace B S hS X V).2
        ((etaleModulePullback B S hS (chartToSpace B S hS X V)
          (isEtale_chartToSpace B S hS X V)).obj F)
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V)) := by
  have hP : chartZariskiPresheafOf B S hS (chartSpace B S hS X V).2
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V))
        (SheafOfModules.uliftForPresentation
          ((etaleModulePullback B S hS (chartToSpace B S hS X V)
            (isEtale_chartToSpace B S hS X V)).obj F)).val =
      chartZariskiPresheafOf B S hS X.2 V (SheafOfModules.uliftForPresentation F).val := by
    rw [uliftForPresentation_etaleModulePullback_val]
    exact chartZariskiPresheafOf_etalePresheafPullback B S hS X V _
  exact (restrictToChartScheme_eq_zariskiSheafify B S hS X.2 V F).trans
    ((congrArg (zariskiSheafify (chartScheme V)) hP.symm).trans
      (restrictToChartScheme_eq_zariskiSheafify B S hS (chartSpace B S hS X V).2
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V))
        ((etaleModulePullback B S hS (chartToSpace B S hS X V)
          (isEtale_chartToSpace B S hS X V)).obj F)).symm)

end IdChart

end AlgebraicGeometry.Space
