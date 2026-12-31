/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/AffineStage/ChartPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, documentation and imports revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineStage.SpecGlobalFunctions
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartLimitEqualizerPresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartSystemEtalePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescentToLimitSituation

/-!
# The charts of a descent situation and a presentation at a stage

Consider a descent situation `AlgebraicGeometry.Space.DescentSituation`: a directed inverse system
of quasi-compact and quasi-separated algebraic spaces with affine transition morphisms, a limit and
a stage. The rings of global functions of the stages, of the limit and of their affine charts have
models in the universe of the site. If the limit is affine, then the limit chart is the fibre
product of the limit with the spectrum of a presentation over a stage.

## Main results

* `AlgebraicGeometry.Space.DescentSituation.coordinateHom_comp_quotientMap`: the homomorphism out of
  the presentation over a stage given by the coordinates there, followed by restriction to the limit
  chart, is the base change of the presentations followed by the homomorphism given by the
  coordinates over the limit.
* `AlgebraicGeometry.Space.DescentSituation.specPoints_coordinateHom_comp_quotientMap`: the morphism
  from the limit chart to the spectrum of the presentation over the limit, followed by the base
  change of the presentations, is the projection to the chart of a stage followed by the morphism
  there.
* `AlgebraicGeometry.Space.DescentSituation.isPullback_toLimit_coordinateHom`: the limit chart is
  the fibre product of the limit with the spectrum of the presentation over a stage.
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The models of the global functions and the charts of a descent situation -/

namespace DescentSituation

section ChartModels

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : DescentSituation B S hS I)

/-- The transition map between the models of the rings of global functions of two stages, as a ring
homomorphism. -/
def modelTransition (i j : I) (h : i ≤ j) :
    globalFunctionsModel B S hS (D.stage i) →+* globalFunctionsModel B S hS (D.stage j) :=
  (stageModelEquiv D j).symm.toRingHom.comp
    ((globalFunctionsMap B S hS (D.transition h)).comp (stageModelEquiv D i).toRingHom)

/-- The map from the model of the ring of global functions of a stage to that of the limit, as a
ring homomorphism. -/
def modelProjection (i : I) :
    globalFunctionsModel B S hS (D.stage i) →+* globalFunctionsModel B S hS D.limitSpace :=
  (limitModelEquiv D).symm.toRingHom.comp
    ((globalFunctionsMap B S hS (D.projection i)).comp (stageModelEquiv D i).toRingHom)

/-- The models of the rings of global functions of the stages form a directed system, with
`modelTransition` as transition map. -/
theorem directedSystem_modelTransition :
    DirectedSystem (fun i : I ↦ globalFunctionsModel B S hS (D.stage i))
      (fun i j (h : i ≤ j) x ↦ D.modelTransition i j h x) :=
  directedSystem_globalFunctionsModel D

section Charts

variable {U₀ : BigAffineFppf B S hS}
  {chart : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.system.obj (op D.base)}
  (C : AffineChartSystem B S hS (op D.base) D.system U₀ chart)
  (hchart : IsEtaleChart B S hS (D.system.obj (op D.base)) (CostructuredArrow.mk chart))

/-- Restriction of the global functions of a stage to its chart, on the model. -/
noncomputable def stageChartHom (i : D.toLimitSituation.Stages) :
    globalFunctionsModel B S hS (D.stage i.1) →+*
      Γ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op i), ⊤) :=
  (globalFunctionsChartRestriction B S hS (D.stage i.1)
      (D.toLimitSituation.stagesEtaleChart C hchart i)).comp
    (globalFunctionsModelEquiv B S hS (D.stage i.1)).toRingHom

/-- Restriction of the global functions of the limit to the limit chart, on the model. -/
noncomputable def limitChartHom (L : AffineChartSystem.LimitBridge C) :
    globalFunctionsModel B S hS D.limitSpace →+*
      Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤) :=
  (globalFunctionsChartRestriction B S hS D.limitSpace
      (D.toLimitSituation.limitEtaleChart C L hchart)).comp
    (globalFunctionsModelEquiv B S hS D.limitSpace).toRingHom

/-- The projection of the limit chart to the chart of a stage is compatible with the maps of the
charts to the spaces. -/
private theorem yoneda_map_cone_π_comp_stageMap (L : AffineChartSystem.LimitBridge C)
    (i : D.toLimitSituation.Stages) :
    yoneda.map (L.cone.π.app
        ((LimitSituation.stagesOverEquivalence D.toLimitSituation).functor.obj (op i)))
        ≫ C.stageMap
          ((LimitSituation.stagesOverEquivalence D.toLimitSituation).functor.obj (op i))
      = D.toLimitSituation.limitChartToSpace C L
        ≫ D.toLimitSituation.π.app (op i.1) :=
  (L.toLimit_comp_limitπ
      ((LimitSituation.stagesOverEquivalence D.toLimitSituation).functor.obj (op i))).symm.trans
    (((congrArg (fun z ↦ L.toLimit ≫ z)
        (D.toLimitSituation.limitIso_hom_comp_π (op i.1))).symm).trans
      (Category.assoc _ _ _).symm)

/-- For a global function on a stage, the restriction to the chart of the stage followed by the
pullback to the limit chart is the pullback to the limit followed by the restriction to the limit
chart. -/
theorem appTop_stagesSchemeCone_π_stageChartHom (L : AffineChartSystem.LimitBridge C)
    (i : D.toLimitSituation.Stages)
    (x : globalFunctionsModel B S hS (D.stage i.1)) :
    (((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app (op i)).appTop).hom
        (D.stageChartHom C hchart i x)
      = D.limitChartHom C hchart L (D.modelProjection i.1 x) := by
  have hcoh := globalFunctionsChartRestriction_globalFunctionsMap B S hS (D.projection i.1)
    (D.toLimitSituation.limitEtaleChart C L hchart)
    (D.toLimitSituation.stagesEtaleChart C hchart i)
    (L.cone.π.app
      ((LimitSituation.stagesOverEquivalence D.toLimitSituation).functor.obj (op i)))
    (D.yoneda_map_cone_π_comp_stageMap C L i)
    (globalFunctionsModelEquiv B S hS (D.stage i.1) x)
  refine hcoh.symm.trans ?_
  exact congrArg (globalFunctionsChartRestriction B S hS D.limitSpace
      (D.toLimitSituation.limitEtaleChart C L hchart))
    ((limitModelEquiv D).apply_symm_apply _).symm

/-- For a global function on a stage, restriction to the chart commutes with pullback to a later
stage. -/
theorem appTop_stagesSchemeDiagram_map_stageChartHom
    {i j : D.toLimitSituation.Stages} (h : i ≤ j)
    (x : globalFunctionsModel B S hS (D.stage i.1)) :
    (((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map (homOfLE h).op).appTop).hom
        (D.stageChartHom C hchart i x)
      = D.stageChartHom C hchart j (D.modelTransition i.1 j.1 h x) := by
  have hcoh := globalFunctionsChartRestriction_globalFunctionsMap B S hS (D.transition h)
    (D.toLimitSituation.stagesEtaleChart C hchart j)
    (D.toLimitSituation.stagesEtaleChart C hchart i)
    (C.siteDiagram.map
      ((LimitSituation.stagesOverEquivalence D.toLimitSituation).functor.map (homOfLE h).op))
    (C.stageMap_naturality _)
    (globalFunctionsModelEquiv B S hS (D.stage i.1) x)
  refine hcoh.symm.trans ?_
  exact congrArg (globalFunctionsChartRestriction B S hS (D.stage j.1)
      (D.toLimitSituation.stagesEtaleChart C hchart j))
    ((stageModelEquiv D j.1).apply_symm_apply _).symm

/-- The rings of global functions of the charts of the stages form a directed system. -/
theorem directedSystem_appTop_stagesSchemeDiagram :
    DirectedSystem (fun i : D.toLimitSituation.Stages ↦
        (Γ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op i), ⊤) : Type u))
      (fun i j (h : i ≤ j) x ↦
        (((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map
          (homOfLE h).op).appTop).hom x) := by
  constructor
  · intro i x
    have h0 : (LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map
          ((homOfLE (le_refl i)).op : (op i : (D.toLimitSituation.Stages)ᵒᵖ) ⟶ op i)
        = 𝟙 _ :=
      (congrArg (LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map
        (Subsingleton.elim ((homOfLE (le_refl i)).op :
          (op i : (D.toLimitSituation.Stages)ᵒᵖ) ⟶ op i) (𝟙 (op i)))).trans
        ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map_id (op i))
    refine (congrArg (fun g :
        (LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op i) ⟶
        (LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op i) ↦
      (Scheme.Hom.appTop g).hom x) h0).trans ?_
    rfl
  · intro k j i hij hjk x
    have h0 : (LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map
          ((homOfLE (hij.trans hjk)).op : (op k : (D.toLimitSituation.Stages)ᵒᵖ) ⟶ op i)
        = (LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map (homOfLE hjk).op ≫
          (LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map (homOfLE hij).op :=
      (congrArg (LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map
        (Subsingleton.elim ((homOfLE (hij.trans hjk)).op :
            (op k : (D.toLimitSituation.Stages)ᵒᵖ) ⟶ op i)
          ((homOfLE hjk).op ≫ (homOfLE hij).op))).trans
        ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).map_comp _ _)
    refine Eq.trans ?_ (congrArg (fun g :
        (LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op k) ⟶
        (LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op i) ↦
      (Scheme.Hom.appTop g).hom x) h0).symm
    exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop _ _).symm x

/-- The morphism from the limit chart to the spectrum of the global functions of a stage through the
limit is given by the homomorphism out of the global functions of that stage through those of the
limit. -/
private theorem yonedaEquiv_limitEtaleChart_comp_π_comp (L : AffineChartSystem.LimitBridge C)
    (m : D.toLimitSituation.Stages)
    {p : (D.stage m.1).obj ⟶ schemePoints B S hS
        (Spec (CommRingCat.of (globalFunctionsModel B S hS (D.stage m.1))))}
    (hp : yonedaEquiv ((D.toLimitSituation.stagesEtaleChart C hchart m).obj.hom ≫ p)
      = specMapOfGlobalHom (globalFunctionsModel B S hS (D.stage m.1))
          (D.stageChartHom C hchart m)) :
    yonedaEquiv ((D.toLimitSituation.limitEtaleChart C L hchart).obj.hom ≫
        D.toLimitSituation.π.app (op m.1) ≫ p)
      = specMapOfGlobalHom (globalFunctionsModel B S hS (D.stage m.1))
          ((D.limitChartHom C hchart L).comp (D.modelProjection m.1)) := by
  have hstep : (D.toLimitSituation.limitEtaleChart C L hchart).obj.hom ≫
        D.toLimitSituation.π.app (op m.1) ≫ p
      = yoneda.map (L.cone.π.app
          ((LimitSituation.stagesOverEquivalence D.toLimitSituation).functor.obj (op m)))
        ≫ ((D.toLimitSituation.stagesEtaleChart C hchart m).obj.hom ≫ p) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z ↦ z ≫ p) (D.yoneda_map_cone_π_comp_stageMap C L m).symm).trans
        (Category.assoc _ _ _))
  refine (congrArg yonedaEquiv hstep).trans ((yonedaEquiv_naturality _ _).symm.trans ?_)
  refine (congrArg (fun z ↦ (BigFppfOver.toScheme B S hS).map
    (L.cone.π.app ((LimitSituation.stagesOverEquivalence D.toLimitSituation).functor.obj
      (op m))) ≫ z) hp).trans ((comp_specMapOfGlobalHom _ _ _).trans ?_)
  exact congrArg (specMapOfGlobalHom (globalFunctionsModel B S hS (D.stage m.1)))
    (RingHom.ext fun z ↦ D.appTop_stagesSchemeCone_π_stageChartHom C hchart L m z)

/-- The canonical morphism from the limit to the spectrum of a model of its global functions,
composed with the map to the spectrum of a stage, is the projection to the stage followed by the
canonical morphism there. -/
theorem specPoints_comp_schemePointsMap_modelProjection
    (L : AffineChartSystem.LimitBridge C) (hchartSurj : IsSurjective B S hS chart)
    (m : D.toLimitSituation.Stages)
    {pA : D.limitSpace.obj ⟶ schemePoints B S hS
        (Spec (CommRingCat.of (globalFunctionsModel B S hS D.limitSpace)))}
    (hpA : yonedaEquiv ((D.toLimitSituation.limitEtaleChart C L hchart).obj.hom ≫ pA)
      = specMapOfGlobalHom (globalFunctionsModel B S hS D.limitSpace)
          (D.limitChartHom C hchart L))
    {p : (D.stage m.1).obj ⟶ schemePoints B S hS
        (Spec (CommRingCat.of (globalFunctionsModel B S hS (D.stage m.1))))}
    (hp : yonedaEquiv ((D.toLimitSituation.stagesEtaleChart C hchart m).obj.hom ≫ p)
      = specMapOfGlobalHom (globalFunctionsModel B S hS (D.stage m.1))
          (D.stageChartHom C hchart m)) :
    pA ≫ schemePointsMap B S hS (Spec.map (CommRingCat.ofHom (D.modelProjection m.1)))
      = D.toLimitSituation.π.app (op m.1) ≫ p := by
  refine hom_ext_of_etale_surjective_chart B S hS D.limitAlgebraicSpace
    (isSheaf_schemePoints B S hS _)
    (D.toLimitSituation.limitEtaleChart C L hchart).obj.hom
    ((presheafSurjective_iff_isSurjective_yoneda B S hS D.limitSpace.obj
      D.limitAlgebraicSpace _ _).2
      (D.toLimitSituation.isSurjective_limitEtaleChart C L hchart hchartSurj))
    (D.toLimitSituation.limitEtaleChart C L hchart).property ?_
  refine yonedaEquiv.injective (Eq.trans ?_
    (D.yonedaEquiv_limitEtaleChart_comp_π_comp C hchart L m hp).symm)
  refine (congrArg yonedaEquiv (Category.assoc _ _ _).symm).trans ?_
  refine (yonedaEquiv_comp_schemePointsMap B S hS _ _).trans ?_
  exact (congrArg (fun z ↦ z ≫ Spec.map (CommRingCat.ofHom (D.modelProjection m.1))) hpA).trans
    (specMapOfGlobalHom_comp_Spec_map _ _ _ _)

/-- Over a terminal base, suppose that the limit `X` of a descent situation is affine, and let the
functions `t` give an isomorphism of a presented algebra over `Γ(X)` with the global functions of
the limit chart. Then the limit chart is the fibre product of `X` with the spectrum of the presented
algebra, over the spectrum of `Γ(X)` ([Stacks Project, Tag 084U]). -/
theorem isPullback_coordinateHom_limit (L : AffineChartSystem.LimitBridge C)
    (hterminal : IsTerminal S) {n : ℕ}
    (glim : Fin n → MvPolynomial (Fin n) (globalFunctionsModel B S hS D.limitSpace))
    (t : Fin n → Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤))
    (hrel : ∀ l, MvPolynomial.eval₂ (D.limitChartHom C hchart L) t (glim l) = 0)
    (hbij : Function.Bijective (coordinateHom glim (D.limitChartHom C hchart L) t hrel))
    {pA : D.limitSpace.obj ⟶ schemePoints B S hS
        (Spec (CommRingCat.of (globalFunctionsModel B S hS D.limitSpace)))}
    (hpAiso : IsIso pA)
    (hpA : yonedaEquiv ((D.toLimitSituation.limitEtaleChart C L hchart).obj.hom ≫ pA)
      = specMapOfGlobalHom (globalFunctionsModel B S hS D.limitSpace)
          (D.limitChartHom C hchart L)) :
    IsPullback
      (yonedaEquiv.symm (specMapOfGlobalHom (presentationAlgebra glim)
          (coordinateHom glim (D.limitChartHom C hchart L) t hrel)) :
        yoneda.obj L.cone.pt ⟶ schemePoints B S hS
          (Spec (CommRingCat.of (presentationAlgebra glim))))
      (D.toLimitSituation.limitChartToSpace C L)
      (schemePointsMap B S hS
        (Spec.map (CommRingCat.ofHom (presentationStructureHom glim)))) pA := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj L.cone.pt) := L.isAffine_pt
  have h1 : IsIso (yonedaEquiv.symm (specMapOfGlobalHom (presentationAlgebra glim)
      (coordinateHom glim (D.limitChartHom C hchart L) t hrel)) :
      yoneda.obj L.cone.pt ⟶ schemePoints B S hS
        (Spec (CommRingCat.of (presentationAlgebra glim)))) :=
    isIso_yonedaEquiv_symm_specMapOfGlobalHom B S hS hterminal L.cone.pt
      (presentationAlgebra glim) (coordinateHom glim (D.limitChartHom C hchart L) t hrel) hbij
  exact @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _ h1 hpAiso
    ⟨(commSq_chart_specOfGlobalFunctions B S hS D.limitSpace
      (D.toLimitSituation.limitEtaleChart C L hchart)
      (globalFunctionsModel B S hS D.limitSpace)
      (globalFunctionsModelEquiv B S hS D.limitSpace) glim t hrel pA hpA).symm⟩

/-- The homomorphism out of the presentation over a stage given by the coordinates there, followed
by restriction to the limit chart, is the base change of the presentations followed by the
homomorphism given by the coordinates over the limit. -/
theorem coordinateHom_comp_quotientMap (L : AffineChartSystem.LimitBridge C)
    (m : D.toLimitSituation.Stages) {n : ℕ}
    (g' : Fin n → MvPolynomial (Fin n) (globalFunctionsModel B S hS (D.stage m.1)))
    (y : Fin n → Γ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op m), ⊤))
    (hyrel : ∀ l, MvPolynomial.eval₂ (D.stageChartHom C hchart m) y (g' l) = 0)
    (t : Fin n → Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤))
    (hyt : ∀ k, (((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app
      (op m)).appTop).hom (y k) = t k)
    (hrel : ∀ l, MvPolynomial.eval₂ (D.limitChartHom C hchart L) t
      ((fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k)) l) = 0) :
    (coordinateHom (fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k))
          (D.limitChartHom C hchart L) t hrel).comp
        (Ideal.quotientMap
          (Ideal.span (Set.range fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k)))
          (MvPolynomial.map (D.modelProjection m.1))
          (span_range_le_comap_map_span_range (D.modelProjection m.1) g'))
      = ((((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app
            (op m)).appTop).hom).comp
          (coordinateHom g' (D.stageChartHom C hchart m) y hyrel) := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun k ↦ ?_))
  · simp only [RingHom.comp_apply]
    rw [Ideal.quotientMap_mk, MvPolynomial.map_C]
    refine (RingHom.congr_fun (coordinateHom_comp_presentationStructureHom
      (fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k))
      (D.limitChartHom C hchart L) t hrel) (D.modelProjection m.1 a)).trans ?_
    refine ((congrArg (fun z ↦ (((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app
        (op m)).appTop).hom z)
      (RingHom.congr_fun (coordinateHom_comp_presentationStructureHom g'
        (D.stageChartHom C hchart m) y hyrel) a)).trans
      (D.appTop_stagesSchemeCone_π_stageChartHom C hchart L m a)).symm
  · simp only [RingHom.comp_apply]
    rw [Ideal.quotientMap_mk, MvPolynomial.map_X]
    refine (coordinateHom_mk_X (fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k))
      (D.limitChartHom C hchart L) t hrel k).trans ?_
    exact ((congrArg (fun z ↦ (((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app
        (op m)).appTop).hom z)
      (coordinateHom_mk_X g' (D.stageChartHom C hchart m) y hyrel k)).trans (hyt k)).symm

/-- The morphism from the limit chart to the spectrum of the presentation over the limit, followed
by the base change of the presentations, is the projection to the chart of a stage followed by the
morphism there. -/
theorem specPoints_coordinateHom_comp_quotientMap (L : AffineChartSystem.LimitBridge C)
    (m : D.toLimitSituation.Stages) {n : ℕ}
    (g' : Fin n → MvPolynomial (Fin n) (globalFunctionsModel B S hS (D.stage m.1)))
    (y : Fin n → Γ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op m), ⊤))
    (hyrel : ∀ l, MvPolynomial.eval₂ (D.stageChartHom C hchart m) y (g' l) = 0)
    (t : Fin n → Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤))
    (hyt : ∀ k, (((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app
      (op m)).appTop).hom (y k) = t k)
    (hrel : ∀ l, MvPolynomial.eval₂ (D.limitChartHom C hchart L) t
      ((fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k)) l) = 0) :
    (yonedaEquiv.symm (specMapOfGlobalHom
          (presentationAlgebra fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k))
          (coordinateHom (fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k))
            (D.limitChartHom C hchart L) t hrel)) :
        yoneda.obj L.cone.pt ⟶ schemePoints B S hS (Spec (CommRingCat.of
          (presentationAlgebra fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k)))))
        ≫ schemePointsMap B S hS (Spec.map (CommRingCat.ofHom
            (Ideal.quotientMap
              (Ideal.span (Set.range fun k ↦
                MvPolynomial.map (D.modelProjection m.1) (g' k)))
              (MvPolynomial.map (D.modelProjection m.1))
              (span_range_le_comap_map_span_range (D.modelProjection m.1) g'))))
      = yoneda.map (L.cone.π.app
          ((LimitSituation.stagesOverEquivalence D.toLimitSituation).functor.obj (op m)))
        ≫ yonedaEquiv.symm (specMapOfGlobalHom (presentationAlgebra g')
            (coordinateHom g' (D.stageChartHom C hchart m) y hyrel)) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp_schemePointsMap, Equiv.apply_symm_apply,
    specMapOfGlobalHom_comp_Spec_map, ← yonedaEquiv_naturality, schemePoints_map,
    Equiv.apply_symm_apply, comp_specMapOfGlobalHom]
  exact congrArg (specMapOfGlobalHom (presentationAlgebra g'))
    (D.coordinateHom_comp_quotientMap C hchart L m g' y hyrel t hyt hrel)

/-- The comparison of the limit space with the limit of the system is compatible with the
projections to the stages. -/
private theorem limitIso_inv_comp_π (i : I) :
    D.toLimitSituation.limitIso.inv ≫ limit.π D.toLimitSituation.system (op i) =
      D.toLimitSituation.π.app (op i) := by
  rw [← D.toLimitSituation.limitIso_hom_comp_π (op i), Iso.inv_hom_id_assoc]

/-- The limit chart is the fibre product of the limit with the spectrum of the presentation over a
stage. -/
theorem isPullback_toLimit_coordinateHom (L : AffineChartSystem.LimitBridge C)
    (hterminal : IsTerminal S) (hchartSurj : IsSurjective B S hS chart)
    (m : D.toLimitSituation.Stages) {n : ℕ}
    (g' : Fin n → MvPolynomial (Fin n) (globalFunctionsModel B S hS (D.stage m.1)))
    (y : Fin n → Γ((LimitSituation.stagesSchemeDiagram D.toLimitSituation C).obj (op m), ⊤))
    (hyrel : ∀ l, MvPolynomial.eval₂ (D.stageChartHom C hchart m) y (g' l) = 0)
    (t : Fin n → Γ((LimitSituation.stagesSchemeCone D.toLimitSituation C L).pt, ⊤))
    (hyt : ∀ k, (((LimitSituation.stagesSchemeCone D.toLimitSituation C L).π.app
      (op m)).appTop).hom (y k) = t k)
    (hrel : ∀ l, MvPolynomial.eval₂ (D.limitChartHom C hchart L) t
      ((fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k)) l) = 0)
    (hbij : Function.Bijective
      (coordinateHom (fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k))
        (D.limitChartHom C hchart L) t hrel))
    {pA : D.limitSpace.obj ⟶ schemePoints B S hS
        (Spec (CommRingCat.of (globalFunctionsModel B S hS D.limitSpace)))}
    (hpAiso : IsIso pA)
    (hpA : yonedaEquiv ((D.toLimitSituation.limitEtaleChart C L hchart).obj.hom ≫ pA)
      = specMapOfGlobalHom (globalFunctionsModel B S hS D.limitSpace)
          (D.limitChartHom C hchart L))
    {p : (D.stage m.1).obj ⟶ schemePoints B S hS
        (Spec (CommRingCat.of (globalFunctionsModel B S hS (D.stage m.1))))}
    (hp : yonedaEquiv ((D.toLimitSituation.stagesEtaleChart C hchart m).obj.hom ≫ p)
      = specMapOfGlobalHom (globalFunctionsModel B S hS (D.stage m.1))
          (D.stageChartHom C hchart m)) :
    IsPullback L.toLimit
      (yoneda.map (L.cone.π.app
          ((LimitSituation.stagesOverEquivalence D.toLimitSituation).functor.obj (op m)))
        ≫ yonedaEquiv.symm (specMapOfGlobalHom (presentationAlgebra g')
            (coordinateHom g' (D.stageChartHom C hchart m) y hyrel)))
      (limit.π D.system (op m.1) ≫ p)
      (schemePointsMap B S hS
        (Spec.map (CommRingCat.ofHom (presentationStructureHom g')))) := by
  have hL := D.isPullback_coordinateHom_limit C hchart L hterminal
    (fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k)) t hrel hbij hpAiso hpA
  have hR : IsPullback
      (schemePointsMap B S hS (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k)))
        (MvPolynomial.map (D.modelProjection m.1))
        (span_range_le_comap_map_span_range (D.modelProjection m.1) g')))))
      (schemePointsMap B S hS (Spec.map (CommRingCat.ofHom (presentationStructureHom
        fun k ↦ MvPolynomial.map (D.modelProjection m.1) (g' k)))))
      (schemePointsMap B S hS
        (Spec.map (CommRingCat.ofHom (presentationStructureHom g'))))
      (schemePointsMap B S hS
        (Spec.map (CommRingCat.ofHom (D.modelProjection m.1)))) :=
    isPullback_schemePointsMap B S hS
      (((isPushout_presentationAlgebra_baseChange (D.modelProjection m.1) g'
        (span_range_le_comap_map_span_range (D.modelProjection m.1) g')).op).map Scheme.Spec)
  have hpaste := (hL.paste_horiz hR).flip
  rw [D.specPoints_coordinateHom_comp_quotientMap C hchart L m g' y hyrel t hyt hrel] at hpaste
  refine hpaste.of_iso (Iso.refl _) D.toLimitSituation.limitIso.symm (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
    exact (Category.assoc L.toLimit D.toLimitSituation.limitIso.hom _).trans
      ((congrArg (L.toLimit ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))
  · simp
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
    refine (D.specPoints_comp_schemePointsMap_modelProjection C hchart L hchartSurj m
      hpA hp).trans ?_
    exact ((congrArg (fun z ↦ z ≫ p) (D.limitIso_inv_comp_π m.1)).symm).trans (Category.assoc _ _ _)
  · simp


end Charts

end ChartModels

end DescentSituation

end AlgebraicGeometry.Space

end
