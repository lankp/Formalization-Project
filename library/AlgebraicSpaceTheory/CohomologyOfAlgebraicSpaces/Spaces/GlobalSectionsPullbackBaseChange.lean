/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GlobalSectionsPullbackBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModuleFMapCompDischarge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FittingIdealPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalFunctionsPullbackChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsPullbackChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeHorizontal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleBaseChangeSquare
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.BaseChangeMateHorizontalPasting
public import Preliminaries.ModulesOnSites.Sheaf.PullbackRightExact
public import Preliminaries.ModulesOnSites.ExtendScalarsBijectiveOfModel
public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare

/-!
# Global sections of an inverse image over affine bases

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.Cohomology.SiteModules (globalSectionsFunctor)
open DCAG.SheafOfModules.Tensor (ringSheaf)
open scoped ChangeOfRings

universe u

namespace CategoryTheory.Functor

/-- The sections of a presheaf of sets are its values at a terminal object. -/
theorem bijective_sections_eval_of_isTerminal {C : Type*} [Category* C] (F : Cᵒᵖ ⥤ Type*)
    {V : C} (hV : IsTerminal V) :
    Function.Bijective (fun s : F.sections ↦ s.1 (op V)) := by
  have key : ∀ (s : F.sections) (U : Cᵒᵖ), F.map (hV.from U.unop).op (s.1 (op V)) = s.1 U :=
    fun s U ↦ s.2 (hV.from U.unop).op
  refine ⟨fun s t h ↦ Subtype.ext (funext fun U ↦
    (key s U).symm.trans ((congrArg _ h).trans (key t U))), fun x ↦ ?_⟩
  refine ⟨⟨fun U ↦ F.map (hV.from U.unop).op x, fun {U U'} f ↦ ?_⟩, ?_⟩
  · rw [← Functor.map_comp_apply]
    exact congrArg (fun k ↦ F.map k x) (Quiver.Hom.unop_inj (hV.hom_ext _ _))
  · change F.map (hV.from V).op x = x
    rw [show hV.from V = 𝟙 V from hV.hom_ext _ _, op_id, Functor.map_id_apply]

end CategoryTheory.Functor

namespace AlgebraicGeometry.Space

/-- The ring of sections of a presheaf of rings is its value at a terminal object. -/
def sectionsSubringEvalEquiv {C : Type*} [Category* C] (R : Cᵒᵖ ⥤ RingCat.{u}) {V : C}
    (hV : IsTerminal V) : RingCat.sectionsSubring R ≃+* R.obj (op V) :=
  RingEquiv.ofBijective ((Pi.evalRingHom (fun j ↦ ToType (R.obj j)) (op V)).comp
      (RingCat.sectionsSubring R).subtype) <| by
    have h := Functor.bijective_sections_eval_of_isTerminal (R ⋙ forget RingCat.{u}) hV
    refine ⟨fun a b hab ↦ Subtype.ext ?_, fun x ↦ ?_⟩
    · exact congrArg Subtype.val (h.injective (a₁ := ⟨a.1, a.2⟩) (a₂ := ⟨b.1, b.2⟩) hab)
    · obtain ⟨s, hs⟩ := h.surjective x
      exact ⟨⟨s.1, s.2⟩, hs⟩

/-- The group of sections of a sheaf of modules is its value at a terminal object. -/
def sectionsEvalAddEquiv {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (M : SheafOfModules.{u} R) {V : C} (hV : IsTerminal V) :
    M.sections ≃+ M.val.obj (op V) :=
  AddEquiv.ofBijective (M := M.sections) (N := M.val.obj (op V))
    ({ toFun := fun s ↦ s.1 (op V)
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } : M.sections →+ M.val.obj (op V))
    (Functor.bijective_sections_eval_of_isTerminal (M.val.presheaf ⋙ forget _) hV)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Y Y' : AlgebraicSpaces B S hS}

/-- The inverse image of global sections `Γ(Y, 𝓝) ⟶ Γ(Y', g^* 𝓝)`. -/
def globalSectionsPullbackMap (g : Y' ⟶ Y) (N : Modules.{u, u} B S hS Y.1 Y.2) :
    (globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj N ⟶
      (globalSectionsRestrictScalars B S hS g).obj
        ((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS Y'.1 Y'.2).O)).obj
            ((modulePullback B S hS g).obj N)) :=
  (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).map
      ((modulePullbackAdjunction B S hS g).unit.app N) ≫
    (globalSectionsPushforwardIsoSite B S hS g).hom.app ((modulePullback B S hS g).obj N)

/-- The map `Γ(Y, 𝓝) ⟶ Γ(Y', g^* 𝓝)` is induced by the unit `𝓝 ⟶ g_* g^* 𝓝`. -/
theorem globalSectionsPullbackMap_eq (g : Y' ⟶ Y) (N : Modules.{u, u} B S hS Y.1 Y.2) :
    (globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).map
        ((modulePullbackAdjunction B S hS g).unit.app N) ≫
      (globalSectionsPushforwardIsoSite B S hS g).hom.app ((modulePullback B S hS g).obj N) =
    globalSectionsPullbackMap B S hS g N :=
  rfl

/-- The homomorphism `Γ(Y', 𝒪_{Y'}) ⊗ Γ(Y, 𝓝) ⟶ Γ(Y', g^* 𝓝)` of `Γ(Y', 𝒪_{Y'})`-modules, for the
tensor product over `Γ(Y, 𝒪_Y)`. -/
def globalSectionsPullbackBaseChange (g : Y' ⟶ Y) (N : Modules.{u, u} B S hS Y.1 Y.2) :
    (ModuleCat.extendScalars.{u + 1, u + 1, u + 1} (globalSectionsRingHomSite B S hS g)).obj
        ((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj N) ⟶
      (globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS Y'.1 Y'.2).O)).obj
        ((modulePullback B S hS g).obj N) :=
  ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u + 1, u + 1}
    (globalSectionsRingHomSite B S hS g)).homEquiv _ _).symm (globalSectionsPullbackMap B S hS g N)

/-- Over a chart, the inverse image of a global section `s` is the inverse image of the value of
`s`. -/
theorem globalSectionsPullbackMap_val_chartDiagram (g : Y' ⟶ Y)
    (N : Modules.{u, u} B S hS Y.1 Y.2)
    (s : (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)).obj N)
    (d : ChartDiagram B S hS Y'.1 Y.1 g.hom) :
    ((globalSectionsPullbackMap B S hS g N).hom s).1 (op d.U) =
      modulePullbackChartSection B S hS g N d (s.1 (op d.V)) :=
  modulePullbackGlobalSection_val_chartDiagram g N s d

section TerminalCharts

variable (g : Y' ⟶ Y) (N : Modules.{u, u} B S hS Y.1 Y.2)
    (d : ChartDiagram B S hS Y'.1 Y.1 g.hom) (hU : IsTerminal d.U) (hV : IsTerminal d.V)

/-- The inverse of the evaluation of global sections at a terminal chart is semilinear. -/
theorem sectionsEvalAddEquiv_symm_smul (r : chartRing B S hS Y.1 Y.2 d.V)
    (x : N.val.obj (op d.V)) :
    (sectionsEvalAddEquiv N hV).symm (r • x) =
      (sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj hV).symm r •
        (sectionsEvalAddEquiv N hV).symm x := by
  refine (sectionsEvalAddEquiv N hV).injective ?_
  rw [AddEquiv.apply_symm_apply]
  change r • x =
    (sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj hV)
        ((sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj
          hV).symm r) •
      (sectionsEvalAddEquiv N hV) ((sectionsEvalAddEquiv N hV).symm x)
  rw [RingEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- On terminal charts, the homomorphism `Γ(Y, 𝒪_Y) ⟶ Γ(Y', 𝒪_{Y'})` is the pullback of functions.
-/
theorem globalSectionsRingHomSite_sectionsSubringEvalEquiv_symm
    (r : chartRing B S hS Y.1 Y.2 d.V) :
    globalSectionsRingHomSite B S hS g
        ((sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj
          hV).symm r) =
      (sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y'.1 Y'.2).O).obj
          hU).symm (chartDiagramRestrict B S hS g d r) := by
  refine (sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y'.1 Y'.2).O).obj
    hU).injective ?_
  rw [RingEquiv.apply_symm_apply]
  have h := globalSectionsRingHomSite_val_chartDiagram B S hS g
    ((sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj hV).symm r)
    d
  refine h.trans ?_
  change chartDiagramRestrict B S hS g d
    ((sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj hV)
      ((sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj
        hV).symm r)) = chartDiagramRestrict B S hS g d r
  rw [RingEquiv.apply_symm_apply]

/-- The evaluation at a terminal chart of the global sections of `g^* 𝓝` is semilinear. -/
theorem sectionsEvalAddEquiv_smul_symm (a : chartRing B S hS Y'.1 Y'.2 d.U)
    (p : (globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS Y'.1 Y'.2).O)).obj
        ((modulePullback B S hS g).obj N)) :
    sectionsEvalAddEquiv ((modulePullback B S hS g).obj N) hU
        ((sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y'.1 Y'.2).O).obj
          hU).symm a • p) =
      a • sectionsEvalAddEquiv ((modulePullback B S hS g).obj N) hU p :=
  congrArg (fun t : chartRing B S hS Y'.1 Y'.2 d.U ↦
      t • sectionsEvalAddEquiv ((modulePullback B S hS g).obj N) hU p)
    ((sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y'.1 Y'.2).O).obj
      hU).apply_symm_apply a)

include hU hV in
/-- If `Y` and `Y'` have terminal affine charts and `𝓝` is quasi-coherent, then
`Γ(Y', 𝒪_{Y'}) ⊗ Γ(Y, 𝓝) ⟶ Γ(Y', g^* 𝓝)` is bijective. -/
theorem bijective_globalSectionsPullbackBaseChange (hN : N.IsQuasicoherentOnSite)
    (haU : IsAffine ((SmallEtale.toOver B S hS Y'.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U))
    (haV : IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V)) :
    Function.Bijective (globalSectionsPullbackBaseChange B S hS g N).hom := by
  let := chartDiagramAlgebra B S hS g d
  exact DCAG.ModuleCat.bijective_extendScalars_homEquiv_symm_of_model
    (globalSectionsRingHomSite B S hS g) (globalSectionsPullbackMap B S hS g N)
    (R := chartRing B S hS Y.1 Y.2 d.V) (R' := chartRing B S hS Y'.1 Y'.2 d.U)
    (Mc := N.val.obj (op d.V))
    (sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj hV).symm
    (sectionsSubringEvalEquiv (ringSheaf (smallEtaleRingedSite B S hS Y'.1 Y'.2).O).obj hU).symm
    (globalSectionsRingHomSite_sectionsSubringEvalEquiv_symm B S hS g d hU hV)
    (sectionsEvalAddEquiv N hV).symm (sectionsEvalAddEquiv_symm_smul B S hS g N d hV)
    (sectionsEvalAddEquiv ((modulePullback B S hS g).obj N) hU)
    (sectionsEvalAddEquiv_smul_symm B S hS g N d hU)
    (modulePullbackChartBaseChange B S hS g N d) (map_add _)
    (fun a x ↦ congrArg (a • ·) ((congrArg (modulePullbackChartSection B S hS g N d)
      ((sectionsEvalAddEquiv N hV).apply_symm_apply x).symm).trans
      (globalSectionsPullbackMap_val_chartDiagram B S hS g N
        ((sectionsEvalAddEquiv N hV).symm x) d).symm))
    (bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite B S hS g N hN d haU haV)

include hU hV in
/-- If `Y` and `Y'` have terminal affine charts and `𝓝` is quasi-coherent, then
`Γ(Y', 𝒪_{Y'}) ⊗ Γ(Y, 𝓝) ⟶ Γ(Y', g^* 𝓝)` is an isomorphism. -/
theorem isIso_globalSectionsPullbackBaseChange (hN : N.IsQuasicoherentOnSite)
    (haU : IsAffine ((SmallEtale.toOver B S hS Y'.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U))
    (haV : IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V)) :
    IsIso (globalSectionsPullbackBaseChange B S hS g N) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_globalSectionsPullbackBaseChange B S hS g N d hU hV hN haU haV)

end TerminalCharts

end AlgebraicGeometry.Space
