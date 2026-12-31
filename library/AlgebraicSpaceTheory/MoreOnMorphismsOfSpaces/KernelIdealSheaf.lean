/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ConormalAlgebra.lean,
ConormalAlgebraAmbient.lean, ConormalAlgebraFunctorial.lean, ConormalSequenceKernelIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineSurjectiveIndexChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealVanishing
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite

/-!
# The ideal sheaves of composites

For a morphism `f : X ⟶ Y` of algebraic spaces, let `I_f` be the kernel of `𝒪_Y ⟶ f_* 𝒪_X`.

## Main definitions

* `kernelIdealSheafPushforwardMap`: for `i : Z ⟶ Y` and `c : Y ⟶ U`, the map
  `I_{i ≫ c} ⟶ c_* I_i` that pulls functions back along `c`.

## Main results

* `kernelIdealSheaf_le_comp`: for a commutative square `i ≫ g = f ≫ i'`, the ideal sheaf `I_{i'}` is
  contained in `I_{i ≫ g}`.
* `kernelIdealSheafPushforwardMap_app_eq_zero_iff`, `epi_kernelIdealSheafPushforwardMap`: for a
  closed immersion `c`, the sequence `0 ⟶ I_c ⟶ I_{i ≫ c} ⟶ c_* I_i ⟶ 0` is exact.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 09RS
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The sections of the structure sheaf of an algebraic space commute. -/
theorem structureRingSheaf_mul_comm (X : AlgebraicSpaces B S hS) (U : (SmallEtale B S hS X.1)ᵒᵖ)
    (a b : ToType ((structureRingSheaf B S hS X).obj.obj U)) : a * b = b * a :=
  mul_comm (G := ToType ((structureSheaf B S hS X.1 X.2).obj.obj U)) a b

/-- Let `i ≫ g = f ≫ i'` be a commutative square of algebraic spaces.  The ideal sheaf of `i'` is
contained in that of `i ≫ g`. -/
theorem kernelIdealSheaf_le_comp {Z X Z' X' : AlgebraicSpaces B S hS} (i : Z ⟶ X) (i' : Z' ⟶ X')
    (f : Z ⟶ Z') (g : X ⟶ X') (hsq : i ≫ g = f ≫ i') :
    kernelIdealSheaf B S hS i' ≤ kernelIdealSheaf B S hS (i ≫ g) := by
  have h : (i ≫ g).hom = f.hom ≫ i'.hom := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, hsq]
  refine fun V s hs ↦ (mem_ker_structureSharp_iff B S hS (i ≫ g) V.unop s).2 fun j ↦
    kernelIdealSheaf_le_ker_of_lift B S hS i' V.unop
      (chartBaseChangeMap B S hS (i ≫ g) V.unop j) (j.right.unop.1.hom ≫ f.hom) ?_ hs
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans
    (chartDiagramOfIndex B S hS (i ≫ g) V.unop j).comm)).symm

variable {Z Y U : AlgebraicSpaces B S hS} (i : Z ⟶ Y) (c : Y ⟶ U)

/-- Let `d` be a commutative diagram of étale charts `U'` of `Y` and `V'` of `U` over `c`.  The
pullback along `U' ⟶ V'` maps the ideal of `i ≫ c` on `V'` into the ideal of `i` on `U'`. -/
theorem mem_kernelIdealSheaf_chartDiagramPullback (d : ChartDiagram B S hS Y.1 U.1 c.hom)
    {s : ToType ((structureRingSheaf B S hS U).obj.obj (op d.V))}
    (hs : s ∈ (kernelIdealSheaf B S hS (i ≫ c)).obj (op d.V)) :
    (chartDiagramPullback B S hS c d).hom s ∈ (kernelIdealSheaf B S hS i).obj (op d.U) := by
  refine (mem_ker_structureSharp_iff B S hS i d.U _).2 fun j ↦ ?_
  have hj : (unop j.right).1.hom ≫ i.hom =
      yoneda.map (chartBaseChangeMap B S hS i d.U j) ≫ d.U.1.hom :=
    (chartDiagramOfIndex B S hS i d.U j).comm
  have hz : s ∈ RingHom.ker (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
      (chartBaseChangeMap B S hS i d.U j ≫ d.g)).op).hom := by
    refine kernelIdealSheaf_le_ker_of_chart B S hS (i ≫ c) d.V (unop j.right) _ ?_ hs
    rw [Functor.map_comp, Category.assoc, ← d.comm, ← reassoc_of% hj,
      ObjectProperty.FullSubcategory.comp_hom]
  rwa [Functor.map_comp, op_comp, Functor.map_comp] at hz

/-- The pullback of functions along `c`, as a compatible family of maps from the sections of the
ideal sheaf of `i ≫ c` on étale charts of `U` to those of the ideal sheaf of `i` on étale charts of
`Y`. -/
noncomputable def kernelIdealSheafFMap :
    ModuleFMap B S hS c (kernelIdealSheaf B S hS i).toSheafOfModules
      (kernelIdealSheaf B S hS (i ≫ c)).toSheafOfModules where
  app d s := ⟨(chartDiagramPullback B S hS c d).hom s.1,
    mem_kernelIdealSheaf_chartDiagramPullback B S hS i c d s.2⟩
  naturality d d' k j hkj s := by
    have h : Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
          ((SmallEtale.toOver B S hS U.1).map j)).op ≫
          Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map d'.g).op =
        Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map d.g).op ≫
          Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
            ((SmallEtale.toOver B S hS Y.1).map k)).op := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, ← Functor.map_comp,
        ← Functor.map_comp, hkj]
    exact Subtype.ext (ConcreteCategory.congr_hom h s.1)
  map_add d s t := Subtype.ext (map_add (chartDiagramPullback B S hS c d).hom s.1 t.1)
  map_smul d r s := Subtype.ext (map_mul (chartDiagramPullback B S hS c d).hom r s.1)

/-- The map `I_{i ≫ c} ⟶ c_* I_i` of ideal sheaves given by the pullback of functions along `c`. -/
noncomputable def kernelIdealSheafPushforwardMap :
    (kernelIdealSheaf B S hS (i ≫ c)).toSheafOfModules ⟶
      (modulePushforward B S hS c).obj (kernelIdealSheaf B S hS i).toSheafOfModules :=
  moduleFMapHom B S hS c _ _ (kernelIdealSheafFMap B S hS i c)

/-- On an étale chart of `Y` over a chart of `U`, the map `kernelIdealSheafPushforwardMap` is the
pullback of functions. -/
theorem moduleChartProjection_kernelIdealSheafPushforwardMap (V : SmallEtale B S hS U.1)
    (j : StructuredArrow (op (chartBaseChange B S hS c V)) (comparisonFunctor B S hS Y).op)
    (x : (kernelIdealSheaf B S hS (i ≫ c)).toSheafOfModules.val.obj (op V)) :
    ((moduleChartProjection B S hS c V j).app
        (moduleSetSheaf B S hS Y (kernelIdealSheaf B S hS i).toSheafOfModules)
        ((kernelIdealSheafPushforwardMap B S hS i c).val.app (op V) x)).1 =
      chartPullbackRingHom B S hS c V j x.1 := by
  have h := moduleChartProjection_app_moduleFMapSection B S hS c _ _
    (kernelIdealSheafFMap B S hS i c) V j x
  exact congrArg Subtype.val h

/-- The kernel of `I_{i ≫ c} ⟶ c_* I_i` is `I_c`. -/
theorem kernelIdealSheafPushforwardMap_app_eq_zero_iff (V : SmallEtale B S hS U.1)
    (x : (kernelIdealSheaf B S hS (i ≫ c)).toSheafOfModules.val.obj (op V)) :
    (kernelIdealSheafPushforwardMap B S hS i c).val.app (op V) x = 0 ↔
      x.1 ∈ (kernelIdealSheaf B S hS c).obj (op V) := by
  have h₀ : (kernelIdealSheafPushforwardMap B S hS i c).val.app (op V) 0 = 0 := map_zero _
  have h := moduleChartProjection_kernelIdealSheafPushforwardMap B S hS i c V
  refine ⟨fun hx ↦ (mem_ker_structureSharp_iff B S hS c V x.1).2 fun j ↦ ?_, fun hx ↦ ?_⟩
  · refine RingHom.mem_ker.2 ((h j x).symm.trans ?_)
    rw [hx.trans h₀.symm]
    exact (h j 0).trans (map_zero _)
  · refine Eq.trans (moduleChartProjection_ext B S hS c V _ fun j ↦ Subtype.ext ?_) h₀
    exact (h j x).trans ((((mem_ker_structureSharp_iff B S hS c V x.1).1 hx j).trans
      (map_zero _).symm).trans (h j 0).symm)

/-- For a submodule `N` of the structure sheaf of `Y`, the inclusion `c_* N ⟶ c_* 𝒪_Y` is on étale
charts of `Y` the inclusion of `N`. -/
private theorem moduleChartProjection_modulePushforward_map_ι
    (N : (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule) (V : SmallEtale B S hS U.1)
    (j : StructuredArrow (op (chartBaseChange B S hS c V)) (comparisonFunctor B S hS Y).op)
    (x : ((modulePushforward B S hS c).obj N.toSheafOfModules).val.obj (op V)) :
    (moduleChartProjection B S hS c V j).app (structureSetSheaf B S hS Y)
      (((modulePushforward B S hS c).map N.ι).val.app (op V) x) =
    ((moduleChartProjection B S hS c V j).app
      (moduleSetSheaf B S hS Y N.toSheafOfModules) x).1 := by
  have h := ConcreteCategory.congr_hom ((moduleChartProjection B S hS c V j).naturality
    ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map N.ι)) x
  exact h

/-- Let `c` be a closed immersion and `s` a function on an étale chart `W` of `U`.  If the pullback
of `s` to `Y ×_U W` lies in the ideal of `i`, then `s` lies in the ideal of `i ≫ c`. -/
private theorem mem_kernelIdealSheaf_comp (hc : IsClosedImmersion B S hS c.hom)
    (W : SmallEtale B S hS U.1) (s : ToType ((structureRingSheaf B S hS U).obj.obj (op W)))
    (hs : chartPullbackRingHom B S hS c W (chartBaseChangeArrow B S hS c hc.rep W) s ∈
      (kernelIdealSheaf B S hS i).obj (op ((smallBaseChange B S hS c hc.rep).obj W))) :
    s ∈ (kernelIdealSheaf B S hS (i ≫ c)).obj (op W) := by
  refine (mem_ker_structureSharp_iff B S hS (i ≫ c) W s).2 fun k ↦ ?_
  have hk : ((unop k.right).1.hom ≫ i.hom) ≫ c.hom =
      yoneda.map (chartBaseChangeMap B S hS (i ≫ c) W k) ≫ W.1.hom :=
    (Category.assoc _ _ _).trans (chartDiagramOfIndex B S hS (i ≫ c) W k).comm
  obtain ⟨ℓ, hℓ₂, hℓ₁⟩ : ∃ ℓ : (unop k.right).1.left ⟶ hc.rep.pullback W.1.hom,
      ℓ ≫ hc.rep.snd W.1.hom = chartBaseChangeMap B S hS (i ≫ c) W k ∧
        yoneda.map ℓ ≫ hc.rep.fst W.1.hom = (unop k.right).1.hom ≫ i.hom :=
    ⟨_, hc.rep.lift_snd _ _ hk, hc.rep.lift_fst _ _ hk⟩
  have h : (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map ℓ).op).hom
      (chartPullbackRingHom B S hS c W (chartBaseChangeArrow B S hS c hc.rep W) s) = 0 :=
    kernelIdealSheaf_le_ker_of_lift B S hS i ((smallBaseChange B S hS c hc.rep).obj W) _
      (unop k.right).1.hom hℓ₁ hs
  refine RingHom.mem_ker.2 (Eq.trans ?_ h)
  rw [chartPullbackRingHom, chartPullbackRingHom, chartBaseChangeMap_chartBaseChangeArrow, ← hℓ₂,
    Functor.map_comp, op_comp, Functor.map_comp]
  rfl

/-- For a closed immersion `c`, the map `I_{i ≫ c} ⟶ c_* I_i` is an epimorphism. -/
theorem epi_kernelIdealSheafPushforwardMap (hc : IsClosedImmersion B S hS c.hom) :
    Epi (kernelIdealSheafPushforwardMap B S hS i c) := by
  refine DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _ ⟨fun {V} t ↦ ?_⟩
  let N := kernelIdealSheaf B S hS i
  let T : ToType ((structureRingSheafDirectImage B S hS c).obj.obj (op V)) :=
    ((modulePushforward B S hS c).map N.ι).val.app (op V) t
  have : Sheaf.IsLocallySurjective (structureSharp B S hS c) :=
    isLocallySurjective_structureSharp B S hS c hc
  refine (SmallEtale.topology B S hS U.1).superset_covering ?_
    (Presheaf.imageSieve_mem (SmallEtale.topology B S hS U.1) (structureSharp B S hS c).hom T)
  rintro W m ⟨s, hs⟩
  let t' : ((modulePushforward B S hS c).obj N.toSheafOfModules).val.obj (op W) :=
    ((modulePushforward B S hS c).obj N.toSheafOfModules).val.map m.op t
  have h (j : StructuredArrow (op (chartBaseChange B S hS c W)) (comparisonFunctor B S hS Y).op) :
      chartPullbackRingHom B S hS c W j s = ((moduleChartProjection B S hS c W j).app
        (moduleSetSheaf B S hS Y N.toSheafOfModules) t').1 := by
    have ht : ((modulePushforward B S hS c).map N.ι).val.app (op W) t' =
        (structureRingSheafDirectImage B S hS c).obj.map m.op T :=
      PresheafOfModules.naturality_apply ((modulePushforward B S hS c).map N.ι).val m.op t
    rw [← moduleChartProjection_modulePushforward_map_ι B S hS c N W j t', ht]
    exact (moduleChartProjection_app_structureSharp B S hS c W j s).symm.trans (congrArg _ hs)
  refine ⟨⟨s, mem_kernelIdealSheaf_comp B S hS i c hc W s ?_⟩,
    moduleChartProjection_ext B S hS c W _ fun j ↦ Subtype.ext ?_⟩
  · rw [h]
    exact Subtype.prop _
  · exact (moduleChartProjection_kernelIdealSheafPushforwardMap B S hS i c W j _).trans (h j)

end AlgebraicGeometry.Space
