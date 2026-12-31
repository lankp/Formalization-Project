/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorFinitePresentation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic

/-!
# Tensor products of modules of finite presentation

## Main definitions

* `AlgebraicGeometry.SheafOfModules.tensorPresentationOver`: the presentation of `(F ⊗ G)|_U` given
  by presentations of `F|_U` and `G|_U`.
* `AlgebraicGeometry.SheafOfModules.tensorPresentationOverInf`: the presentation of
  `(F ⊗ G)|_{U ∩ V}` given by presentations of `F|_U` and `G|_V`.

## Main results

* `AlgebraicGeometry.SheafOfModules.tensorSheaf_isFinitePresentation`: the tensor product of two
  modules of finite presentation on a ringed space is of finite presentation ([Stacks, Tag 01CE]).

## References

* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits TopologicalSpace

universe v u w

namespace DCAG.SheafOfModules.TensorProduct

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [UnivLE.{max v u, w}]
  [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [HasSheafify J AddCommGrpCat.{w}]
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))

omit [UnivLE.{max v u, w}] [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
/-- The tensor product of two finite presentations is finite. -/
theorem tensorPresentation_isFinite
    {F G : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪)}
    (P : F.Presentation) (Q : G.Presentation)
    [hP : P.IsFinite] [hQ : Q.IsFinite] :
    (tensorPresentation 𝒪 h𝒪 P Q).IsFinite := by
  let _ : Finite P.generators.I := hP.isFiniteType_generators.finite
  let _ : Finite P.relations.I := hP.isFiniteType_relations.finite
  let _ : Finite Q.generators.I := hQ.isFiniteType_generators.finite
  let _ : Finite Q.relations.I := hQ.isFiniteType_relations.finite
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · change Finite (P.generators.I × Q.generators.I)
    infer_instance
  · change Finite ((P.relations.I × Q.generators.I) ⊕ (P.generators.I × Q.relations.I))
    infer_instance

end DCAG.SheafOfModules.TensorProduct

namespace AlgebraicGeometry.SheafOfModules

open AlgebraicGeometry TopologicalSpace DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.SheafOfModules.TensorProduct

variable (X : AlgebraicGeometry.RingedSpace.{u, u})
  (F G : _root_.SheafOfModules.{u} (structureSheafRing
    X))
  (U : Opens X.carrier)

/-- The inverse of `AlgebraicGeometry.tensorRestrictionIso` is an isomorphism. -/
instance isIso_tensorRestrictionIso_inv :
    IsIso (AlgebraicGeometry.tensorRestrictionIso X F G U).inv :=
  (AlgebraicGeometry.tensorRestrictionIso X F G U).isIso_inv

/-- The presentation of `(F ⊗ G)|_U` given by presentations of `F|_U` and `G|_U`. -/
noncomputable def tensorPresentationOver
    (P : (F.over U).Presentation) (Q : (G.over U).Presentation) :
    (((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj
      G)).over U).Presentation :=
  (tensorPresentation (DCAG.SheafOfModules.TensorOver.OU (X := X) U)
    (DCAG.SheafOfModules.TensorOver.hOU U) P Q).ofIsIso
      (AlgebraicGeometry.tensorRestrictionIso X F G U).inv

/-- The presentation of `(F ⊗ G)|_U` given by two finite presentations is finite. -/
theorem tensorPresentationOver_isFinite
    (P : (F.over U).Presentation) (Q : (G.over U).Presentation)
    [hP : P.IsFinite] [hQ : Q.IsFinite] :
    (tensorPresentationOver X F G U P Q).IsFinite :=
  @_root_.SheafOfModules.instIsFiniteOfIsIso _ _ _ _ _ _ _ _
    (AlgebraicGeometry.tensorRestrictionIso X F G U).inv
    ((AlgebraicGeometry.tensorRestrictionIso X F G U).isIso_inv)
    (tensorPresentation (DCAG.SheafOfModules.TensorOver.OU (X := X) U)
      (DCAG.SheafOfModules.TensorOver.hOU U) P Q)
    (tensorPresentation_isFinite (DCAG.SheafOfModules.TensorOver.OU (X := X) U)
      (DCAG.SheafOfModules.TensorOver.hOU U) P Q (hP := hP) (hQ := hQ))

/-- The presentation of `(F ⊗ G)|_{U ∩ V}` given by presentations of `F|_U` and `G|_V`. -/
noncomputable def tensorPresentationOverInf (V : Opens X.carrier)
    (P : (F.over U).Presentation) (Q : (G.over V).Presentation) :
    (((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj
      G)).over (U ⊓ V)).Presentation :=
  tensorPresentationOver X F G (U ⊓ V)
    (DCAG.SheafOfModules.LocalKernel.presentationOver (M := F) (homOfLE inf_le_left) P)
    (DCAG.SheafOfModules.LocalKernel.presentationOver (M := G) (homOfLE inf_le_right) Q)

/-- The presentation of `(F ⊗ G)|_{U ∩ V}` given by two finite presentations is finite. -/
theorem tensorPresentationOverInf_isFinite (V : Opens X.carrier)
    (P : (F.over U).Presentation) (Q : (G.over V).Presentation)
    [P.IsFinite] [Q.IsFinite] :
    (tensorPresentationOverInf X F G U V P Q).IsFinite :=
  tensorPresentationOver_isFinite X F G (U ⊓ V) _ _

/-- The intersections of the members of two covers form a cover. -/
private lemma coversTop_inf {X : Type u} [TopologicalSpace X] {I J : Type*} {U : I → Opens X}
    {V : J → Opens X} (hU : (Opens.grothendieckTopology X).CoversTop U)
    (hV : (Opens.grothendieckTopology X).CoversTop V) :
    (Opens.grothendieckTopology X).CoversTop fun ij : I × J ↦ U ij.1 ⊓ V ij.2 := by
  rw [Opens.coversTop_iff] at hU hV ⊢
  refine top_unique fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.iSup_eq_top.ge hx)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hV.iSup_eq_top.ge hx)
  exact Opens.mem_iSup.2 ⟨(i, j), hi, hj⟩

/-- The tensor product of two modules of finite presentation on a ringed space is of finite
presentation ([Stacks, Tag 01CE]). -/
@[stacks 01CE "tensor_finite_presentation", instance]
theorem tensorSheaf_isFinitePresentation (X : AlgebraicGeometry.RingedSpace.{u, u})
    (F G : _root_.SheafOfModules.{u}
      (structureSheafRing X))
    [_root_.SheafOfModules.IsFinitePresentation.{u, u, u} F]
    [_root_.SheafOfModules.IsFinitePresentation.{u, u, u} G] :
    _root_.SheafOfModules.IsFinitePresentation.{u, u, u}
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj F).obj
        (G))) := by
  obtain ⟨qF, hqF⟩ :=
    _root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData.{u, u, u} F
  obtain ⟨qG, hqG⟩ :=
    _root_.SheafOfModules.IsFinitePresentation.exists_quasicoherentData.{u, u, u} G
  let q : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj
      F).obj G)).QuasicoherentData :=
    { I := qF.I × qG.I
      X ij := qF.X ij.1 ⊓ qG.X ij.2
      coversTop := coversTop_inf qF.coversTop qG.coversTop
      presentation ij := tensorPresentationOverInf X F G (qF.X ij.1) (qG.X ij.2)
        (qF.presentation ij.1) (qG.presentation ij.2) }
  refine ⟨q, ⟨fun ij ↦ ?_⟩⟩
  have := hqF.isFinite_presentation ij.1
  have := hqG.isFinite_presentation ij.2
  exact tensorPresentationOverInf_isFinite X F G (qF.X ij.1) (qG.X ij.2)
    (qF.presentation ij.1) (qG.presentation ij.2)

end AlgebraicGeometry.SheafOfModules
