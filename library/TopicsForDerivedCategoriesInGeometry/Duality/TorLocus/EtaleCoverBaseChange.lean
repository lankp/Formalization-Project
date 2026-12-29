/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.Triangulated.IsoLocus
public import TopicsForDerivedCategoriesInGeometry.Duality.ChiBaseChange
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.EtaleCoverKernel
public import TriangulatedCategories.Generation.CoproductLocus

/-!
# The base change map of `g^×` on an étale cover of the base

Let `W = X ×_Z Y` be a cartesian square with `v : Y ⟶ Z` flat, `Φ : Lu^*g^× ⟶ f^×Lv^*` its base
change map, `r : U ⟶ W` a morphism and `θ : T ⟶ Z` an étale cover.  If `Lr^*Φ` is an isomorphism on
all direct images `Rθ_*M`, it is one on `D_qc(Z)`; if `Lr^*Lu^*g^×Rθ_*` respects coproducts, so does
`Lr^*Lu^*g^×`.  With [Nee23, Lemma 6.7] this gives [Nee23, Proposition 6.8 (i), (ii)].

## Main results

* `prop_of_forall_pushQc_of_isEtale`: a thick subcategory of `D_qc(Z)` that contains all `Rθ_*M` is
  all of `D_qc(Z)`;
* `isIso_pullQc_map_of_forall_perf`: if `Lk^*(Lb^*E ⊗^L ψ)` is an isomorphism for all perfect `E`,
  so is `Lk^*ψ`;
* `isIso_pullQc_map_upperTimesBaseChange_app_of_isEtale` and
  `preservesCoproducts_upperTimes_comp_pullQc_of_isEtale`: the two statements above;
* `isIso_pullQc_map_upperTimesBaseChange_app_of_isEtale_of_isSmooth` and
  `preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isEtale_of_isSmooth`:
  [Nee23, Proposition 6.8 (i), (ii)].

## Implementation notes

The objects `E` such that `Lr^*Φ(E ⊗^L -)` is an isomorphism and `Lr^*Lu^*g^×(E ⊗^L -)` respects
coproducts form a thick subcategory, which contains `Rθ_*M` by the projection formula, hence all
perfect objects.  By [Nee23, Lemma 4.7] the first condition for `E` perfect says that
`Lr^*(Lf^*Lv^*E ⊗^L Φ_F)` is an isomorphism for all `F`; this defines a localizing subcategory in
`E`, which therefore contains `𝒪_Z`.

## References

* [Nee23, Proposition 6.8]
* [Stacks, Tag 08IN], [Stacks, Tag 09SN], [Stacks, Tag 0E5Q]

## Tags

Grothendieck duality, base change, localizing subcategory, étale cover, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

universe u

namespace DCAG.Duality

open DCAG.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A thick subcategory of `D_qc(Z)` that contains all direct images `Rθ_*M` from an étale cover
`θ : T ⟶ Z` is all of `D_qc(Z)`. -/
theorem prop_of_forall_pushQc_of_isEtale {T Z : AlgebraicSpaces B S hS} {θ : T ⟶ Z}
    (hθq : IsQcqsHom θ) (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hθ : Space.IsEtale B S hS θ.hom) (hθs : IsSurjective B S hS θ.hom)
    (P : ObjectProperty (Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts]
    (h : ∀ M : Space.QuasicoherentDerivedCategory.{u, u} B S hS T.1 T.2,
      P ((quasicoherentDerivedPushforward B S hS θ hθq.qc hθq.qs).obj M))
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2) : P E := by
  obtain ⟨DQ, adj, _, _⟩ := exists_isTriangulated_rightAdjoint_ι_qcohDerived B.contains_terminal Z
    hZqc hθq.tgtQs
  have : IsIso adj.unit := by
    have := (QcohDerived B S hS Z).full_ι
    have := (QcohDerived B S hS Z).faithful_ι
    infer_instance
  have : (P.inverseImage DQ).IsStableUnderRetracts := ⟨fun r h ↦ P.prop_of_retract (r.map DQ) h⟩
  exact P.prop_of_iso ((asIso adj.unit).app E).symm
    (prop_of_pushMem_of_isEtale (P := P.inverseImage DQ) (w := θ)
      ((pushMem_iff _).2 fun M hM ↦
        P.prop_of_iso ((asIso adj.unit).app ((pushQc θ hθq.qc hθq.qs).obj ⟨M, hM⟩)) (h ⟨M, hM⟩))
      hθq.tgtQs hθq.srcQs hZqc hθq.srcQc hθ hθs E.obj E.property)

/-- `E ⊗^L - : D_qc(X) ⥤ D_qc(X)` respects coproducts. -/
theorem preservesCoproducts_tensorQcBi_obj {X : AlgebraicSpaces B S hS}
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((quasicoherentDerivedTensor B S hS X).obj E) :=
  @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _ (AlgebraicSpace.braidQc E).symm
    (preservesCoproducts_tensorQcBi_flip_obj X E J)

section Unit

variable {V X : AlgebraicSpaces B S hS} (k : V ⟶ X)
  {M N : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2} (ψ : M ⟶ N)

/-- `Lk^*(K ⊗^L ψ)`, for a morphism `ψ` of `D_qc(X)`, as a natural transformation in `K`. -/
def tensorPullQcNatTrans :
    (quasicoherentDerivedTensor B S hS X).flip.obj M ⋙ quasicoherentDerivedModulePullback k ⟶
      (quasicoherentDerivedTensor B S hS X).flip.obj N ⋙ quasicoherentDerivedModulePullback k :=
  Functor.whiskerRight ((quasicoherentDerivedTensor B S hS X).flip.map ψ) _

/-- `Lk^*(𝒪_X ⊗^L ψ)` is an isomorphism if and only if `Lk^*ψ` is. -/
theorem isIso_tensorPullQcNatTrans_app_unit_iff :
    IsIso ((tensorPullQcNatTrans k ψ).app (derivedStructureSheaf B S hS X.1 X.2)) ↔
      IsIso ((quasicoherentDerivedModulePullback k).map ψ) := by
  let e (K : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
      ((quasicoherentDerivedTensor B S hS X).obj (derivedStructureSheaf B S hS X.1 X.2)).obj K ≅
        K := ObjectProperty.isoMk _ ((smallEtaleDerivedTensorProduct B S hS X).leftUnitor.app K.obj)
  have h : ((quasicoherentDerivedTensor B S hS X).obj (derivedStructureSheaf B S hS X.1 X.2)).map ψ
      ≫ (e N).hom = (e M).hom ≫ ψ :=
    ObjectProperty.hom_ext _
      ((smallEtaleDerivedTensorProduct B S hS X).leftUnitor.hom.naturality ψ.hom)
  have h' := congrArg (quasicoherentDerivedModulePullback k).map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact (isIso_comp_right_iff _ _).symm.trans ((iff_of_eq (congrArg IsIso h')).trans
    (isIso_comp_left_iff _ _))

/-- **The localizing argument**: let `b : X ⟶ Z` and let `ψ` be a morphism of `D_qc(X)`.  If
`Lk^*(Lb^*E ⊗^L ψ)` is an isomorphism for every perfect `E ∈ D_qc(Z)`, then `Lk^*ψ` is an
isomorphism. -/
theorem isIso_pullQc_map_of_forall_perf {Z : AlgebraicSpaces B S hS} (b : X ⟶ Z)
    (hb : IsQcqsHom b) (hk : IsQcqsHom k) (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (h : ∀ E : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2, AlgebraicSpace.Perf Z E.obj
      →
      IsIso ((quasicoherentDerivedModulePullback k).map
        (((quasicoherentDerivedTensor B S hS X).obj
          ((quasicoherentDerivedModulePullback b).obj E)).map ψ))) :
    IsIso ((quasicoherentDerivedModulePullback k).map ψ) := by
  have := (quasicoherentDerivedModuleAdjunction B S hS k hk.qc hk.qs).isTriangulated_leftAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS b hb.qc hb.qs).isTriangulated_leftAdjoint
  let Θ (K : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :=
    quasicoherentDerivedModulePullback b ⋙ (quasicoherentDerivedTensor B S hS X).flip.obj K ⋙
      quasicoherentDerivedModulePullback k
  let τ : Θ M ⟶ Θ N := Functor.whiskerLeft _ (tensorPullQcNatTrans k ψ)
  have hc (K) (J : Type u) : PreservesColimitsOfShape (Discrete J) (Θ K) := by
    have : PreservesColimitsOfShape (Discrete J) (quasicoherentDerivedModulePullback b) :=
      preservesCoproducts_pullQc b hb.qc hb.qs J
    have : PreservesColimitsOfShape (Discrete J) (quasicoherentDerivedModulePullback k) :=
      preservesCoproducts_pullQc k hk.qc hk.qs J
    have := preservesCoproducts_tensorQcBi_flip_obj X K J
    infer_instance
  have := isTriangulated_tensorQcBi_flip_obj X M
  have := isTriangulated_tensorQcBi_flip_obj X N
  have : IsIso τ :=
    isIso_of_isIso_app_of_isCompactObject hZqc hb.tgtQs τ fun E hE ↦
      h E ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Z hZqc hb.tgtQs E).1 hE)
  refine (isIso_tensorPullQcNatTrans_app_unit_iff k ψ).1 ?_
  let e : (quasicoherentDerivedModulePullback b).obj (derivedStructureSheaf B S hS Z.1 Z.2) ≅
      derivedStructureSheaf B S hS X.1 X.2 :=
    ObjectProperty.isoMk _ (smallEtaleDerivedModulePullbackUnitIso b)
  refine (NatTrans.isIso_app_iff_of_iso (tensorPullQcNatTrans k ψ) e).1 ?_
  exact NatIso.isIso_app_of_isIso τ (derivedStructureSheaf B S hS Z.1 Z.2)

end Unit

section Cover

variable {T U W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}
  {r : U ⟶ W} {θ : T ⟶ Z}

/-- If `Lr^*Φ` is an isomorphism on the direct images `Rθ_*M` from an étale cover `θ : T ⟶ Z`, it is
one on `E ⊗^L F` for all `E, F ∈ D_qc(Z)`. -/
theorem isIso_pullQc_map_upperTimesBaseChange_app_tensor_of_isEtale (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hv : Space.IsFlat B S hS v.hom)
    (hr : IsQcqsHom r) (hZqc : IsQuasiCompactSpace B S hS Z.1) (hθq : IsQcqsHom θ)
    (hθ : Space.IsEtale B S hS θ.hom) (hθs : IsSurjective B S hS θ.hom)
    (h : ∀ M, IsIso ((pullQc r).map ((upperTimesBaseChange sq hg hYqc hYqs hv).app
      ((pushQc θ hθq.qc hθq.qs).obj M))))
    (E F : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2) :
    IsIso ((pullQc r).map ((upperTimesBaseChange sq hg hYqc hYqs hv).app
      (((tensorQcBi B S hS Z).obj E).obj F))) := by
  have hf := isQcqsHom_of_isPullback sq hg hYqc hYqs
  have hu := isQcqsHom_of_qcqs u hf.srcQc hf.srcQs hg.srcQs
  have hv' := isQcqsHom_of_qcqs v hYqc hYqs hg.tgtQs
  have := (quasicoherentDerivedModuleAdjunction B S hS r hr.qc hr.qs).isTriangulated_leftAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS u hu.qc hu.qs).isTriangulated_leftAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS v hv'.qc hv'.qs).isTriangulated_leftAdjoint
  have : (quasicoherentDerivedRightAdjoint B.contains_terminal g hg.srcQc hg.srcQs
    hg.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction B.contains_terminal g hg.srcQc hg.srcQs
      hg.tgtQs).isTriangulated_rightAdjoint
  have : (quasicoherentDerivedRightAdjoint B.contains_terminal f hf.srcQc hf.srcQs
    hf.tgtQs).IsTriangulated :=
    (quasicoherentDualityAdjunction B.contains_terminal f hf.srcQc hf.srcQs
      hf.tgtQs).isTriangulated_rightAdjoint
  have := isTriangulated_tensorQcBi_flip_obj Z F
  let tF := (quasicoherentDerivedTensor B S hS Z).flip.obj F
  let G₁ := (quasicoherentDerivedRightAdjoint B.contains_terminal g hg.srcQc hg.srcQs hg.tgtQs ⋙
    quasicoherentDerivedModulePullback u) ⋙ quasicoherentDerivedModulePullback r
  let G₂ := (quasicoherentDerivedModulePullback v ⋙
    quasicoherentDerivedRightAdjoint B.contains_terminal f hf.srcQc hf.srcQs hf.tgtQs) ⋙
      quasicoherentDerivedModulePullback r
  let φ : G₁ ⟶ G₂ := Functor.whiskerRight (upperTimesBaseChange sq hg hYqc hYqs hv) (pullQc r)
  have : (tF ⋙ G₁).IsTriangulated := inferInstance
  have : (tF ⋙ G₂).IsTriangulated := inferInstance
  let τ : tF ⋙ G₁ ⟶ tF ⋙ G₂ := Functor.whiskerLeft tF φ
  have hP := prop_of_forall_pushQc_of_isEtale hθq hZqc hθ hθs
    (DCAG.CompactDevissage.isoLocus τ) (fun M n ↦ by
      let e := (tF.mapIso
        (((quasicoherentDerivedPushforward B S hS θ hθq.qc hθq.qs).commShiftIso n).app M)).symm ≪≫
          tensorQcBiPushQcIso θ hθq _ F
      exact (NatTrans.isIso_app_iff_of_iso φ e).2 (h _)) E
  exact (NatTrans.isIso_app_iff_of_iso τ ((shiftFunctorZero _ ℤ).app E)).1 (hP 0)

/-- If `Lr^*` of the base change map `Φ : Lu^*g^× ⟶ f^×Lv^*` is an isomorphism on the direct images
`Rθ_*M` from an étale cover `θ : T ⟶ Z`, it is an isomorphism on `D_qc(Z)`. -/
theorem isIso_pullQc_map_upperTimesBaseChange_app_of_isEtale (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hv : Space.IsFlat B S hS v.hom)
    (hr : IsQcqsHom r) (hZqc : IsQuasiCompactSpace B S hS Z.1) (hθq : IsQcqsHom θ)
    (hθ : Space.IsEtale B S hS θ.hom) (hθs : IsSurjective B S hS θ.hom)
    (h : ∀ M, IsIso ((pullQc r).map ((upperTimesBaseChange sq hg hYqc hYqs hv).app
      ((pushQc θ hθq.qc hθq.qs).obj M))))
    (F : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((pullQc r).map ((upperTimesBaseChange sq hg hYqc hYqs hv).app F)) := by
  have hf := isQcqsHom_of_isPullback sq hg hYqc hYqs
  refine isIso_pullQc_map_of_forall_perf r ((upperTimesBaseChange sq hg hYqc hYqs hv).app F) (f ≫ v)
    (isQcqsHom_of_qcqs _ hf.srcQc hf.srcQs hg.tgtQs) hr hZqc fun E hE ↦ ?_
  have h' := (isIso_upperTimesBaseChange_app_tensor_iff r sq hg hYqc hYqs hv E F hE).1
    (isIso_pullQc_map_upperTimesBaseChange_app_tensor_of_isEtale sq hg hYqc hYqs hv hr hZqc hθq hθ
      hθs h E F)
  exact (NatTrans.isIso_app_iff_of_iso
    (tensorPullQcNatTrans r ((upperTimesBaseChange sq hg hYqc hYqs hv).app F))
    ((quasicoherentDerivedModulePullbackCompIso f v).app E)).1 h'

/-- If `Rθ_* ⋙ G` respects coproducts for an exact functor `G` on `D_qc(Z)` and an étale cover
`θ : T ⟶ Z`, then `G` respects the coproduct of the objects `E ⊗^L F_j`, for all `E` and `F_j` in
`D_qc(Z)`. -/
theorem preservesColimit_tensorQcBi_of_isEtale {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {J : Type u} [HasCoproductsOfShape J C]
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2 ⥤ C) [G.CommShift ℤ]
    [G.IsTriangulated] (hZqc : IsQuasiCompactSpace B S hS Z.1) (hθq : IsQcqsHom θ)
    (hθ : Space.IsEtale B S hS θ.hom) (hθs : IsSurjective B S hS θ.hom)
    [PreservesColimitsOfShape (Discrete J)
      (quasicoherentDerivedPushforward B S hS θ hθq.qc hθq.qs ⋙ G)]
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
    (F : J → Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2) :
    PreservesColimit
      (Discrete.functor fun j ↦ ((quasicoherentDerivedTensor B S hS Z).obj E).obj (F j)) G := by
  have hC (V : AlgebraicSpaces B S hS) : HasColimitsOfShape (Discrete J)
      (Space.QuasicoherentDerivedCategory.{u, u} B S hS V.1 V.2) :=
    hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS V.1 V.2 J
  have := hC Z; have := hC T
  have (j : J) := isTriangulated_tensorQcBi_flip_obj Z (F j)
  refine coproductLocus.preservesColimit
    (fun j ↦ (quasicoherentDerivedTensor B S hS Z).flip.obj (F j)) G
    (prop_of_forall_pushQc_of_isEtale hθq hZqc hθ hθs _ (fun M ↦ ?_) E)
  refine coproductLocus_of_preservesColimit _ _ fun n ↦ ?_
  let N (j : J) : Space.QuasicoherentDerivedCategory.{u, u} B S hS T.1 T.2 :=
    ((quasicoherentDerivedTensor B S hS T).obj (M⟦n⟧)).obj
      ((quasicoherentDerivedModulePullback θ).obj (F j))
  let P := quasicoherentDerivedPushforward B S hS θ hθq.qc hθq.qs
  have : PreservesColimitsOfShape (Discrete J) P :=
    preservesCoproducts_quasicoherentDerivedPushforward B S hS θ hθq.qc hθq.qs J
  have := preservesColimit_comp_of_preservesColimit (Discrete.functor N) P G
  exact preservesColimit_of_iso_diagram G (K₁ := Discrete.functor N ⋙ P)
    (Discrete.natIso fun j ↦ (((quasicoherentDerivedTensor B S hS Z).flip.obj (F j.as)).mapIso
      ((P.commShiftIso n).app M).symm ≪≫ tensorQcBiPushQcIso θ hθq _ (F j.as)).symm)

/-- If `Lk^*g^×Rθ_*` respects coproducts for an étale cover `θ : T ⟶ Z`, so does `Lk^*g^×`. -/
theorem preservesCoproducts_upperTimes_comp_pullQc_of_isEtale (hg : IsQcqsHom g) (k : W ⟶ X)
    (hk : IsQcqsHom k) (hZqc : IsQuasiCompactSpace B S hS Z.1) (hθq : IsQcqsHom θ)
    (hθ : Space.IsEtale B S hS θ.hom) (hθs : IsSurjective B S hS θ.hom) (J : Type u)
    (h : PreservesColimitsOfShape (Discrete J)
      (pushQc θ hθq.qc hθq.qs ⋙ upperTimes g hg ⋙ pullQc k)) :
    PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc k) := by
  have hC (V : AlgebraicSpaces B S hS) : HasColimitsOfShape (Discrete J)
      (Space.QuasicoherentDerivedCategory.{u, u} B S hS V.1 V.2) :=
    hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS V.1 V.2 J
  have := hC Z; have := hC X; have := hC W
  let H := quasicoherentDerivedRightAdjoint B.contains_terminal g hg.srcQc hg.srcQs hg.tgtQs
  let K := quasicoherentDerivedModulePullback k
  have : H.IsTriangulated :=
    (quasicoherentDualityAdjunction B.contains_terminal g hg.srcQc hg.srcQs
      hg.tgtQs).isTriangulated_rightAdjoint
  have : K.IsTriangulated :=
    (quasicoherentDerivedModuleAdjunction B S hS k hk.qc hk.qs).isTriangulated_leftAdjoint
  have hK : PreservesColimitsOfShape (Discrete J) K := preservesCoproducts_pullQc k hk.qc hk.qs J
  suffices ∀ F : J → Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2,
      IsIso (K.map (sigmaComparison H F)) from
    preservesColimitsOfShape_discrete_of_isIso_sigmaComparison (H ⋙ K) fun F ↦ by
      have := this F
      rw [sigmaComparison_comp H K F]
      infer_instance
  intro F
  have : PreservesColimitsOfShape (Discrete J)
      (quasicoherentDerivedPushforward B S hS θ hθq.qc hθq.qs ⋙ H ⋙ K) := h
  refine isIso_pullQc_map_of_forall_perf k (sigmaComparison H F) g hg hk hZqc fun E hE ↦ ?_
  let R := (quasicoherentDerivedTensor B S hS X).obj ((quasicoherentDerivedModulePullback g).obj E)
  have := preservesCoproducts_tensorQcBi_obj ((quasicoherentDerivedModulePullback g).obj E) J
  have := preservesCoproducts_tensorQcBi_obj E J
  refine isIso_map_sigmaComparison_of_isIso_comp H (R ⋙ K) F ?_ inferInstance
  let TE := (quasicoherentDerivedTensor B S hS Z).obj E
  have : PreservesColimit (Discrete.functor F ⋙ TE) (H ⋙ K) :=
    @preservesColimit_of_iso_diagram _ _ _ _ _ _ (Discrete.functor fun j ↦ TE.obj (F j)) _ (H ⋙ K)
      (Discrete.natIso fun _ ↦ Iso.refl _)
      (preservesColimit_tensorQcBi_of_isEtale (H ⋙ K) hZqc hθq hθ hθs E F)
  have : PreservesColimit (Discrete.functor F) (TE ⋙ H ⋙ K) := inferInstance
  exact isIso_sigmaComparison_of_preservesColimit _ F (@preservesColimit_of_natIso _ _ _ _ _ _
    (Discrete.functor F) (TE ⋙ H ⋙ K) (H ⋙ R ⋙ K)
    (Functor.isoWhiskerRight (chiIsoOfPerf g hg E hE).symm K) this)

end Cover

section Factorization

variable {T U W X Y Z X₁ P : AlgebraicSpaces B S hS} {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z}
  {v : Y ⟶ Z} {r : U ⟶ W} {θ : T ⟶ Z} {θX : X₁ ⟶ X} {j : X₁ ⟶ P} {q : P ⟶ T}
  (sq : IsPullback u f g v) (hg : IsQcqsHom g) (hgp : Space.IsProper B S hS g.hom)
  (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1)
  (hYN : Space.IsNoetherian B S hS B.contains_terminal Y.1)
  (hvf : Space.IsFlat B S hS v.hom) (hr : Space.IsOpenImmersion B S hS r.hom)
  (hrf : HasFiniteTorDimension (r ≫ f)) (hTN : Space.IsNoetherian B S hS B.contains_terminal T.1)
  (hθ : Space.IsEtale B S hS θ.hom) (hθs : IsSurjective B S hS θ.hom)
  (sqθ : IsPullback θX (j ≫ q) g θ) (hj : Space.IsClosedImmersion B S hS j.hom)
  (hqp : Space.IsProper B S hS q.hom) (hqs : Space.IsSmooth B S hS q.hom)

include sq hgp hYN hr in
/-- An open subspace of `W = X ×_Z Y`, for `g : X ⟶ Z` proper and `Y` Noetherian, is Noetherian. -/
theorem isNoetherian_of_isOpenImmersion_of_isPullback : Space.IsNoetherian B S hS
    B.contains_terminal U.1 :=
  have hWN := BaseChange.isNoetherianSpace_of_isProperHom f hYN
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback sq hgp)
  isNoetherian_of_isOpenImmersion_of_isQuasiCompactSpace B S hS B.contains_terminal U.2 W.2 r.hom hr
    (isQuasiCompactSpace_of_isImmersion_of_isNoetherian B S hS B.contains_terminal W.2 U.2 hWN r.hom
      (isImmersion_of_isOpenImmersion B S hS hr)) hWN

include sq hgp hZN hYN hvf hr hrf hTN hθ hθs sqθ hj hqp hqs

/-- **Proposition 6.8** (i), for Noetherian algebraic spaces: let `W = X ×_Z Y` be a cartesian
square with `v : Y ⟶ Z` flat and `g : X ⟶ Z` proper, let `r : U ⟶ W` be an open subspace on which
`f : W ⟶ Y` has finite Tor-dimension, and let `θ : T ⟶ Z` be an étale cover such that the base
change of `g` to `T` is the composite of a closed immersion and a smooth proper morphism.  Then
`Lr^*` of the base change map `Lu^*g^×E ⟶ f^×Lv^*E` is an isomorphism for every `E ∈ D_qc(Z)`.

Source statement: Let the conventions be as in Notation 6.4, but now assume that `θ_Z : \bar Z ⟶ Z`
is an étale cover with `\bar Z` satisfying the resolution property.  Then part (iii) of Notation 6.4
is true, as are the following strengthenings of (i) and (ii) of Notation 6.4: (i) the natural
transformation `u'^*Φ : u'^*u^*g^× ⟶ u'^*f^×v^*` is an isomorphism; (ii) the isomorphic functors
`u'^*u^*g^× ≅ u'^*f^×v^*` respect coproducts.

The hypotheses on `θ` are those of Lemma 6.7, where they are compared with the source; `r` may be
the open immersion `u'` of the set on which `f` has finite Tor-dimension. -/
@[paper Nee23 "6.8" "(i)"]
theorem isIso_pullQc_map_upperTimesBaseChange_app_of_isEtale_of_isSmooth
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((pullQc r).map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E)) :=
  have hUN := isNoetherian_of_isOpenImmersion_of_isPullback sq hgp hYN hr
  have hf := isQcqsHom_of_isPullback sq hg hYN.1 hYN.2.1
  have hθq := isQcqsHom_of_qcqs θ hTN.1 hTN.2.1 hZN.2.1
  isIso_pullQc_map_upperTimesBaseChange_app_of_isEtale sq hg hYN.1 hYN.2.1 hvf
    (isQcqsHom_of_qcqs r hUN.1 hUN.2.1 hf.srcQs) hZN.1 hθq hθ hθs
    (isIso_pullQc_map_upperTimesBaseChange_app_pushQc sq hg hgp hZN hYN hvf hr hrf hTN hθ hθq sqθ hj
      hqp hqs) E

/-- **Proposition 6.8** (ii), for Noetherian algebraic spaces: in the situation of (i), the functor
`Lr^*Lu^*g^× : D_qc(Z) ⥤ D_qc(U)` respects coproducts.

Source statement: Let the conventions be as in Notation 6.4, but now assume that `θ_Z : \bar Z ⟶ Z`
is an étale cover with `\bar Z` satisfying the resolution property.  Then part (iii) of Notation 6.4
is true, as are the following strengthenings of (i) and (ii) of Notation 6.4: (i) the natural
transformation `u'^*Φ : u'^*u^*g^× ⟶ u'^*f^×v^*` is an isomorphism; (ii) the isomorphic functors
`u'^*u^*g^× ≅ u'^*f^×v^*` respect coproducts.

The second functor `u'^*f^×v^*` is isomorphic to the first by (i). -/
@[paper Nee23 "6.8" "(ii)"]
theorem preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isEtale_of_isSmooth (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((upperTimes g hg ⋙ pullQc u) ⋙ pullQc r) := by
  have hUN := isNoetherian_of_isOpenImmersion_of_isPullback sq hgp hYN hr
  have hθq := isQcqsHom_of_qcqs θ hTN.1 hTN.2.1 hZN.2.1
  let e : (upperTimes g hg ⋙ pullQc u) ⋙ pullQc r ≅ upperTimes g hg ⋙ pullQc (r ≫ u) :=
    Functor.isoWhiskerLeft (upperTimes g hg) (quasicoherentDerivedModulePullbackCompIso r u)
  have h := preservesCoproducts_pushQc_comp_upperTimes_comp_pullQc_comp_pullQc sq hg hgp hZN hYN hvf
    hr hrf hTN hθ hθq sqθ hj hqp hqs J
  have h' := preservesCoproducts_upperTimes_comp_pullQc_of_isEtale hg (r ≫ u)
    (isQcqsHom_of_qcqs _ hUN.1 hUN.2.1 hg.srcQs) hZN.1 hθq hθ hθs J
    (@preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
      (Functor.isoWhiskerLeft (pushQc θ hθq.qc hθq.qs) e) h)
  exact @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _ e.symm h'

end Factorization

end DCAG.Duality
