/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.EtaleGeneration
import FourierMukai.Duality.TensorCoproducts
import FourierMukai.Duality.TorLocus.EtaleFactorization
import FourierMukai.Duality.TorLocus.Localizing
import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.Kernel
import FourierMukai.ForStacks.Homology.DerivedCategory.TensorVanishing

/-!
# The kernels of `Lρ^*g^×` and `Lρ^*g^*` agree if they do on direct images from an étale cover

Let `g : X ⟶ Z` be a morphism of quasi-compact quasi-separated algebraic spaces and `k : V ⟶ X` a
morphism such that `Lk^*g^×` respects coproducts.  The objects of `D_qc(Z)` killed by `Lk^*g^×`, and
those killed by `Lk^*Lg^*`, form localizing tensor ideals.  Two such ideals agree if they contain
the same direct images `Rθ_*M` from an étale cover `θ : T ⟶ Z`.  This is
the argument for [Nee23, Proposition 6.8 (iii)].

## Main results

* `isIso_pullQc_map_chi`: `Lk^*` inverts `χ(g,E,F) : Lg^*E ⊗^L g^×F ⟶ g^×(E ⊗^L F)` for all
  `E, F ∈ D_qc(Z)`;
* `isZero_pullQc_upperTimes_tensorQcBi`: the kernel of `Lk^*g^×` is a tensor ideal;
* `isZero_pullQc_upperTimes_iff_of_isEtale`: the two kernels agree if they do on direct images from
  an étale cover.

## Implementation notes

`χ(g,E,F)` is an isomorphism for `E` perfect (`isIso_chi_of_perf`), and both sides respect
coproducts in `E` after `Lk^*`.  The étale cover enters through `prop_of_pushMem_of_isEtale`: a
thick subcategory of `D(𝒪_Z)` which contains all `Rθ_*M` contains `𝒪_Z`.

## References

* [Nee23, Proposition 6.8]
* [Stacks, Tag 08IN], [Stacks, Tag 0E5Q]

## Tags

Grothendieck duality, tensor ideal, localizing subcategory, étale cover, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

/-- **The projection formula on `D_qc`** ([Stacks, Tag 08IN]): `Rθ_*M ⊗^L F ≅ Rθ_*(M ⊗^L Lθ^*F)`. -/
def tensorQcBiPushQcIso {T Z : AlgebraicSpaces B S hS} (θ : T ⟶ Z) (hθ : IsQcqsHom hZ θ)
    (M : (AlgebraicSpace.Dqc T).FullSubcategory) (F : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    ((tensorQcBi B S hS Z).obj ((pushQc θ hθ.qc hθ.qs).obj M)).obj F ≅
      (pushQc θ hθ.qc hθ.qs).obj (((tensorQcBi B S hS T).obj M).obj ((pullQc θ).obj F)) :=
  have := isIso_smallEtaleProjectionFormulaMap B S hS θ hθ.qc hθ.qs M.obj M.property F.obj
    F.property
  ObjectProperty.isoMk _ (@asIso _ _ _ _ (smallEtaleProjectionFormulaMap B S hS θ M.obj F.obj) this)

/-- **Kernels tested on an étale cover**: let `H₁` and `H₂` be functors on `D_qc(Z)`, with `H₂`
exact, such that the kernel of `H₁` is a tensor ideal.  If `H₂` kills every direct image `Rθ_*M`
from an étale cover `θ : T ⟶ Z` which `H₁` kills, then `H₂` kills every object which `H₁` kills. -/
theorem isZero_obj_of_isZero_obj_of_isEtale {T Z U : AlgebraicSpaces B S hS} {θ : T ⟶ Z}
    (hθq : IsQcqsHom hZ θ) (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hθ : Space.IsEtale B S hS θ.hom) (hθs : IsSurjective B S hS θ.hom)
    (H₁ H₂ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2 ⥤
      Space.QuasicoherentDerivedCategory.{u, u} B S hS U.1 U.2)
    [H₂.CommShift ℤ] [H₂.IsTriangulated]
    (hi : ∀ E F : (AlgebraicSpace.Dqc Z).FullSubcategory, IsZero (H₁.obj F) →
      IsZero (H₁.obj (((tensorQcBi B S hS Z).obj E).obj F)))
    (h : ∀ M, IsZero (H₁.obj ((pushQc θ hθq.qc hθq.qs).obj M)) →
      IsZero (H₂.obj ((pushQc θ hθq.qc hθq.qs).obj M)))
    {F : (AlgebraicSpace.Dqc Z).FullSubcategory} (hF : IsZero (H₁.obj F)) : IsZero (H₂.obj F) := by
  obtain ⟨DQ, adj, _, _⟩ := exists_isTriangulated_rightAdjoint_ι_qcohDerived hZ Z hZqc hθq.tgtQs
  have : IsIso adj.unit := by
    have := (QcohDerived B S hS Z).full_ι
    have := (QcohDerived B S hS Z).faithful_ι
    infer_instance
  let F' := (𝟭 (Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)).obj F
  have := isTriangulated_tensorQcBi_flip_obj Z F'
  let G := DQ ⋙ (quasicoherentDerivedTensor B S hS Z).flip.obj F' ⋙ H₂
  have : G.kernel.IsTriangulated := inferInstance
  let e (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
      G.obj E.obj ≅ H₂.obj (((tensorQcBi B S hS Z).obj E).obj F) :=
    ((quasicoherentDerivedTensor B S hS Z).flip.obj F ⋙ H₂).mapIso ((asIso adj.unit).app E).symm
  have hP : G.kernel (structureDerived Z) :=
    prop_of_pushMem_of_isEtale hZ (P := G.kernel) (w := θ) (fun M hM ↦ by
      let M' : (AlgebraicSpace.Dqc T).FullSubcategory := ⟨M, hM⟩
      let N := ((tensorQcBi B S hS T).obj M').obj ((pullQc θ).obj F)
      refine (e ((pushQc θ hθq.qc hθq.qs).obj M')).isZero_iff.2 ?_
      refine (h N ?_).of_iso (H₂.mapIso (tensorQcBiPushQcIso θ hθq M' F))
      exact (hi _ F hF).of_iso (H₁.mapIso (tensorQcBiPushQcIso θ hθq M' F).symm))
      hθq.tgtQs hθq.srcQs hZqc hθq.srcQc hθ hθs _
      (qcohDerived_singleFunctor_structureModule (X := Z.1) (hX := Z.2))
  let O : (AlgebraicSpace.Dqc Z).FullSubcategory :=
    ⟨structureDerived Z, qcohDerived_singleFunctor_structureModule (X := Z.1) (hX := Z.2)⟩
  refine ((e O).isZero_iff.1 hP).of_iso (H₂.mapIso (ObjectProperty.isoMk _ ?_))
  exact ((smallEtaleDerivedTensorProduct B S hS Z).unitLeftIso F.obj).symm

/-- The kernel of `Lk^* : D_qc(X) ⥤ D_qc(V)` is a tensor ideal. -/
theorem isZero_pullQc_tensorQcBi {V X : AlgebraicSpaces B S hS} (k : V ⟶ X)
    (E F : (AlgebraicSpace.Dqc X).FullSubcategory) (hF : IsZero ((pullQc k).obj F)) :
    IsZero ((pullQc k).obj (((tensorQcBi B S hS X).obj E).obj F)) := by
  have h : IsZero (tensorObj ((pull k).obj E.obj) ((pull k).obj F.obj)) :=
    isZero_tensorObj_right _ ((ObjectProperty.ι _).map_isZero hF)
  exact IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
    (h.of_iso ((smallEtaleDerivedPullbackTensorIso k).app (E.obj, F.obj)))

/-- **`χ` over a morphism on which `g^×` respects coproducts**: if `Lk^*g^×` respects coproducts,
then `Lk^*` of `χ(g,E,F) : Lg^*E ⊗^L g^×F ⟶ g^×(E ⊗^L F)` is an isomorphism for all `E, F ∈
D_qc(Z)`.  It is one for `E` perfect ([Stacks, Tag 0E5Q]), and both sides are exact and respect
coproducts in `E`. -/
theorem isIso_pullQc_map_chi {V X Z : AlgebraicSpaces B S hS} (g : X ⟶ Z) (hg : IsQcqsHom hZ g)
    (k : V ⟶ X) (hk : IsQcqsHom hZ k) (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hc : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc k))
    (E F : (AlgebraicSpace.Dqc Z).FullSubcategory) : IsIso ((pullQc k).map (chi g hg E F)) := by
  let H := quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs
  have : H.IsTriangulated :=
    (quasicoherentDualityAdjunction hZ g hg.srcQc hg.srcQs hg.tgtQs).isTriangulated_rightAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS k hk.qc hk.qs).isTriangulated_leftAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS g hg.qc hg.qs).isTriangulated_leftAdjoint
  let F' := (𝟭 (Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)).obj F
  have := isTriangulated_tensorQcBi_flip_obj Z F'
  have := isTriangulated_tensorQcBi_flip_obj X (H.obj F')
  let τ : (quasicoherentDerivedModulePullback g ⋙
        (quasicoherentDerivedTensor B S hS X).flip.obj (H.obj F')) ⋙
          quasicoherentDerivedModulePullback k ⟶
      (quasicoherentDerivedTensor B S hS Z).flip.obj F' ⋙
        H ⋙ quasicoherentDerivedModulePullback k :=
    { app E := (pullQc k).map (chi g hg E F)
      naturality {E E'} h := by
        have := chi_naturality g hg h (𝟙 F)
        simp only [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id] at this
        exact (((pullQc k).map_comp _ _).symm.trans (congrArg (pullQc k).map this)).trans
          ((pullQc k).map_comp _ _) }
  have h₁ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((quasicoherentDerivedModulePullback g ⋙
        (quasicoherentDerivedTensor B S hS X).flip.obj (H.obj F')) ⋙
          quasicoherentDerivedModulePullback k) := fun J ↦ by
    have : PreservesColimitsOfShape (Discrete J) (quasicoherentDerivedModulePullback g) :=
      preservesCoproducts_pullQc g hg.qc hg.qs J
    have : PreservesColimitsOfShape (Discrete J) (quasicoherentDerivedModulePullback k) :=
      preservesCoproducts_pullQc k hk.qc hk.qs J
    have := preservesCoproducts_tensorQcBi_flip_obj X (H.obj F') J
    infer_instance
  have h₂ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      ((quasicoherentDerivedTensor B S hS Z).flip.obj F' ⋙
        H ⋙ quasicoherentDerivedModulePullback k) := fun J ↦ by
    have : PreservesColimitsOfShape (Discrete J) (H ⋙ quasicoherentDerivedModulePullback k) := hc J
    have := preservesCoproducts_tensorQcBi_flip_obj Z F' J
    infer_instance
  have : IsIso τ := isIso_of_isIso_app_of_isCompactObject hZqc hg.tgtQs τ fun E hE ↦
    @Functor.map_isIso _ _ _ _ _ _ (pullQc k) _
      (isIso_chi_of_perf g hg E F
        ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Z hZqc hg.tgtQs E).1 hE))
  exact NatIso.isIso_app_of_isIso τ E

/-- If `Lk^*g^×` respects coproducts, its kernel is a tensor ideal of `D_qc(Z)`. -/
theorem isZero_pullQc_upperTimes_tensorQcBi {V X Z : AlgebraicSpaces B S hS} (g : X ⟶ Z)
    (hg : IsQcqsHom hZ g) (k : V ⟶ X) (hk : IsQcqsHom hZ k) (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hc : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc k))
    (E F : (AlgebraicSpace.Dqc Z).FullSubcategory)
    (hF : IsZero ((pullQc k).obj ((upperTimes g hg).obj F))) :
    IsZero ((pullQc k).obj ((upperTimes g hg).obj (((tensorQcBi B S hS Z).obj E).obj F))) :=
  have := isIso_pullQc_map_chi g hg k hk hZqc hc E F
  (isZero_pullQc_tensorQcBi k ((pullQc g).obj E) _ hF).of_iso
    (asIso ((pullQc k).map (chi g hg E F))).symm

/-- Let `Lk^*g^×` respect coproducts, and let `θ : T ⟶ Z` be étale and surjective.  If `Lk^*g^×` and
`Lk^*Lg^*` kill the same direct images `Rθ_*M`, `M ∈ D_qc(T)`, they kill the same objects of
`D_qc(Z)`. -/
theorem isZero_pullQc_upperTimes_iff_of_isEtale {T V X Z : AlgebraicSpaces B S hS} (g : X ⟶ Z)
    (hg : IsQcqsHom hZ g) (k : V ⟶ X) (hk : IsQcqsHom hZ k) (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hc : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc k))
    {θ : T ⟶ Z} (hθq : IsQcqsHom hZ θ) (hθ : Space.IsEtale B S hS θ.hom)
    (hθs : IsSurjective B S hS θ.hom)
    (h : ∀ M, IsZero ((pullQc k).obj ((upperTimes g hg).obj ((pushQc θ hθq.qc hθq.qs).obj M))) ↔
      IsZero ((pullQc k).obj ((pullQc g).obj ((pushQc θ hθq.qc hθq.qs).obj M))))
    (z : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsZero ((pullQc k).obj ((upperTimes g hg).obj z)) ↔
      IsZero ((pullQc k).obj ((pullQc g).obj z)) := by
  let H := quasicoherentDerivedRightAdjoint hZ g hg.srcQc hg.srcQs hg.tgtQs
  have : H.IsTriangulated :=
    (quasicoherentDualityAdjunction hZ g hg.srcQc hg.srcQs hg.tgtQs).isTriangulated_rightAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS k hk.qc hk.qs).isTriangulated_leftAdjoint
  have := (quasicoherentDerivedModuleAdjunction B S hS g hg.qc hg.qs).isTriangulated_leftAdjoint
  constructor
  · exact isZero_obj_of_isZero_obj_of_isEtale hθq hZqc hθ hθs
      (H ⋙ quasicoherentDerivedModulePullback k)
      (quasicoherentDerivedModulePullback g ⋙ quasicoherentDerivedModulePullback k)
      (isZero_pullQc_upperTimes_tensorQcBi g hg k hk hZqc hc) fun M ↦ (h M).1
  · refine isZero_obj_of_isZero_obj_of_isEtale hθq hZqc hθ hθs
      (quasicoherentDerivedModulePullback g ⋙ quasicoherentDerivedModulePullback k)
      (H ⋙ quasicoherentDerivedModulePullback k) (fun E F hF ↦ ?_) fun M ↦ (h M).2
    let e := quasicoherentDerivedModulePullbackCompIso k g
    exact (isZero_pullQc_tensorQcBi (k ≫ g) E F (hF.of_iso (e.app F).symm)).of_iso (e.app _)

end FourierMukai.Duality
