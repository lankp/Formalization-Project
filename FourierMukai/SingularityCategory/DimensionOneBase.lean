/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Perfectness.RegularStalk
public import FourierMukai.SingularityCategory.EtaleBaseChange
public import FourierMukai.SingularityCategory.GermwiseCriterion
public import FourierMukai.SingularityCategory.Transport
public import StacksFrontier.Topology.Dimension.DimensionLEOne

/-!
# The germwise loci over a base of dimension one

Let `E` be a kernel on `Y₁ ×_{S'} Y₂` as in Setup 4.2 of [Lan26g], over an integral Noetherian
scheme `S'` of dimension one.  If the functor of the generic fibre of `E` on singularity categories
is fully faithful, respectively an equivalence, then so are the functors at all but finitely many
points of `S'`, and so is the functor of the restriction of `E` to the corresponding open
subscheme.

## Main results

* `FourierMukai.SingularityCategory.finite_compl_fullyFaithfulLocus`,
  `…finite_compl_equivalenceLocus`: **Corollary 8.3**, the first claim.
* `FourierMukai.SingularityCategory.full_and_faithful_transformSg_of_range_subset`,
  `…isEquivalence_transformSg_of_range_subset`: **Corollary 8.3**, the second claim.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Corollary 8.3.

## Tags

Fourier–Mukai locus, singularity category, generic point, dimension one
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.SingularityCategory

open AlgebraicSpace FourierMukai.BaseChange FourierMukai.IntegralTransform
  FourierMukai.RelativelyPerfect
open FourierMukai.BaseChange (properRightAdjointKernel)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The restriction to an étale neighbourhood in the locus -/

section Setup

variable {S' T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
  (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
  (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
  (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (hE₁ : IsRelPerfOverFst f₁ f₂ E.obj) (hE₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hqe : IsQuasiExcellentSpace S')

include hfl₁ hfl₂ adjZ hR₁ hR₂ hqe in
/-- **Corollary 8.3** (`cor:dimension_one_base`), the second claim for full faithfulness.  In Setup
4.2 let `t : V ⟶ S'` be étale with `V` Noetherian and image in the locus `fm_sg(E)`; for example,
the inclusion of an open subspace contained in `fm_sg(E)`.  Then `Φ_{E_V}^sg` is fully faithful.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair} with $S$ an integral
Noetherian scheme of Krull dimension one. Denote by $\xi$ the generic point of $S$. Set $E_\xi$ to
be the derived pullback of $E$ to $Y_1\times_S Y_2 \times_S\operatorname{Spec}(\kappa(\xi))$. [...]
Moreover, if $V\subseteq S$ is the corresponding open subscheme, then
$\Phi^{\operatorname{sg}}_{E_V}$ is fully faithful (resp.\ an equivalence) where $E_V$ is the
restriction of $E$ to $(Y_1\times_S Y_2)\times_S V$." Neither the dimension of the base nor the
generic fibre enters. -/
@[paper Lan26g "cor:dimension_one_base" "(over V, fully faithful)"]
theorem full_and_faithful_transformSg_of_range_subset (ht : IsEtale B S hS t.hom)
    (hV : Set.range (ptsMap t) ⊆ fullyFaithfulLocus f₁ f₂ E.obj) :
    (transformSg (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
        (isProperHom_snd hf₂)
        (dbCoh_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hE hE₁)
        (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hE₁)
        (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hfl₁ hf₂
          hE₂)).Full ∧
      (transformSg (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
        (isProperHom_snd hf₂)
        (dbCoh_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hE hE₁)
        (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hE₁)
        (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hfl₁ hf₂
          hE₂)).Faithful := by
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd (pullback.snd f₁ t)
    (pullback.snd f₂ t)) (isNoetherianSpace_of_isProperHom _ hT (isProperHom_snd hf₂))
    (isProperHom_snd (isProperHom_snd hf₁))
  obtain ⟨hqT, hKT, ⟨h₁T, h₂T⟩, hR₁T, hR₂T⟩ := isRelPerfOver_baseChange_of_isEtale f₁ f₂ t hS' hT
    hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ ht hqe (coheratorAdj _ hW.1 hW.2.1)
  have key := preimage_fullyFaithfulLocus_eq f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ
    hR₁ hR₂ ht hqe
  refine ((tfae_full_and_faithful_transformSg_of_isQuasiExcellentSpace (pullback.snd f₁ t)
    (pullback.snd f₂ t) hT (isProperHom_snd hf₁) (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂)
    (isFlatHom_snd f₂ t hfl₂) ((pullQc (cubeMap f₁ f₂ t)).obj E) hKT h₁T h₂T _ hR₁T hR₂T
    hqT).out 1 2).2 fun p ↦ ?_
  have hp : p ∈ ptsMap t ⁻¹' fullyFaithfulLocus f₁ f₂ E.obj :=
    hV ⟨p, rfl⟩
  rw [key] at hp
  exact hp

include hfl₁ hfl₂ adjZ hR₁ hR₂ hqe in
/-- **Corollary 8.3** (`cor:dimension_one_base`), the second claim for equivalences.  In Setup 4.2
let `t : V ⟶ S'` be étale with `V` Noetherian and image in the locus `FM_sg(E)`.  Then `Φ_{E_V}^sg`
is an equivalence.  The source statement is quoted at
`full_and_faithful_transformSg_of_range_subset`. -/
@[paper Lan26g "cor:dimension_one_base" "(over V, equivalence)"]
theorem isEquivalence_transformSg_of_range_subset (ht : IsEtale B S hS t.hom)
    (hV : Set.range (ptsMap t) ⊆ equivalenceLocus f₁ f₂ E.obj) :
    (transformSg (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
      (isProperHom_snd hf₂)
      (dbCoh_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hE hE₁)
      (isRelPerfOverFst_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ hE₁)
      (isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hfl₁ hf₂
        hE₂)).IsEquivalence := by
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd (pullback.snd f₁ t)
    (pullback.snd f₂ t)) (isNoetherianSpace_of_isProperHom _ hT (isProperHom_snd hf₂))
    (isProperHom_snd (isProperHom_snd hf₁))
  obtain ⟨hqT, hKT, ⟨h₁T, h₂T⟩, hR₁T, hR₂T⟩ := isRelPerfOver_baseChange_of_isEtale f₁ f₂ t hS' hT
    hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ ht hqe (coheratorAdj _ hW.1 hW.2.1)
  have key := preimage_equivalenceLocus_eq f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ
    hR₁ hR₂ ht hqe
  refine ((tfae_isEquivalence_transformSg_of_isQuasiExcellentSpace (pullback.snd f₁ t)
    (pullback.snd f₂ t) hT (isProperHom_snd hf₁) (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂)
    (isFlatHom_snd f₂ t hfl₂) ((pullQc (cubeMap f₁ f₂ t)).obj E) hKT h₁T h₂T _ hR₁T hR₂T
    hqT).out 1 2).2 fun p ↦ ?_
  have hp : p ∈ ptsMap t ⁻¹' equivalenceLocus f₁ f₂ E.obj :=
    hV ⟨p, rfl⟩
  rw [key] at hp
  exact hp

end Setup

/-! ### The generic point of an integral scheme -/

/-- The spectrum of the residue field of a point of a scheme is a Noetherian algebraic space. -/
theorem isNoetherianSpace_residueFieldObject {P : BigFppfOver B S hS}
    (x : (BigFppfOver.toScheme B S hS).obj P) :
    IsNoetherianSpace (Space.yonedaSpace B S hS (AlgebraicSpace.residueFieldObject P x)) :=
  have : _root_.AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.residueFieldObject P x)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian
      (Spec (((BigFppfOver.toScheme B S hS).obj P).residueField x)))
  FourierMukai.AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian _

section GenericPoint

variable (P : BigFppfOver B S hS) [IsIntegral ((BigFppfOver.toScheme B S hS).obj P)]

/-- The point of the algebraic space of an integral scheme given by its generic point. -/
def genericPt : Pts (Space.yonedaSpace B S hS P) :=
  (pointsEquivScheme B S hS P).symm (genericPoint ((BigFppfOver.toScheme B S hS).obj P))

/-- The morphism `Spec κ(ξ) ⟶ X` for the generic point `ξ` of an integral scheme `X`.  An
abbreviation, so that the fibre products along morphisms of representable spaces exist for it. -/
abbrev genericHom : Space.yonedaSpace B S hS (AlgebraicSpace.residueFieldObject P
    (genericPoint ((BigFppfOver.toScheme B S hS).obj P))) ⟶ Space.yonedaSpace B S hS P :=
  representedSpaceMap B S hS (residueFieldObjectHom P _) ≫ stalkHom P _

/-- The étale germ of an integral scheme `X` at its generic point given by the identity of `X`. -/
def genericGerm : EtaleGerm (Space.yonedaSpace B S hS P) (genericPt P) where
  U := P
  hom := 𝟙 _
  isEtale_hom := isEtale_id B S hS _
  point := genericPoint _
  ptsMap_point := congrFun (pointsMap_id B S hS _) _

/-- The local ring of an integral scheme at its generic point is its residue field. -/
instance isIso_residueFieldObjectHom_genericPoint : IsIso (representedSpaceMap B S hS
    (residueFieldObjectHom P (genericPoint ((BigFppfOver.toScheme B S hS).obj P)))) := by
  let X := (BigFppfOver.toScheme B S hS).obj P
  have hb : Function.Bijective (X.residue (genericPoint X)).hom :=
    ⟨RingHom.injective (R := X.functionField) (X.residue (genericPoint X)).hom,
      X.residue_surjective _⟩
  have : IsIso (X.residue (genericPoint X)) := (ConcreteCategory.isIso_iff_bijective _).2 hb
  have : IsIso ((BigFppfOver.toScheme B S hS).map
      (residueFieldObjectHom P (genericPoint X))) :=
    inferInstanceAs (IsIso (Spec.map (X.residue (genericPoint X))))
  have : IsIso (residueFieldObjectHom P (genericPoint X)) :=
    isIso_of_reflects_iso _ (BigFppfOver.toScheme B S hS)
  let e : Space.yonedaSpace B S hS (AlgebraicSpace.residueFieldObject P (genericPoint X)) ≅
      Space.yonedaSpace B S hS (stalkObject P (genericPoint X)) :=
    ObjectProperty.isoMk _ (yoneda.mapIso (asIso (residueFieldObjectHom P (genericPoint X))))
  exact e.isIso_hom

/-- The morphism `Spec κ(ξ) ⟶ X` is quasi-affine. -/
theorem isQuasiAffineHom_genericHom (hP : IsNoetherianSpace (Space.yonedaSpace B S hS P)) :
    AlgebraicSpace.IsQuasiAffineHom (genericHom P) :=
  AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hP.2.1 _
    (inferInstanceAs (Scheme.IsQuasiAffine
    (Spec (((BigFppfOver.toScheme B S hS).obj P).residueField _)))) _

/-- A closed subset of the points of an integral Noetherian scheme of dimension at most one that
does not contain the generic point is finite. -/
theorem finite_of_isClosed_of_genericPt_notMem
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj P)]
    (hdim : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj P) ≤ 1)
    {Z : Set (Pts (Space.yonedaSpace B S hS P))} (hZc : IsClosed Z) (hξ : genericPt P ∉ Z) :
    Z.Finite := by
  let e := schemePointsHomeomorph B S hS P
  have h : (e '' Z).Finite := by
    refine Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset hdim
      (e.isClosedMap _ hZc) fun C hC hCZ ↦ hξ ?_
    rw [irreducibleComponents_eq_singleton] at hC
    rw [Set.mem_singleton_iff.1 hC] at hCZ
    obtain ⟨z, hz, hzξ⟩ := hCZ (Set.mem_univ
      (_root_.genericPoint ((BigFppfOver.toScheme B S hS).obj P)))
    rwa [genericPt, ← hzξ, show (pointsEquivScheme B S hS P).symm (e z) = z from
      e.symm_apply_apply z]
  exact h.of_finite_image e.injective.injOn

variable {Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ Space.yonedaSpace B S hS P)
  (f₂ : Y₂ ⟶ Space.yonedaSpace B S hS P) (hS' : IsNoetherianSpace (Space.yonedaSpace B S hS P))
  (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)

section Kernel

variable {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
  (h₂ : IsRelPerfOverSnd f₁ f₂ K)

/-- The functor `Φ_{K_ξ}^sg` on singularity categories of the fibre `K_ξ` of `K` over the generic
point `ξ`, the base change of `K` along `Spec κ(ξ) ⟶ S'`. -/
def genericTransformSg : Dsg (pullback f₁ (genericHom P)) ⥤ Dsg (pullback f₂ (genericHom P)) :=
  fibreTransformSg f₁ f₂ (genericHom P) hS' (isNoetherianSpace_residueFieldObject _)
    (isQuasiAffineHom_genericHom P hS') hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂

/-- If the functor on singularity categories of the fibre of `K` over the generic point `ξ` is fully
faithful, then `ξ ∈ fm_sg(K)`; if it is an equivalence, then `ξ ∈ FM_sg(K)`. -/
theorem genericPt_mem_locus :
    ((genericTransformSg P f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Full ∧
        (genericTransformSg P f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Faithful →
      genericPt P ∈ fullyFaithfulLocus f₁ f₂ K) ∧
    ((genericTransformSg P f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).IsEquivalence →
      genericPt P ∈ equivalenceLocus f₁ f₂ K) := by
  let s := genericGerm P
  let r : Space.yonedaSpace B S hS (AlgebraicSpace.residueFieldObject P
      (genericPoint ((BigFppfOver.toScheme B S hS).obj P))) ⟶ s.localSpace :=
    representedSpaceMap B S hS (residueFieldObjectHom P _)
  have : IsIso r := isIso_residueFieldObjectHom_genericPoint P
  have h : genericHom P = r ≫ s.localHom :=
    congrArg (representedSpaceMap B S hS (residueFieldObjectHom P _) ≫ ·)
      (Category.comp_id (stalkHom P (genericPoint _))).symm
  have hU := isNoetherianSpace_residueFieldObject (P := P)
    (genericPoint ((BigFppfOver.toScheme B S hS).obj P))
  have hq := isQuasiAffineHom_genericHom P hS'
  have a := fibreTransformSg_congr f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ h hU hq (h ▸ hq)
  have b := fibreTransformSg_iso_comp_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ (asIso r)
    s.localHom (s.isNoetherianSpace_localSpace hS') hU (s.isQuasiAffineHom_localHom hS'.2.1)
    (h ▸ hq)
  exact ⟨fun H ↦ (mem_fullyFaithfulLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).2
      ⟨s, b.1.1 (a.1.1 H)⟩,
    fun H ↦ (mem_equivalenceLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).2
      ⟨s, b.2.1 (a.2.1 H)⟩⟩

end Kernel

variable (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (hE₁ : IsRelPerfOverFst f₁ f₂ E.obj) (hE₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hqe : IsQuasiExcellentSpace (Space.yonedaSpace B S hS P))

include adjZ hR₁ hR₂ hqe in
/-- **Corollary 8.3** (`cor:dimension_one_base`), the first claim for full faithfulness.  In Setup
4.2 let the base be an integral Noetherian scheme of dimension at most one with generic point `ξ`.
If `Φ_{E_ξ}^sg` is fully faithful, then `fm_sg(E)` contains all but finitely many points of the
base.  The statement allows dimension zero, and it counts all points of the base outside `fm_sg(E)`,
not only the closed ones.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair} with $S$ an integral
Noetherian scheme of Krull dimension one. Denote by $\xi$ the generic point of $S$. Set $E_\xi$ to
be the derived pullback of $E$ to
$Y_1\times_S Y_2 \times_S\operatorname{Spec}(\kappa(\xi))$. If
$\Phi^{\operatorname{sg}}_{E_\xi}$ is fully faithful (resp.\ an equivalence), then
$\operatorname{fm}_{\operatorname{sg}}(E)$ (resp.\ $\operatorname{FM}_{\operatorname{sg}}(E)$)
contains all but finitely many closed points of $S$." -/
@[paper Lan26g "cor:dimension_one_base" "(finite complement, fully faithful)"]
theorem finite_compl_fullyFaithfulLocus
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj P)]
    (hdim : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj P) ≤ 1)
    (h : (genericTransformSg P f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).Full ∧
      (genericTransformSg P f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).Faithful) :
    (fullyFaithfulLocus f₁ f₂ E.obj)ᶜ.Finite :=
  finite_of_isClosed_of_genericPt_notMem P hdim
    (isOpen_fullyFaithfulLocus_of_isQuasiExcellentSpace f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂
      adjZ hR₁ hR₂ hqe).isClosed_compl
    (not_not_intro ((genericPt_mem_locus P f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).1 h))

include adjZ hR₁ hR₂ hqe in
/-- **Corollary 8.3** (`cor:dimension_one_base`), the first claim for equivalences.  In Setup 4.2
let the base be an integral Noetherian scheme of dimension at most one with generic point `ξ`.  If
`Φ_{E_ξ}^sg` is an equivalence, then `FM_sg(E)` contains all but finitely many points of the base.
The statement allows dimension zero, and it counts all points of the base outside `FM_sg(E)`, not
only the closed ones.
The source statement is quoted at `finite_compl_fullyFaithfulLocus`. -/
@[paper Lan26g "cor:dimension_one_base" "(finite complement, equivalence)"]
theorem finite_compl_equivalenceLocus
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj P)]
    (hdim : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj P) ≤ 1)
    (h : (genericTransformSg P f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).IsEquivalence) :
    (equivalenceLocus f₁ f₂ E.obj)ᶜ.Finite :=
  finite_of_isClosed_of_genericPt_notMem P hdim
    (isOpen_equivalenceLocus_of_isQuasiExcellentSpace f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂
      adjZ hR₁ hR₂ hqe).isClosed_compl
    (not_not_intro ((genericPt_mem_locus P f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).2 h))

end GenericPoint

end FourierMukai.SingularityCategory
