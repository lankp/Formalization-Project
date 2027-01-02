/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ClosedImmersionStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullbackIsoIdentity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.PointTransformation
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityKernelFiniteSupport
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.IdentityKernelReduction
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.FamilyOfPoints
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperIso

/-!
# The kernel of the identity functor

Let $Z$ be a proper scheme over a field $k$ and $E$ in $D^b_{\mathrm{coh}}(Z \times_k Z)$. If the
restriction of the integral transform $\Phi_E$ to $D^b_{\mathrm{coh}}(Z)$ is isomorphic to the
identity functor, then $E$ is the structure sheaf of the diagonal.

The transform of a closed point $z$ is $\mathcal{O}_z$, so the support of $E$ meets
$p_1^{-1}(z)$ inside $p_2^{-1}(z)$, and it is finite over $Z$ along $p_2$. The transform of
$\mathcal{O}_Z$ is $R(p_2)_*E$, so $E$ is a sheaf, and it is the direct image of $\mathcal{O}_Z$
along a section $(g_0, \operatorname{id}_Z)$ of $p_2$. Hence $\Phi_E \cong L(g_0)^*$. The morphism
$g_0$ fixes the closed points by the statement on the support, and $g_0 = \operatorname{id}_Z$.

## Main results

* `DCAG.FieldKernels.nonempty_iso_diagonal_of_iso_id`: the kernel is the diagonal.

## References

* [Stacks, Tags 00IP, 01KM, 01SB, 01XC, 0FZP, 0G0E]
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward derivedTensor)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)
open DCAG.Duality hiding derivedPullback derivedPushforward derivedTensor
open DCAG.CompleteIntersection (derivedPushforwardStructureSheaf skyscraperObj)

universe u

noncomputable section

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] {Z : Scheme.{u}} (b : Z ⟶ Spec (.of k)) [IsProper b]
  {E : DerivedCategory (pullback b b).Modules} (hE : boundedCoherentDerived _ E)

include hE

/-- If $\Phi_E(\mathcal{O}_z) \cong \mathcal{O}_z$ for a closed point $z$, then the support of $E$
meets $p_1^{-1}(z)$ inside $p_2^{-1}(z)$. -/
theorem snd_eq_of_mem_derivedSupp {z : Z} (hz : IsClosed ({z} : Set Z))
    (e : (fourierMukai b b E).obj (skyscraperObj Z z) ≅ skyscraperObj Z z)
    {v : (pullback b b : Scheme.{u})} (hv : v ∈ Scheme.Modules.derivedSupp E)
    (h : pullback.fst b b v = z) : pullback.snd b b v = z := by
  have := isNoetherian_pullback_self b
  have := isClosed_singleton_iff_isClosedImmersion.1 hz
  let i := baseChangeInclusion b b (Z.fromSpecResidueField z)
  have : IsFinite (i ≫ pullback.snd b b) := isFinite_baseChangeInclusion_snd b b hz
  have : IsNoetherian (pullback (Z.fromSpecResidueField z ≫ b) b : Scheme.{u}) :=
    isNoetherian_of_locallyOfFiniteType i
  let K := (derivedPullback i).obj E
  have hK (j : ℤ) : ((DerivedCategory.homologyFunctor _ j).obj K).IsQuasicoherent :=
    isQuasicoherentDerived_of_isPseudoCoherent _ K
      (DerivedFibreBetti.isPseudoCoherent_derivedPullback i E
        (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE)) j
  have h₁ : Scheme.Modules.derivedSupp ((derivedPushforward (i ≫ pullback.snd b b)).obj K) = {z} :=
    (Scheme.Modules.derivedSupp_eq_of_iso
      ((integralTransformSkyscraperIso b b hz E).symm ≪≫ e)).trans
        (CompleteIntersection.derivedSupp_skyscraperObj hz)
  have h₂ := Scheme.Modules.derivedSupp_subset_preimage_of_isAffineHom (i ≫ pullback.snd b b) hK
    hz h₁.subset
  have h₃ := Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived i hE
  obtain ⟨w, rfl⟩ : v ∈ Set.range i := by
    rw [range_baseChangeInclusion, Scheme.range_fromSpecResidueField]
    exact h
  exact h₂ (h₃.superset hv)

variable (hId : ∀ z : Z, IsClosed ({z} : Set Z) →
  Nonempty ((fourierMukai b b E).obj (skyscraperObj Z z) ≅ skyscraperObj Z z))

include hId

/-- If $\Phi_E(\mathcal{O}_z) \cong \mathcal{O}_z$ for all closed points $z$, then the support of
$E$ meets $p_2^{-1}(z)$ inside $p_1^{-1}(z)$ for every closed point $z$. -/
theorem derivedSupp_inter_preimage_snd_subset {z : Z} (hz : IsClosed ({z} : Set Z)) :
    Scheme.Modules.derivedSupp E ∩ pullback.snd b b ⁻¹' {z} ⊆ pullback.fst b b ⁻¹' {z} := by
  have := isNoetherian_pullback_self b
  have := LocallyOfFiniteType.jacobsonSpace (pullback.fst b b ≫ b)
  have hc : IsClosed (Scheme.Modules.derivedSupp E ∩ pullback.snd b b ⁻¹' {z}) :=
    (Scheme.Modules.isClosed_derivedSupp hE).inter (hz.preimage (pullback.snd b b).continuous)
  rw [← closure_inter_closedPoints hc]
  refine closure_minimal ?_ (hz.preimage (pullback.fst b b).continuous)
  rintro v ⟨⟨hv, hv₂⟩, hvc⟩
  have hv₁ : IsClosed ({pullback.fst b b v} : Set Z) := by
    simpa using (pullback.fst b b).isClosedMap _ hvc
  exact (snd_eq_of_mem_derivedSupp b hE hv₁ (hId _ hv₁).some hv rfl).symm.trans hv₂

/-- The closed subscheme $S$ of $Z \times_k Z$ defined by the annihilator of
$\bigoplus_i \mathcal{H}^i(E)$ is finite over $Z$ along the second projection. -/
theorem isFinite_annihilatorIdeal_cohomologySum_snd (c d : ℤ) :
    IsFinite ((Scheme.Modules.annihilatorIdeal
      (Scheme.Modules.cohomologySum E c d)).subschemeι ≫ pullback.snd b b) := by
  have := LocallyOfFiniteType.jacobsonSpace b
  have hF := Scheme.Modules.isCoherent_cohomologySum c d hE.2
  have := SheafOfModules.isQuasicoherent_of_isCoherent (Scheme.Modules.cohomologySum E c d)
  have := hF.isFiniteType
  refine Scheme.Modules.isFinite_annihilatorIdeal_subschemeι_comp _ _ fun z hz ↦ ?_
  refine (finite_preimage_singleton_inter_of_isClosed b hz).subset fun v hv ↦ ⟨?_, hv.2⟩
  exact derivedSupp_inter_preimage_snd_subset b hE hId hz
    ⟨Scheme.Modules.supp_cohomologySum_subset c d hv.1, hv.2⟩

/-- If moreover $R(p_2)_*E \cong \mathcal{O}_Z$, then the cohomology sheaves of $E$ in degrees
$i \neq 0$ are zero, and $(p_2)_*\mathcal{H}^0(E) \cong \mathcal{O}_Z$. -/
theorem isZero_homology_and_nonempty_pushforward_snd_homology_iso
    (e : (derivedPushforward (pullback.snd b b)).obj E ≅ derivedUnitObject Z) :
    (∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ i).obj E)) ∧
      Nonempty ((Scheme.Modules.pushforward (pullback.snd b b)).obj
        ((DerivedCategory.homologyFunctor _ 0).obj E) ≅ SheafOfModules.unit Z.ringCatSheaf) := by
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hE.1
  have := (DerivedCategory.isGE_iff E c).2 fun i hi ↦ hc i hi
  have := (DerivedCategory.isLE_iff E d).2 fun i hi ↦ hd i hi
  have := isFinite_annihilatorIdeal_cohomologySum_snd b hE hId c d
  have e' := Scheme.Modules.nonempty_homology_derivedPushforward_iso_pushforward_homology
    (pullback.snd b b) c d hE.2
  refine ⟨fun i hi ↦ ?_, ⟨(e' 0).some.symm ≪≫ (DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _⟩⟩
  refine Scheme.Modules.isZero_homology_of_isZero_pushforward (pullback.snd b b) c d hE.2 ?_
  refine IsZero.of_iso ?_ ((e' i).some.symm ≪≫ (DerivedCategory.homologyFunctor _ i).mapIso e)
  let O : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  rcases hi.lt_or_gt with hi | hi
  · exact DerivedCategory.isZero_of_isGE ((DerivedCategory.singleFunctor _ 0).obj O) 0 i hi
  · exact DerivedCategory.isZero_of_isLE ((DerivedCategory.singleFunctor _ 0).obj O) 0 i hi

/-- If moreover $R(p_2)_*E \cong \mathcal{O}_Z$, then $E$ is the direct image of $\mathcal{O}_Z$
along a section of the second projection ([Stacks, Tag 0FZP]). -/
theorem exists_section_iso_of_pushforward_snd
    (e : (derivedPushforward (pullback.snd b b)).obj E ≅ derivedUnitObject Z) :
    ∃ s : Z ⟶ pullback b b, s ≫ pullback.snd b b = 𝟙 Z ∧
      Nonempty (E ≅ (derivedPushforward s).obj (derivedUnitObject Z)) := by
  obtain ⟨hzero, ⟨u⟩⟩ := isZero_homology_and_nonempty_pushforward_snd_homology_iso b hE hId e
  -- the direct sum of the cohomology sheaves is the one in degree `0`
  let F := Scheme.Modules.cohomologySum E 0 0
  obtain ⟨w⟩ := Scheme.Modules.nonempty_cohomologySum_iso 0 0 (Set.left_mem_Icc.2 le_rfl) hzero
  have hF : F.IsCoherent := Scheme.Modules.isCoherent_cohomologySum 0 0 hE.2
  have : F.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_isCoherent F
  have := hF.isFiniteType
  have := isFinite_annihilatorIdeal_cohomologySum_snd b hE hId 0 0
  let u' := (Scheme.Modules.pushforward (pullback.snd b b)).mapIso w ≪≫ u
  have := AlgebraicGeometry.SheafOfModules.isInvertible_unit Z.presheaf Z.ringCatSheaf.property
  have : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.property
      ((Scheme.Modules.pushforward (pullback.snd b b)).obj F) :=
    DCAG.SheafOfModules.isInvertible_of_iso Z.presheaf Z.ringCatSheaf.property u'.symm
  obtain ⟨s, hs, ⟨es⟩⟩ := Scheme.Modules.exists_section_iso_pushforward_of_invertible_pushforward
    (pullback.snd b b) F
  have : IsClosedImmersion (s ≫ pullback.snd b b) := hs ▸ inferInstance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s (pullback.snd b b)
  have : E.IsGE 0 := (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ hzero i hi.ne
  have : E.IsLE 0 := (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ hzero i hi.ne'
  obtain ⟨N, ⟨v⟩⟩ := E.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  let v' : N ≅ F := ((DerivedCategory.homologyFunctor _ 0).mapIso v ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app N).symm ≪≫ w.symm
  exact ⟨s, hs, ⟨v ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
      (v' ≪≫ es ≪≫ (Scheme.Modules.pushforward s).mapIso u') ≪≫
    (DCAG.Thickenings.derivedPushforwardSingleIso s.toLRSHom.toShHom s.isClosedEmbedding
      (SheafOfModules.unit Z.ringCatSheaf)).symm⟩⟩

/-- If $E$ is the direct image of $\mathcal{O}_Z$ along a section $s$ of the second projection, then
$p_1(s(z)) = z$ for every closed point $z$: the point $s(z)$ is a closed point of the support of $E$
with image $z$ under $p_2$. -/
theorem fst_section_eq (s : Z ⟶ pullback b b) (hs : s ≫ pullback.snd b b = 𝟙 Z)
    (e : E ≅ (derivedPushforward s).obj (derivedUnitObject Z)) {z : Z} (hz :
      IsClosed ({z} : Set Z)) :
    (s ≫ pullback.fst b b).base z = z := by
  have : IsClosedImmersion (s ≫ pullback.snd b b) := hs ▸ inferInstance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s (pullback.snd b b)
  have h₂ : pullback.snd b b (s z) = z :=
    (Scheme.Hom.comp_apply ..).symm.trans congr($hs z)
  have hv : s z ∈ Scheme.Modules.derivedSupp E :=
    ((Scheme.Modules.derivedSupp_eq_of_iso e).trans
      (derivedSupp_derivedPushforward_derivedUnitObject s)).superset ⟨z, rfl⟩
  exact derivedSupp_inter_preimage_snd_subset b hE hId hz ⟨hv, h₂⟩

omit [IsProper b] hE hId in
/-- A natural isomorphism $Lg^* \cong \operatorname{id}$ on $D^b_{\mathrm{coh}}(Z)$ gives a natural
isomorphism $g^* \cong \operatorname{id}$ on coherent sheaves. -/
theorem nonempty_natIso_pullback_of_derivedPullback (g : Z ⟶ Z)
    (ν : (boundedCoherentDerived Z).ι ⋙ derivedPullback g ≅ (boundedCoherentDerived Z).ι) :
    Nonempty ((coherentObjects Z).ι ⋙ Scheme.Modules.pullback g ≅ (coherentObjects Z).ι) := by
  let σ := DerivedCategory.singleFunctor Z.Modules 0
  let H := DerivedCategory.homologyFunctor Z.Modules 0
  let S : (coherentObjects Z).FullSubcategory ⥤ (boundedCoherentDerived Z).FullSubcategory :=
    (boundedCoherentDerived Z).lift ((coherentObjects Z).ι ⋙ σ)
      fun F ↦ boundedCoherentDerived_single F.property
  let l : S ⋙ (boundedCoherentDerived Z).ι ≅ (coherentObjects Z).ι ⋙ σ :=
    (boundedCoherentDerived Z).liftCompιIso _ _
  let e₁ : (coherentObjects Z).ι ⋙ Scheme.Modules.pullback g ≅
      ((coherentObjects Z).ι ⋙ σ) ⋙ (derivedPullback g ⋙ H) :=
    Functor.isoWhiskerLeft (coherentObjects Z).ι
      (DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologyDerivedPullbackSingleNatIso
        g.toLRSHom.toShHom 0).symm
  let e₂ : ((coherentObjects Z).ι ⋙ σ) ⋙ (derivedPullback g ⋙ H) ≅
      (S ⋙ ((boundedCoherentDerived Z).ι ⋙ derivedPullback g)) ⋙ H :=
    Functor.isoWhiskerRight l.symm (derivedPullback g ⋙ H)
  let e₃ : (S ⋙ ((boundedCoherentDerived Z).ι ⋙ derivedPullback g)) ⋙ H ≅
      (S ⋙ (boundedCoherentDerived Z).ι) ⋙ H :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft S ν) H
  let e₄ : (S ⋙ (boundedCoherentDerived Z).ι) ⋙ H ≅ (coherentObjects Z).ι ⋙ (σ ⋙ H) :=
    Functor.isoWhiskerRight l H
  let e₅ : (coherentObjects Z).ι ⋙ (σ ⋙ H) ≅ (coherentObjects Z).ι ⋙ 𝟭 Z.Modules :=
    Functor.isoWhiskerLeft (coherentObjects Z).ι
      (DerivedCategory.singleFunctorCompHomologyFunctorIso Z.Modules 0)
  exact ⟨e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ e₅ ≪≫ (coherentObjects Z).ι.rightUnitor⟩

omit hId in
/-- **Lemma 3.9** (`lem:identity-kernel`).

Source statement: "Let $k$ be a field, $Z$ a proper scheme over $k$, and $E\in
D^b_{\operatorname{coh}}(Z \times_k Z)$. If the restriction of $\Phi_E$ to
$D^b_{\operatorname{coh}}(Z)$ is isomorphic to the identity functor, then $E$ is isomorphic to
$\mathbf{R}(\Delta_Z)_\ast \mathcal{O}_Z$."

**The kernel of the identity.** Let $Z$ be a proper scheme over a field $k$ and $E$ in
$D^b_{\mathrm{coh}}(Z \times_k Z)$ such that the restriction of $\Phi_E$ to $D^b_{\mathrm{coh}}(Z)$
is isomorphic to the identity functor. Then $E \cong R\Delta_*\mathcal{O}_Z$ for the diagonal
$\Delta$ of $Z$. -/
@[paper Lan26n "lem:identity-kernel"]
theorem nonempty_iso_diagonal_of_iso_id
    (θ : Nonempty ((boundedCoherentDerived Z).ι ⋙ fourierMukai b b E ≅
      (boundedCoherentDerived Z).ι)) :
    Nonempty (E ≅ derivedPushforwardStructureSheaf (pullback.diagonal b)) := by
  obtain ⟨θ⟩ := θ
  have : IsNoetherian Z :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian b
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace b }
  have := LocallyOfFiniteType.jacobsonSpace b
  have hp (z : Z) (hz : IsClosed ({z} : Set Z)) :
      Nonempty ((fourierMukai b b E).obj (skyscraperObj Z z) ≅ skyscraperObj Z z) :=
    ⟨θ.app ⟨_, CompleteIntersection.derivedCategoryBBounded_isCoherent_skyscraperObj z hz⟩⟩
  have hO : boundedCoherentDerived Z (derivedUnitObject Z) := boundedCoherentDerived_single
    (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _)
  let e : (derivedPushforward (pullback.snd b b)).obj E ≅ derivedUnitObject Z :=
    (derivedPushforward (pullback.snd b b)).mapIso (((dtenLeftUnitIso (pullback b b)).app E).symm ≪≫
      ((derivedTensor (pullback b b)).flip.obj E).mapIso
        (DCAG.Cohomology.DerivedProjectionFormula.derivedPullbackUnitIso
          (pullback.fst b b).toLRSHom.toShHom).symm) ≪≫ θ.app ⟨_, hO⟩
  obtain ⟨s, hs, ⟨es⟩⟩ := exists_section_iso_of_pushforward_snd b hE hp e
  let ν : (boundedCoherentDerived Z).ι ⋙ derivedPullback (s ≫ pullback.fst b b) ≅
      (boundedCoherentDerived Z).ι :=
    Functor.isoWhiskerLeft (boundedCoherentDerived Z).ι
      ((fourierMukaiIsoDerivedPullbackOfCompSndEqId b b s hs).symm ≪≫
        (Functor.isoWhiskerLeft (fourierMukaiPullback b b)
          (Functor.isoWhiskerRight ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
            (pullback b b).toRingedSpace.sheaf).flip.mapIso es)
              (fourierMukaiPushforward b b))).symm) ≪≫ θ
  obtain ⟨μ⟩ := nonempty_natIso_pullback_of_derivedPullback _ ν
  have hs' : s ≫ pullback.fst b b = 𝟙 Z := Scheme.eq_id_of_natIso_pullback _ μ b
    (by rw [Category.assoc, pullback.condition, reassoc_of% hs])
      fun z hz ↦ fst_section_eq b hE hp s hs es hz
  exact iso_diagonalFourierMukaiKernel_of_isSection b E s hs' hs es

end DCAG.FieldKernels
