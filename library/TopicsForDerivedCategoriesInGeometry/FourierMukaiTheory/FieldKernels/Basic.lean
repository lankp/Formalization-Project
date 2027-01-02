/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedFunctors
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.QuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedStructureSheaf
public import Preliminaries.Tags.Attribute
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Defs
public import TriangulatedCategories.Defs

/-!
# Kernels of Fourier–Mukai partners: basic properties

The properties of the notions of
`TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Defs`.

## Main results

* `DCAG.FieldKernels.isPartnerKernel_iff`: the condition in terms of AxiomMath's
  `AlgebraicGeometry.fourierMukaiOn`, the integral transform between two full subcategories.
* `DCAG.FieldKernels.rightKernel_eq`, `DCAG.FieldKernels.leftKernel_eq`: the
  formulas for $E^r$ and $E^\ell$, and `DCAG.FieldKernels.rightKernelRepresentableBy`,
  `DCAG.FieldKernels.leftKernelRepresentableBy`: the functors which they represent.
* `DCAG.FieldKernels.fourierMukaiSwapKernelIso`: the integral transform with kernel
  $\mathbf{L}s^*A$ is $M \mapsto
  \mathbf{R}(p_1)_*(\mathbf{L}p_2^*M \otimes^{\mathbf{L}} A)$.
* `DCAG.FieldKernels.isPullback_productBaseChangeProj`: the source of the projection is
  $(Z \times_k Y) \times_k \operatorname{Spec}(k')$.

## References

* [Stacks] Stacks Project, Tags 0A9E and 0FYQ
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules
  (derivedPullback derivedPullbackTensorIso derivedPushforward derivedTensor)
open CategoryTheory Limits AlgebraicGeometry
open DCAG.CategoricalPreliminaries
open DCAG.Duality hiding derivedPullback derivedPushforward derivedTensor
open DerivedCategoryB (derivedCategoryB)
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

section Isomorphism

variable {W' W X Y : Scheme.{u}} (e : W' ⟶ W) [IsIso e] {p : W ⟶ X} {q : W ⟶ Y} {p' : W' ⟶ X}
  {q' : W' ⟶ Y}

/-- For an isomorphism $e \colon W' \to W$, the functors
$M \mapsto \mathbf{R}(qe)_*(\mathbf{L}(pe)^*M \otimes^{\mathbf{L}} \mathbf{L}e^*A)$ and
$M \mapsto \mathbf{R}q_*(\mathbf{L}p^*M \otimes^{\mathbf{L}} A)$ are isomorphic. -/
def spanPullbackIso (hp : e ≫ p = p') (hq : e ≫ q = q') (A : DerivedCategory W.Modules) :
    derivedPullback p' ⋙ (derivedTensor W').flip.obj ((derivedPullback e).obj A) ⋙
      derivedPushforward q' ≅
        derivedPullback p ⋙ (derivedTensor W).flip.obj A ⋙ derivedPushforward q :=
  Functor.isoWhiskerRight (Scheme.Modules.derivedPullbackFactorIso e p p' hp).symm
      ((derivedTensor W').flip.obj ((derivedPullback e).obj A) ⋙ derivedPushforward q') ≪≫
    Functor.isoWhiskerLeft (derivedPullback p)
      (Functor.isoWhiskerRight (derivedPullbackTensorIso e A).symm (derivedPushforward q') ≪≫
        Functor.isoWhiskerLeft ((derivedTensor W).flip.obj A ⋙ derivedPullback e)
          (Scheme.Modules.derivedPushforwardFactorIso e q q' hq).symm ≪≫
        Functor.isoWhiskerLeft ((derivedTensor W).flip.obj A)
          (Functor.isoWhiskerRight (Scheme.Modules.derivedUnitIso e).symm (derivedPushforward q)))

end Isomorphism

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)

section Swap

/-- The complex $\mathbf{L}s^*A$ is the derived pullback of $A$ along the exchange of the
factors. -/
theorem swapKernel_eq (A : DerivedCategory (pullback f₁ f₂).Modules) :
    swapKernel f₁ f₂ A = (derivedPullback (pullbackSymmetry f₂ f₁).hom).obj A := rfl

/-- The integral transform with kernel $\mathbf{L}s^*A$ is
$M \mapsto \mathbf{R}(p_1)_*(\mathbf{L}p_2^*M \otimes^{\mathbf{L}} A)$. -/
def fourierMukaiSwapKernelIso (A : DerivedCategory (pullback f₁ f₂).Modules) :
    fourierMukai f₂ f₁ (swapKernel f₁ f₂ A) ≅
      derivedPullback (pullback.snd f₁ f₂) ⋙ (derivedTensor (pullback f₁ f₂)).flip.obj A ⋙
        derivedPushforward (pullback.fst f₁ f₂) :=
  spanPullbackIso (pullbackSymmetry f₂ f₁).hom (pullbackSymmetry_hom_comp_snd f₂ f₁)
    (pullbackSymmetry_hom_comp_fst f₂ f₁) A

end Swap

section Partners

/-- $\Phi_E$ restricts to an equivalence on the complexes with quasi-coherent cohomology if and only
if the functor `quasiCoherentFourierMukai` is an equivalence. -/
theorem isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai [QuasiCompact f₁]
    [QuasiSeparated f₁] {E : DerivedCategory (pullback f₁ f₂).Modules}
    (hE : derivedQuasiCoherent (pullback f₁ f₂) E) :
    IsEquivalenceOn (derivedQuasiCoherent Y₁) (derivedQuasiCoherent Y₂) (fourierMukai f₁ f₂ E) ↔
      (quasiCoherentFourierMukai f₁ f₂ E hE).IsEquivalence :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun M hM ↦ isQuasicoherent_homology_fourierMukai f₁ f₂ E hE M hM, h⟩⟩

variable {f₁ f₂}

/-- `E` is the kernel of a partnership if and only if it is in $D^b_{\mathrm{coh}}$, $\Phi_E$
preserves quasi-coherent cohomology, and the induced functor between the full subcategories
$D_{qc}(Y_1)$ and $D_{qc}(Y_2)$ is an equivalence. -/
theorem isPartnerKernel_iff {E : DerivedCategory (pullback f₁ f₂).Modules} :
    IsPartnerKernel f₁ f₂ E ↔ boundedCoherentDerived _ E ∧
      ∃ h : ∀ M : (derivedCategoryB (A := Y₁.Modules)
          (SheafOfModules.isQuasicoherent Y₁.ringCatSheaf)).FullSubcategory,
        derivedCategoryB (A := Y₂.Modules) (SheafOfModules.isQuasicoherent Y₂.ringCatSheaf)
          ((fourierMukai f₁ f₂ E).obj M.obj),
        (fourierMukaiOn f₁ f₂ E _ _ h).IsEquivalence :=
  ⟨fun ⟨hE, h, h'⟩ ↦ ⟨hE, fun M ↦ h M.obj M.property, h'⟩,
    fun ⟨hE, h, h'⟩ ↦ ⟨hE, fun M hM ↦ h ⟨M, hM⟩, h'⟩⟩

/-- The kernel of a partnership has quasi-coherent cohomology. -/
theorem IsPartnerKernel.isQCohAll {E : DerivedCategory (pullback f₁ f₂).Modules}
    (hE : IsPartnerKernel f₁ f₂ E) : derivedQuasiCoherent (pullback f₁ f₂) E :=
  boundedCoherentDerived_le_isQuasicoherent _ E hE.mem_boundedCoherentDerived

end Partners

section AdjointKernels

variable [QuasiCompact f₁] [QuasiSeparated f₁] [QuasiCompact f₂] [QuasiSeparated f₂]

section Right

/-- The formula for $E^r$. -/
theorem rightKernel_eq [CompactSpace S] [QuasiSeparatedSpace S]
    (E : DerivedCategory (pullback f₁ f₂).Modules) :
    haveI := QuasiCompact.compactSpace_of_compactSpace f₂
    haveI := quasiSeparatedSpace_of_quasiSeparated f₂
    haveI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f₁ f₂)
    haveI := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f₁ f₂)
    rightKernel f₁ f₂ E = ((DCAG.SheafOfModules.derivedSheafHom (pullback f₁ f₂).sheaf).obj
      (.op E)).obj (pullback.snd f₁ f₂).twistedStructureSheaf.obj := rfl

/-- The complex $E^r$ has quasi-coherent cohomology for $E \in D^b_{\mathrm{coh}}$. -/
theorem derivedQuasiCoherent_rightKernel [AlgebraicGeometry.IsNoetherian S]
    [LocallyOfFiniteType f₁] [LocallyOfFiniteType f₂]
    {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : boundedCoherentDerived _ E) :
    derivedQuasiCoherent (pullback f₁ f₂) (rightKernel f₁ f₂ E) :=
  have := isNoetherian_of_locallyOfFiniteType f₂
  have := isNoetherian_of_locallyOfFiniteType (pullback.snd f₁ f₂)
  (pullback.snd f₁ f₂).derivedQuasiCoherent_relativeDual
    (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE)

/-- **The complex $E^r$ represents the functor $M \mapsto
\operatorname{Hom}(\mathbf{R}(p_2)_*(M \otimes^{\mathbf{L}} E), \mathcal{O}_{Y_2})$** on the
complexes with quasi-coherent cohomology, for $E \in D^b_{\mathrm{coh}}$. -/
def rightKernelRepresentableBy [AlgebraicGeometry.IsNoetherian S]
    [LocallyOfFiniteType f₁] [LocallyOfFiniteType f₂]
    {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : boundedCoherentDerived _ E) :
    haveI := QuasiCompact.compactSpace_of_compactSpace f₂
    haveI := quasiSeparatedSpace_of_quasiSeparated f₂
    haveI := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f₁ f₂)
    haveI := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f₁ f₂)
    (((pullback.snd f₁ f₂).tensorPushforwardQc
      (boundedCoherentDerived_le_isQuasicoherent _ E hE)).op ⋙
        yoneda.obj Y₂.structureSheafQc).RepresentableBy
      ⟨rightKernel f₁ f₂ E, derivedQuasiCoherent_rightKernel f₁ f₂ hE⟩ :=
  have := isNoetherian_of_locallyOfFiniteType f₂
  have := isNoetherian_of_locallyOfFiniteType (pullback.snd f₁ f₂)
  (pullback.snd f₁ f₂).relativeDualRepresentableBy
    (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE) _

end Right

section Left

/-- The formula for $E^\ell$. -/
theorem leftKernel_eq [CompactSpace S] [QuasiSeparatedSpace S]
    (E : DerivedCategory (pullback f₁ f₂).Modules) :
    haveI := QuasiCompact.compactSpace_of_compactSpace f₁
    haveI := quasiSeparatedSpace_of_quasiSeparated f₁
    haveI := QuasiCompact.compactSpace_of_compactSpace (pullback.fst f₁ f₂)
    haveI := quasiSeparatedSpace_of_quasiSeparated (pullback.fst f₁ f₂)
    leftKernel f₁ f₂ E = ((DCAG.SheafOfModules.derivedSheafHom (pullback f₁ f₂).sheaf).obj
      (.op E)).obj (pullback.fst f₁ f₂).twistedStructureSheaf.obj := rfl

/-- The complex $E^\ell$ has quasi-coherent cohomology for $E \in D^b_{\mathrm{coh}}$. -/
theorem derivedQuasiCoherent_leftKernel [AlgebraicGeometry.IsNoetherian S]
    [LocallyOfFiniteType f₁] [LocallyOfFiniteType f₂]
    {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : boundedCoherentDerived _ E) :
    derivedQuasiCoherent (pullback f₁ f₂) (leftKernel f₁ f₂ E) :=
  have := isNoetherian_of_locallyOfFiniteType f₁
  have := isNoetherian_of_locallyOfFiniteType (pullback.fst f₁ f₂)
  (pullback.fst f₁ f₂).derivedQuasiCoherent_relativeDual
    (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE)

/-- **The complex $E^\ell$ represents the functor $M \mapsto
\operatorname{Hom}(\mathbf{R}(p_1)_*(M \otimes^{\mathbf{L}} E), \mathcal{O}_{Y_1})$** on the
complexes with quasi-coherent cohomology, for $E \in D^b_{\mathrm{coh}}$. -/
def leftKernelRepresentableBy [AlgebraicGeometry.IsNoetherian S]
    [LocallyOfFiniteType f₁] [LocallyOfFiniteType f₂]
    {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : boundedCoherentDerived _ E) :
    haveI := QuasiCompact.compactSpace_of_compactSpace f₁
    haveI := quasiSeparatedSpace_of_quasiSeparated f₁
    haveI := QuasiCompact.compactSpace_of_compactSpace (pullback.fst f₁ f₂)
    haveI := quasiSeparatedSpace_of_quasiSeparated (pullback.fst f₁ f₂)
    (((pullback.fst f₁ f₂).tensorPushforwardQc
      (boundedCoherentDerived_le_isQuasicoherent _ E hE)).op ⋙
        yoneda.obj Y₁.structureSheafQc).RepresentableBy
      ⟨leftKernel f₁ f₂ E, derivedQuasiCoherent_leftKernel f₁ f₂ hE⟩ :=
  have := isNoetherian_of_locallyOfFiniteType f₁
  have := isNoetherian_of_locallyOfFiniteType (pullback.fst f₁ f₂)
  (pullback.fst f₁ f₂).relativeDualRepresentableBy
    (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE) _

end Left

end AdjointKernels

section BaseChange

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k'] {Z Y : Scheme.{u}}
variable (a : Z ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))

/-- The projection $(Z \times_k Y) \times_k \operatorname{Spec}(k') \to Z \times_k Y$ is compatible
with the projections to $Z$. -/
@[reassoc (attr := simp)]
theorem productBaseChangeProj_fst :
    productBaseChangeProj k' a b ≫ pullback.fst a b = pullback.fst _ _ ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- The projection $(Z \times_k Y) \times_k \operatorname{Spec}(k') \to Z \times_k Y$ is compatible
with the projections to $Y$. -/
@[reassoc (attr := simp)]
theorem productBaseChangeProj_snd :
    productBaseChangeProj k' a b ≫ pullback.snd a b = pullback.snd _ _ ≫ pullback.fst _ _ :=
  pullback.lift_snd _ _ _

/-- The projection from $(Z \times_k Y) \times_k \operatorname{Spec}(k')$ to $Z \times_k Y$ is the
base change of $Z \times_k \operatorname{Spec}(k') \to Z$ along the first projection. -/
theorem isPullback_productBaseChangeProj_fst :
    IsPullback (productBaseChangeProj k' a b) (pullback.fst _ _) (pullback.fst a b)
      (pullback.fst a (fieldExtensionMap k k')) := by
  refine IsPullback.of_right ?_ (productBaseChangeProj_fst k' a b)
    (IsPullback.of_hasPullback a b).flip
  rw [productBaseChangeProj_snd, pullback.condition]
  exact (IsPullback.of_hasPullback _ _).flip.paste_horiz (IsPullback.of_hasPullback _ _)

/-- The source of `productBaseChangeProj` is $(Z \times_k Y) \times_k \operatorname{Spec}(k')$. -/
theorem isPullback_productBaseChangeProj :
    IsPullback (productBaseChangeProj k' a b)
      (pullback.fst _ _ ≫ pullback.snd a (fieldExtensionMap k k')) (pullback.fst a b ≫ a)
      (fieldExtensionMap k k') :=
  (isPullback_productBaseChangeProj_fst k' a b).paste_vert (IsPullback.of_hasPullback _ _)

end BaseChange

end DCAG.FieldKernels
