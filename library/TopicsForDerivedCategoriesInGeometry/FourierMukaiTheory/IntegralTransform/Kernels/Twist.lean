/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Triangulated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InvertibleDerivedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Generation
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Convolution
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Restriction
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization

/-!
# Twisting a kernel by complexes of the two factors

Let `f₁ : Y₁ ⟶ Z`, `f₂ : Y₂ ⟶ Z` be morphisms of algebraic spaces with `f₁` proper, `p₁`, `p₂` the
projections of `Y₁ ×_Z Y₂`, and `K`, `M`, `N` complexes with quasi-coherent cohomology on
`Y₁ ×_Z Y₂`, `Y₁`, `Y₂`. By the projection formula the transform with kernel
`(p₁^*M ⊗ K) ⊗ p₂^*N` is `E ↦ Φ_K(E ⊗ M) ⊗ N`. If `M` and `N` have tensor inverses, it is an
equivalence on `D^b_coh` if `Φ_K` is.

## Main definitions

* `DCAG.IntegralTransform.twistedKernel`: the kernel `(p₁^*M ⊗ K) ⊗ p₂^*N`.

## Main results

* `DCAG.IntegralTransform.nonempty_transformOver_twistedKernel_iso`: the transform of the
  twisted kernel.
* `DCAG.IntegralTransform.isEquivalenceOn_transformOver_twistedKernel`: it is an equivalence
  on `D^b_coh` if `Φ_K` is and `M`, `N` are invertible.

## References

* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)

## Tags

integral transform, kernel, projection formula, invertible sheaf
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

open DCAG.BaseChange DCAG.CategoricalPreliminaries
open DCAG.Equivalence

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Tensoring with an invertible complex -/

section Invertible

variable {Y : AlgebraicSpaces B S hS} {M M' : D B S hS Y}

/-- Tensoring with `M` and then with `M'` is isomorphic to the identity if `M ⊗ M' ≅ 𝒪`. -/
def tensorCompIsoId (e : tensorObj M M' ≅ structureObj Y) :
    (tensor Y).flip.obj M ⋙ (tensor Y).flip.obj M' ≅ 𝟭 (D B S hS Y) :=
  tensorAssoc M M' ≪≫ (tensor Y).flip.mapIso e ≪≫ tensorRightUnitor Y

/-- Tensoring with a complex `M` that has a tensor inverse is an equivalence of `D(𝒪_Y)`. -/
theorem isEquivalence_tensor (e : tensorObj M M' ≅ structureObj Y) :
    ((tensor Y).flip.obj M).IsEquivalence :=
  let e' : tensorObj M' M ≅ structureObj Y := ((tensorBraiding Y).app M').app M ≪≫ e
  (CategoryTheory.Equivalence.mk ((tensor Y).flip.obj M) ((tensor Y).flip.obj M')
    (tensorCompIsoId e).symm (tensorCompIsoId e')).isEquivalence_functor

/-- A complex `M` that has a tensor inverse is perfect (Stacks, Tag 0FPY). -/
theorem perf_of_tensorObj_iso (e : tensorObj M M' ≅ structureObj Y) : Perf Y M :=
  letI := (smallEtaleDerivedTensorProduct B S hS Y).monoidal
  isPerfect_of_isInvertible Y M ⟨⟨M', e, ((tensorBraiding Y).app M').app M ≪≫ e⟩⟩

/-- Tensoring with a perfect complex on the right preserves `D^b_coh`, on a quasi-compact algebraic
space. -/
theorem dbCoh_tensorObj_perf (hY : IsQuasiCompactSpace B S hS Y.1) (hM : Perf Y M) {E : D B S hS Y}
    (hE : DbCoh Y E) : DbCoh Y (tensorObj E M) :=
  (DbCoh Y).prop_of_iso (((tensorBraiding Y).app M).app E)
    (DCAG.AlgebraicSpace.dbCoh_tensorObj_of_perf hY hM hE)

end Invertible

/-! ### The twisted kernel -/

section Twist

variable {Z Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z)
  (K : D B S hS (pullback f₁ f₂)) (M : D B S hS Y₁) (N : D B S hS Y₂)

/-- The kernel `(p₁^*M ⊗^L K) ⊗^L p₂^*N` on `Y₁ ×_Z Y₂`. -/
def twistedKernel : D B S hS (pullback f₁ f₂) :=
  tensorObj (tensorObj ((pull (pullback.fst f₁ f₂)).obj M) K) ((pull (pullback.snd f₁ f₂)).obj N)

/-- The twisted kernel is `Lp₁^*M ⊗^L K ⊗^L Lp₂^*N`. -/
theorem twistedKernel_eq : twistedKernel f₁ f₂ K M N = tensorObj
    (tensorObj ((pull (pullback.fst f₁ f₂)).obj M) K) ((pull (pullback.snd f₁ f₂)).obj N) :=
  rfl

variable {K M N} in
/-- The twisted kernel has quasi-coherent cohomology if `K`, `M` and `N` have. -/
theorem dqc_twistedKernel (hK : Dqc _ K) (hM : Dqc Y₁ M) (hN : Dqc Y₂ N) :
    Dqc _ (twistedKernel f₁ f₂ K M N) :=
  qcohDerived_smallEtaleDerivedTensor _ _ _
    (qcohDerived_smallEtaleDerivedTensor _ _ _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ _ hM) hK)
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ _ hN)

/-- The projection map `Rf_*E ⊗ N ⟶ Rf_*(E ⊗ Lf^*N)` (Stacks, Tag 08IN), natural in `E`. -/
def projNatPush {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (N : D B S hS Y) :
    push f ⋙ (tensor Y).flip.obj N ⟶ (tensor X).flip.obj ((pull f).obj N) ⋙ push f :=
  (tensorPullPushData B S hS).projMap f N

/-- The transformation `projNatPush f N` at `E` is the map `Rf_*E ⊗ᴸ N ⟶ Rf_*(E ⊗ᴸ Lf^*N)` of the
projection formula. -/
@[simp]
theorem projNatPush_app {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (N : D B S hS Y)
    (E : D B S hS X) : (projNatPush f N).app E = smallEtaleProjectionFormulaMap B S hS f E N :=
  projMap_app_eq f N E

/-- `Lf^*(E ⊗ M) ≅ Lf^*E ⊗ Lf^*M` (Stacks, Tag 07A4), natural in `E`. -/
def pullTensorNatLeft {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (M : D B S hS Y) :
    (tensor Y).flip.obj M ⋙ pull f ≅ pull f ⋙ (tensor X).flip.obj ((pull f).obj M) :=
  (tensorPullPushData B S hS).pullTensorRight f M

/-- The isomorphism `Rp₂_*((p₁^*(E ⊗ M) ⊗ K) ⊗ p₂^*N) ≅ Φ_{K'}(E)`, for the twisted kernel `K'`. -/
def twistedKernelIso :
    ((tensor Y₁).flip.obj M ⋙ pull (pullback.fst f₁ f₂) ⋙ (tensor (pullback f₁ f₂)).flip.obj K) ⋙
        (tensor (pullback f₁ f₂)).flip.obj ((pull (pullback.snd f₁ f₂)).obj N) ⋙
          push (pullback.snd f₁ f₂) ≅
      transformOver f₁ f₂ (twistedKernel f₁ f₂ K M N) :=
  Functor.isoWhiskerRight (pullTensorNatLeft (pullback.fst f₁ f₂) M)
      ((tensor (pullback f₁ f₂)).flip.obj K ⋙
        (tensor (pullback f₁ f₂)).flip.obj ((pull (pullback.snd f₁ f₂)).obj N) ⋙
          push (pullback.snd f₁ f₂)) ≪≫
    Functor.isoWhiskerLeft (pull (pullback.fst f₁ f₂))
      (Functor.isoWhiskerRight (tensorAssoc ((pull (pullback.fst f₁ f₂)).obj M) K)
        ((tensor (pullback f₁ f₂)).flip.obj ((pull (pullback.snd f₁ f₂)).obj N) ⋙
          push (pullback.snd f₁ f₂)) ≪≫
      Functor.isoWhiskerRight (tensorAssoc (tensorObj ((pull (pullback.fst f₁ f₂)).obj M) K)
        ((pull (pullback.snd f₁ f₂)).obj N)) (push (pullback.snd f₁ f₂)))

/-- The comparison `Φ_K(E ⊗ M) ⊗ N ⟶ Φ_{K'}(E)`, for the twisted kernel `K'`: the projection map
for `p₂`, followed by `twistedKernelIso`. -/
def twistedKernelHom :
    (tensor Y₁).flip.obj M ⋙ transformOver f₁ f₂ K ⋙ (tensor Y₂).flip.obj N ⟶
      transformOver f₁ f₂ (twistedKernel f₁ f₂ K M N) :=
  Functor.whiskerLeft ((tensor Y₁).flip.obj M ⋙ pull (pullback.fst f₁ f₂) ⋙
      (tensor (pullback f₁ f₂)).flip.obj K) (projNatPush (pullback.snd f₁ f₂) N) ≫
    (twistedKernelIso f₁ f₂ K M N).hom

variable {K M N}

/-- The comparison `twistedKernelHom` is invertible at complexes with quasi-coherent cohomology:
the projection formula (Stacks, Tag 08IN) for the projection `p₂`, a base change of the proper
morphism `f₁`. -/
theorem isIso_twistedKernelHom_app (hf₁ : IsProperHom f₁) (hK : Dqc _ K) (hM : Dqc Y₁ M)
    (hN : Dqc Y₂ N) {E : D B S hS Y₁} (hE : Dqc Y₁ E) :
    IsIso ((twistedKernelHom f₁ f₂ K M N).app E) := by
  have h : IsIso ((projNatPush (pullback.snd f₁ f₂) N).app
      (tensorObj ((pull (pullback.fst f₁ f₂)).obj (tensorObj E M)) K)) := by
    rw [projNatPush_app]
    exact isIso_smallEtaleProjectionFormulaMap B S hS _ (isQuasiCompact_q₂ hf₁)
      (isQuasiSeparated_q₂ hf₁) _
      (qcohDerived_smallEtaleDerivedTensor _ _ _
        (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ _
          (qcohDerived_smallEtaleDerivedTensor _ _ _ hE hM)) hK) N hN
  exact IsIso.comp_isIso' h (inferInstanceAs (IsIso ((twistedKernelIso f₁ f₂ K M N).hom.app E)))

/-- **The transform of a twisted kernel**: for `f₁` proper and `K`, `M`, `N` with quasi-coherent
cohomology, `Φ_{(p₁^*M ⊗ K) ⊗ p₂^*N}(E) ≅ Φ_K(E ⊗ M) ⊗ N`, naturally in `E ∈ D_qc(Y₁)`. -/
theorem nonempty_transformOver_twistedKernel_iso (hf₁ : IsProperHom f₁) (hK : Dqc _ K)
    (hM : Dqc Y₁ M) (hN : Dqc Y₂ N) :
    Nonempty ((Dqc Y₁).ι ⋙ transformOver f₁ f₂ (twistedKernel f₁ f₂ K M N) ≅
      ((Dqc Y₁).ι ⋙ (tensor Y₁).flip.obj M) ⋙ transformOver f₁ f₂ K ⋙
        (tensor Y₂).flip.obj N) := by
  have (E : (Dqc Y₁).FullSubcategory) :
      IsIso ((Functor.whiskerLeft (Dqc Y₁).ι (twistedKernelHom f₁ f₂ K M N)).app E) :=
    isIso_twistedKernelHom_app f₁ f₂ hf₁ hK hM hN E.property
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (Dqc Y₁).ι (twistedKernelHom f₁ f₂ K M N))
  exact ⟨(asIso (Functor.whiskerLeft (Dqc Y₁).ι (twistedKernelHom f₁ f₂ K M N))).symm⟩

/-- **Twisting a kernel by invertible complexes of the two factors preserves equivalences on
`D^b_coh`**: `f₁` is proper, `Y₁` and `Y₂` are quasi-compact, and `M`, `N` have the tensor inverses
`M'`, `N'`. -/
theorem isEquivalenceOn_transformOver_twistedKernel (hY₁ : IsQuasiCompactSpace B S hS Y₁.1)
    (hY₂ : IsQuasiCompactSpace B S hS Y₂.1) (hf₁ : IsProperHom f₁)
    (hK : Dqc _ K) {M' : D B S hS Y₁} {N' : D B S hS Y₂}
    (eM : tensorObj M M' ≅ structureObj Y₁) (eN : tensorObj N N' ≅ structureObj Y₂)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) :
    IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ (twistedKernel f₁ f₂ K M N)) := by
  have := isEquivalence_tensor eM
  have := isEquivalence_tensor eN
  have eM' : tensorObj M' M ≅ structureObj Y₁ := ((tensorBraiding Y₁).app M').app M ≪≫ eM
  have eN' : tensorObj N' N ≅ structureObj Y₂ := ((tensorBraiding Y₂).app N').app N ≪≫ eN
  have hM := perf_of_tensorObj_iso eM
  have hM' := perf_of_tensorObj_iso eM'
  have hN := perf_of_tensorObj_iso eN
  have hN' := perf_of_tensorObj_iso eN'
  obtain ⟨e⟩ := nonempty_transformOver_twistedKernel_iso f₁ f₂ hf₁ hK
    (Perfectness.perf_le_dqc M hM) (Perfectness.perf_le_dqc N hN)
  have key : IsEquivalenceOn (fun E : (Dqc Y₁).FullSubcategory ↦ DbCoh Y₁ E.obj) (DbCoh Y₂)
      ((Dqc Y₁).ι ⋙ transformOver f₁ f₂ (twistedKernel f₁ f₂ K M N)) :=
    Openness.isEquivalenceOn_conj ((Dqc Y₁).ι ⋙ (tensor Y₁).flip.obj M) ((tensor Y₂).flip.obj N) e
      (fun E hE ↦ dbCoh_tensorObj_perf hY₁ hM hE)
      (fun E hE ↦ ⟨⟨tensorObj E M',
          (dbCoh_iff.1 (dbCoh_tensorObj_perf hY₁ hM' hE)).1.2⟩,
        dbCoh_tensorObj_perf hY₁ hM' hE, ⟨((tensorCompIsoId eM').app E).symm⟩⟩)
      (fun E hE ↦ dbCoh_tensorObj_perf hY₂ hN hE)
      (fun E hE ↦ ⟨tensorObj E N', dbCoh_tensorObj_perf hY₂ hN' hE,
        ⟨((tensorCompIsoId eN').app E).symm⟩⟩) h
  rw [isEquivalenceOn_iff, fullyFaithfulOn_iff] at key ⊢
  have hq {E : D B S hS Y₁} (hE : DbCoh Y₁ E) : Dqc Y₁ E := (dbCoh_iff.1 hE).1.2
  refine ⟨⟨fun E hE ↦ key.1.1 ⟨E, hq hE⟩ hE, fun E F hE hF ↦ ?_⟩, fun F hF ↦ ?_⟩
  · exact (key.1.2 ⟨E, hq hE⟩ ⟨F, hq hF⟩ hE hF).comp
      ((Dqc Y₁).fullyFaithfulι.homEquiv (X := ⟨E, hq hE⟩) (Y := ⟨F, hq hF⟩)).symm.bijective
  · obtain ⟨E, hE, i⟩ := key.2 F hF
    exact ⟨E.obj, hE, i⟩

end Twist

end DCAG.IntegralTransform
