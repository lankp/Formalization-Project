/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CohomologyZero
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NoetherianOfFiniteTypeOverIntegers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheafEndomorphisms
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Preliminaries.DerivedCategories.Modules.HomDualizing
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RightAdjointBoundedCoherent
public import TopicsForDerivedCategoriesInGeometry.Duality.ProperShriek
public import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctorIso
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# Serre duality for proper algebraic spaces over a field

Let `f : X ⟶ Spec k` be a proper morphism from an algebraic space to the spectrum of a field.  For
$K \in D_{qc}(X)$ the morphisms $K \to f^!\mathcal{O}_{\operatorname{Spec}(k)}$ are the linear forms
on $H^0(X, K) = \operatorname{Hom}(\mathcal{O}_X, K)$.  The proof uses $f^! \cong f^\times$, the
adjunction $\mathbf{R}f_* \dashv f^\times$ and the equivalence
$D_{qc}(\operatorname{Spec}(k)) \cong D(k)$.

## Main results

* `DCAG.Duality.isHomDualizing_structureObj_yonedaSpace`: the structure sheaf of an
  affine scheme with semisimple ring of functions is dualizing for every object of $D_{qc}$.
* `DCAG.Duality.isHomDualizing_structureObj_fieldSpace`: the same for `Spec k`.
* `DCAG.Duality.exists_dual_bijective_upperShriek_fieldSpace`: Serre duality, in terms
  of $\operatorname{Hom}(\mathcal{O}_X, K)$.
* `DCAG.Duality.exists_linearEquiv_dual_cohomologyZero`: Serre duality, in terms of
  $H^0(X_{\textrm{et}}, K)$.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 2.5.
* [GL26, Lemma 2.22]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

namespace DCAG.Duality

open DCAG.IntegralTransform
open DCAG.BaseChange
open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `U` be an affine scheme whose ring of functions is semisimple, for example the spectrum of a
field.  Then $\mathcal{O}_U$ is dualizing for every object of $D_{qc}(U)$. -/
theorem isHomDualizing_structureObj_yonedaSpace (U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsSemisimpleRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)]
    {K : D B S hS (Space.yonedaSpace B S hS U)} (hK : Dqc _ K) :
    IsHomDualizing (IntegralTransform.structureObj (Space.yonedaSpace B S hS U)) K := by
  let F := representedAffineDerivedAssociated B S hS U
  have := (representedAffineDerivedAssociatedFullyFaithful B S hS U).full
  have := (representedAffineDerivedAssociatedFullyFaithful B S hS U).faithful
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U K hK
  have := Module.injective_of_isSemisimpleRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  have := Module.injective_object_of_injective_module Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
    Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
  exact ((isHomDualizing_singleFunctor _ ((representedAffineDerivedSections B S hS U).obj K)).map
    F).of_iso (representedAffineDerivedAssociatedSingleUnitIso B S hS U 0)
      (asIso ((representedAffineDerivedAdjunction B S hS U).counit.app K))

variable {X Y : AlgebraicSpaces B S hS}

/-- The unit $\mathcal{O}_Y \to \mathbf{R}f_*\mathcal{O}_X$ induces bijections
$\operatorname{Hom}(\mathcal{O}_X, K) \to \operatorname{Hom}(\mathcal{O}_Y, \mathbf{R}f_*K)$. -/
theorem bijective_homEquiv_pullUnitIso_comp_push_map (f : X ⟶ Y) (K : D B S hS X) :
    Function.Bijective fun s : IntegralTransform.structureObj X ⟶ K ↦
      (pullPushAdj f).homEquiv _ _ (smallEtaleDerivedPullbackUnitIso B S hS f).hom ≫
        (push f).map s := by
  refine (congrArg Function.Bijective (funext fun s ↦ ?_)).mpr
    ((smallEtaleDerivedPullbackUnitIso B S hS f).symm.homFromEquiv.trans
      ((pullPushAdj f).homEquiv (IntegralTransform.structureObj Y) K)).bijective
  exact ((pullPushAdj f).homEquiv_naturality_right _ _).symm

/-- The counit $\varepsilon \colon \mathbf{R}f_*f^\times\mathcal{O}_Y \to \mathcal{O}_Y$ induces
bijections $\operatorname{Hom}(K, f^\times\mathcal{O}_Y) \to
\operatorname{Hom}(\mathbf{R}f_*K, \mathcal{O}_Y)$ for $K \in D_{qc}(X)$. -/
theorem bijective_push_map_comp_upperTimesAdj_counit (f : X ⟶ Y) (hf : IsQcqsHom f)
    {K : D B S hS X} (hK : Dqc X K) :
    Function.Bijective fun g : K ⟶ upperTimesStructure f hf ↦
      (push f).map g ≫ ((upperTimesAdj f hf).counit.app (structureQcObj Y)).hom := by
  let K' : (Dqc X).FullSubcategory := ⟨K, hK⟩
  let e : (K ⟶ upperTimesStructure f hf) ≃ ((push f).obj K ⟶ IntegralTransform.structureObj Y) :=
    ((Dqc X).fullyFaithfulι.homEquiv (X := K')
      (Y := (upperTimes f hf).obj (structureQcObj Y))).symm.trans
    (((upperTimesAdj f hf).homEquiv K' (structureQcObj Y)).symm.trans
      (Dqc Y).fullyFaithfulι.homEquiv)
  have he : (fun g ↦ (push f).map g ≫
      ((upperTimesAdj f hf).counit.app (structureQcObj Y)).hom) = e :=
    funext fun g ↦ congrArg (fun h ↦ h.hom)
      ((upperTimesAdj f hf).homEquiv_counit (X := K') (g := ObjectProperty.homMk g)).symm
  exact he ▸ e.bijective

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}

/-- A proper morphism `f : X ⟶ Spec k` from an algebraic space to the spectrum of a field is a
1-morphism of `(Sp/S)_{Noeth,sep,fp}`. -/
theorem isNoethSepFpHom_of_isProperHom_fieldSpace {f : X ⟶ AlgebraicSpace.fieldSpace hS hk σ}
    (hf : IsProperHom f) : IsNoethSepFpHom f :=
  have hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  isNoethSepFpHom_of_isProperHom
    (isNoetherian_of_isFiniteType_of_isQuasiSeparated B.contains_terminal X.2
      (AlgebraicSpace.fieldSpace hS hk σ).2 f.hom hf.2.1
        (isQuasiSeparated_of_isSeparated B S hS hf.1) hk') hk' hf

/-- The structure sheaf of the spectrum of a field `k` is dualizing for every object of
$D_{qc}(\operatorname{Spec}(k))$. -/
theorem isHomDualizing_structureObj_fieldSpace {K : D B S hS (AlgebraicSpace.fieldSpace hS hk σ)}
    (hK : Dqc _ K) :
    IsHomDualizing (IntegralTransform.structureObj (AlgebraicSpace.fieldSpace hS hk σ)) K := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ)) :=
    inferInstanceAs (IsAffine (Spec (.of k)))
  have : IsSemisimpleRing Γ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ),
    ⊤) :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.isSemisimpleRing
  exact isHomDualizing_structureObj_yonedaSpace _ hK

/-- **Serre duality**, in terms of the morphisms out of $\mathcal{O}_X$.  Let
`f : X ⟶ Spec k` be a proper morphism from an algebraic space to the spectrum of a field.  There is
a linear form `t` on
$\operatorname{Hom}(\mathcal{O}_X, f^!\mathcal{O}_{\operatorname{Spec}(k)})$ such that for all
$K \in D_{qc}(X)$ the map which sends $g \colon K \to f^!\mathcal{O}_{\operatorname{Spec}(k)}$ to
$s \mapsto t(g \circ s)$ is a bijection onto the dual of
$\operatorname{Hom}(\mathcal{O}_X, K) = H^0(X_{\textrm{et}}, K)$. -/
theorem exists_dual_bijective_upperShriek_fieldSpace {f : X ⟶ AlgebraicSpace.fieldSpace hS hk σ}
    (hf : IsProperHom f) (c : Compactification f) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    let ω :=
      ((upperShriek c hk'.1 hk'.2.1).obj (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj
    letI := modulesLinearOver (X := X) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
    ∃ t : Module.Dual k (IntegralTransform.structureObj X ⟶ ω), ∀ K : D B S hS X, Dqc X K →
      Function.Bijective fun g : K ⟶ ω ↦
        (t ∘ₗ Linear.rightComp k _ g : Module.Dual k (IntegralTransform.structureObj X ⟶ K)) := by
  intro hk' ω
  let Z := AlgebraicSpace.fieldSpace hS hk σ
  let _ := modulesLinearOver (X := X) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
  let h : Z ⟶ schemeSpace (AlgebraicSpace.fieldObject hS hk σ) := 𝟙 Z
  have : IsIso h := IsIso.id Z
  let _ := modulesLinearOver k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) h
  have := linear_push k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f h (Category.comp_id f)
  have : (push f).Additive := additive_push f
  have hfp := isNoethSepFpHom_of_isProperHom_fieldSpace hf
  obtain ⟨e⟩ := nonempty_upperTimes_iso_upperShriek_of_isProperHom hfp hf c
  let i : ω ≅ upperTimesStructure f hfp.isQcqsHom :=
    ((Dqc X).ι.mapIso (e.app (structureQcObj Z))).symm
  obtain ⟨t, ht⟩ := exists_dual_bijective_of_isHomDualizing (k := k) (push f)
    (bijective_toSpanSingleton_id_structureObj k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) h)
    ((pullPushAdj f).homEquiv _ _ (smallEtaleDerivedPullbackUnitIso B S hS f).hom)
    ((push f).map i.hom ≫
      ((upperTimesAdj f hfp.isQcqsHom).counit.app (structureQcObj Z)).hom)
  refine ⟨t, fun K hK ↦ ht K (bijective_homEquiv_pullUnitIso_comp_push_map f K) ?_ ?_⟩
  · refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mpr
      ((bijective_push_map_comp_upperTimesAdj_counit f hfp.isQcqsHom hK).comp
        i.homToEquiv.bijective)
    exact ((congrArg (· ≫ _) ((push f).map_comp g i.hom)).trans (Category.assoc _ _ _)).symm
  · exact isHomDualizing_structureObj_fieldSpace
      ((pushQc f hfp.isQcqsHom.qc hfp.isQcqsHom.qs).obj ⟨K, hK⟩).property

/-- **Lemma 2.5** (`lem:serre_duality`), Serre duality.  Let `f : X ⟶ Spec k` be a proper morphism
from an algebraic space to the spectrum of a field.  For $K \in D_{qc}(X)$ there is a `k`-linear
isomorphism from $\operatorname{Hom}(K, f^!\mathcal{O}_{\operatorname{Spec}(k)})$ to the dual of
$H^0(X_{\textrm{et}}, K)$, natural in `K`.

Source statement: For every $K\in D_{\operatorname{qc}}(X)$, there exists a natural isomorphism
$\operatorname{Hom}_X(K,f^!\mathcal{O}_{\operatorname{Spec}(k)})
\cong\operatorname{Hom}_k(H^0(X_{\textrm{et}},K),k)$. -/
@[paper Lan26k "lem:serre_duality"]
theorem exists_linearEquiv_dual_cohomologyZero {f : X ⟶ AlgebraicSpace.fieldSpace hS hk σ}
    (hf : IsProperHom f) (c : Compactification f) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    let ω :=
      ((upperShriek c hk'.1 hk'.2.1).obj (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj
    let H := cohomologyZero k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
    letI := modulesLinearOver (X := X) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
    ∃ e : ∀ K : (Dqc X).FullSubcategory, (K.obj ⟶ ω) ≃ₗ[k] Module.Dual k (H.obj K.obj),
      ∀ {K K' : (Dqc X).FullSubcategory} (a : K' ⟶ K) (g : K.obj ⟶ ω) (x : H.obj K'.obj),
        e K' (a.hom ≫ g) x = e K g ((H.map a.hom).hom x) := by
  intro hk' ω H
  let _ := modulesLinearOver (X := X) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
  obtain ⟨t, ht⟩ := exists_dual_bijective_upperShriek_fieldSpace hf c
  let φ (K : (Dqc X).FullSubcategory) :
      (K.obj ⟶ ω) →ₗ[k] Module.Dual k (IntegralTransform.structureObj X ⟶ K.obj) :=
    { toFun g := t ∘ₗ Linear.rightComp k _ g
      map_add' g g' := LinearMap.ext fun s ↦ by simp
      map_smul' r g := LinearMap.ext fun s ↦ by simp }
  let η (K : (Dqc X).FullSubcategory) :
      H.obj K.obj ≃ₗ[k] (IntegralTransform.structureObj X ⟶ K.obj) :=
    cohomologyZeroEquiv k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f K.obj
  refine ⟨fun K ↦ (LinearEquiv.ofBijective (φ K) (ht K.obj K.property)).trans (η K).dualMap,
    fun {K K'} a g x ↦ ?_⟩
  change t (η K' x ≫ a.hom ≫ g) = t (η K ((H.map a.hom).hom x) ≫ g)
  rw [← Category.assoc]
  exact congrArg (fun s ↦ t (s ≫ g))
    (cohomologyZeroEquiv_map k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f a.hom x).symm

end DCAG.Duality
