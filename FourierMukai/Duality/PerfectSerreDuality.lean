/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Coherent.Permanence
public import FourierMukai.AlgebraicSpace.DerivedCategory.Basic
public import FourierMukai.Duality.ProperOverField
public import FourierMukai.Duality.SerreFunctorHom
public import FourierMukai.ForMathlib.CategoryTheory.Linear.SerreTrace
public import FourierMukai.Reflexivity.RelativeDualizingBounded
public import FourierMukai.SingularityCategory.Defs
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import StacksFrontier.AlgebraicGeometry.Spaces.FlatOverFieldTarget
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedTensorClosed
public import StacksFrontier.RingTheory.LocalCohomology.ArtinianOverLocalRing

/-!
# Serre duality for perfect complexes, and equivalences

Let `f : X ⟶ Spec k` be a proper morphism from an algebraic space to the spectrum of a field and
$\omega = f^!\mathcal{O}_{\operatorname{Spec}(k)}$.  For `P` perfect and
$Q \in D^b_{\operatorname{coh}}(X)$, $\operatorname{Hom}(Q, P \otimes^{\mathbf{L}} \omega)$ is the
dual of $\operatorname{Hom}(P, Q)$, naturally in both.  Hence a `k`-linear equivalence `F` between
the bounded coherent derived categories of two such spaces, if it preserves perfect complexes,
satisfies $F(P \otimes^{\mathbf{L}} \omega_1) \cong F(P) \otimes^{\mathbf{L}} \omega_2$.

## Main definitions

* `FourierMukai.Duality.perfTensor`: the functor $P \mapsto P \otimes^{\mathbf{L}} \omega$.

## Main results

* `FourierMukai.Duality.exists_isSerreTrace_upperShriek`: Serre duality for perfect complexes.
* `FourierMukai.Duality.nonempty_perfTensor_comp_iso`: equivalences commute with the functors
  `perfTensor`.
* `FourierMukai.Duality.nonempty_obj_tensorObj_upperShriek_iso`: the same for one complex.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 2.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 001P, 08J9, 08JJ.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

namespace FourierMukai.Duality

open FourierMukai.IntegralTransform
open FourierMukai.AlgebraicSpace
open FourierMukai.SingularityCategory (perfDbCoh)

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y₁ Y₂ : AlgebraicSpaces B S hS}

/-- $- \otimes^{\mathbf{L}} Q$ is additive, as a functor with a right adjoint. -/
theorem additive_tensor_flip_obj (Q : D B S hS X) : ((tensor X).flip.obj Q).Additive := by
  have := (tensorSheafHomAdj Q).leftAdjoint_preservesColimits
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts ((tensor X).flip.obj Q)
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- $\mathbf{R}\mathcal{H}om(P, Q)$ is in $D_{qc}(X)$ for `P` perfect and $Q \in D_{qc}(X)$: it is
$Q \otimes^{\mathbf{L}} P^\vee$ (Stacks 08JJ). -/
theorem Dqc_sheafHomObj_of_perf {P Q : D B S hS X} (hP : Perf X P) (hQ : Dqc X Q) :
    Dqc X (sheafHomObj P Q) :=
  fun i ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso ((sheafHomIsoTensorDualRight P hP).app Q)).symm
    (qcohDerived_smallEtaleDerivedTensor X _ _ hQ
      (qcohDerived_of_isPerfect_derivedCategoryB X _ (perf_dual hP)) i)

/-- `homEquivSheafHomTensor` is natural in the perfect object `P`. -/
theorem homEquivSheafHomTensor_map {P P' : D B S hS X} (hP : Perf X P) (hP' : Perf X P')
    (p : P ⟶ P') (Q M : D B S hS X) (g : sheafHomObj P Q ⟶ M) :
    homEquivSheafHomTensor P' Q M hP' (((AlgebraicSpace.sheafHom X).map p.op).app Q ≫ g) =
      homEquivSheafHomTensor P Q M hP g ≫ ((tensor X).map p).app M := by
  refine (homEquivSheafHom _ _).injective ?_
  rw [homEquivSheafHom_comp, homEquivSheafHomTensor_apply, homEquivSheafHomTensor_apply,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, homEquivSheafHom_precomp, Category.assoc,
    Category.assoc, sheafHomSheafHomIsoApp_hom_naturality_left hP hP' p]

section Linear

variable (k : Type u) [CommRing k] {Z : BigFppfOver B S hS}
  (p : (BigFppfOver.toScheme B S hS).obj Z ⟶ Spec (.of k)) (h : X ⟶ schemeSpace Z)

/-- `homEquivSheafHom` as a `k`-linear isomorphism. -/
def homLinearEquivSheafHom (Q M : D B S hS X) :
    letI := modulesLinearOver k p h
    (Q ⟶ M) ≃ₗ[k] (IntegralTransform.structureObj X ⟶ sheafHomObj Q M) :=
  letI := modulesLinearOver k p h
  have : ((tensor X).flip.obj Q).Linear k := linear_tensor_flip_obj k p h Q
  have : ((AlgebraicSpace.sheafHom X).obj (op Q)).Linear k :=
    Stacks.LocalCohomology.rightAdjoint_linear (tensorSheafHomAdj Q)
  have : ((tensor X).flip.obj Q).Additive := additive_tensor_flip_obj Q
  have : ((AlgebraicSpace.sheafHom X).obj (op Q)).Additive :=
    (tensorSheafHomAdj Q).right_adjoint_additive
  { homEquivSheafHom Q M with
    map_add' a b := by
      have key (m : Q ⟶ M) : homEquivSheafHom Q M m =
          homEquivSheafHom Q Q (𝟙 Q) ≫ ((AlgebraicSpace.sheafHom X).obj (op Q)).map m := by
        rw [← homEquivSheafHom_comp, Category.id_comp]
      change homEquivSheafHom Q M (a + b) = homEquivSheafHom Q M a + homEquivSheafHom Q M b
      rw [key, key a, key b, Functor.map_add, Preadditive.comp_add]
    map_smul' r a := by
      have key (m : Q ⟶ M) : homEquivSheafHom Q M m =
          homEquivSheafHom Q Q (𝟙 Q) ≫ ((AlgebraicSpace.sheafHom X).obj (op Q)).map m := by
        rw [← homEquivSheafHom_comp, Category.id_comp]
      change homEquivSheafHom Q M (r • a) = r • homEquivSheafHom Q M a
      rw [key, key a, Functor.map_smul, Linear.comp_smul] }

/-- `homEquivSheafHomTensor` as a `k`-linear isomorphism. -/
def homLinearEquivSheafHomTensor (P Q M : D B S hS X) (hP : Perf X P) :
    letI := modulesLinearOver k p h
    (sheafHomObj P Q ⟶ M) ≃ₗ[k] (Q ⟶ tensorObj P M) :=
  letI := modulesLinearOver k p h
  (homLinearEquivSheafHom k p h _ _).trans
    ((Linear.homCongr k (Iso.refl _) (sheafHomSheafHomIsoApp P Q M hP)).trans
      (homLinearEquivSheafHom k p h _ _).symm)

/-- For `P` perfect, the `k`-linear isomorphism `homLinearEquivSheafHomTensor` has the same values
as the bijection `Hom(R𝓗om(P, Q), M) ≃ Hom(Q, P ⊗^L M)` of `homEquivSheafHomTensor`. -/
theorem homLinearEquivSheafHomTensor_apply (P Q M : D B S hS X) (hP : Perf X P)
    (g : sheafHomObj P Q ⟶ M) :
    homLinearEquivSheafHomTensor k p h P Q M hP g = homEquivSheafHomTensor P Q M hP g := by
  rw [homEquivSheafHomTensor_apply]
  exact congrArg (fun a ↦ (homEquivSheafHom _ _).symm (a ≫ (sheafHomSheafHomIsoApp P Q M hP).hom))
    (Category.id_comp (homEquivSheafHom (sheafHomObj P Q) M g))

/-- The value of the inverse of `homLinearEquivSheafHomTensor` at a morphism. -/
theorem homLinearEquivSheafHomTensor_symm_apply (P Q M : D B S hS X) (hP : Perf X P)
    (g : Q ⟶ tensorObj P M) :
    (homLinearEquivSheafHomTensor k p h P Q M hP).symm g =
      (homEquivSheafHomTensor P Q M hP).symm g :=
  letI := modulesLinearOver k p h
  (LinearEquiv.symm_apply_eq _).2 ((homLinearEquivSheafHomTensor_apply k p h P Q M hP _).trans
    (Equiv.apply_symm_apply _ _)).symm

end Linear

/-- The functor $P \mapsto P \otimes^{\mathbf{L}} \omega$ from perfect complexes to
$D^b_{\operatorname{coh}}(X)$, for $\omega \in D^b_{\operatorname{coh}}(X)$ and `X`
quasi-compact. -/
def perfTensor (hX : IsQuasiCompactSpace B S hS X.1) {ω : D B S hS X} (hω : DbCoh X ω) :
    (perfDbCoh X).FullSubcategory ⥤ (DbCoh X).FullSubcategory :=
  (DbCoh X).lift ((perfDbCoh X).ι ⋙ (DbCoh X).ι ⋙ (tensor X).flip.obj ω)
    fun P ↦ dbCoh_tensorObj_of_perf hX P.property hω

/-- Let `X` be quasi-compact, $\omega \in D^b_{\operatorname{coh}}(X)$, and let `P` be a perfect
complex in $D^b_{\operatorname{coh}}(X)$. The object of `D(𝒪_X)` underlying the value of the functor
$- \otimes^{\mathbf{L}} \omega$ at `P` is $P \otimes^{\mathbf{L}} \omega$. -/
@[simp]
theorem perfTensor_obj_obj (hX : IsQuasiCompactSpace B S hS X.1) {ω : D B S hS X}
    (hω : DbCoh X ω) (P : (perfDbCoh X).FullSubcategory) :
    ((perfTensor hX hω).obj P).obj = tensorObj P.obj.obj ω := rfl

section Trace

variable {k : Type u} [CommRing k] {Z : BigFppfOver B S hS}
  {p : (BigFppfOver.toScheme B S hS).obj Z ⟶ Spec (.of k)} {h : X ⟶ schemeSpace Z}
  {P Q ω : D B S hS X} (hP : Perf X P)

/-- The linear form $g \mapsto t(\mathrm{coev}_P \circ g')$ on $\operatorname{Hom}(P, P
\otimes^{\mathbf{L}} \omega)$, for `P` perfect and a linear form `t` on
$\operatorname{Hom}(\mathcal{O}_X, \omega)$. -/
def perfTrace (p : (BigFppfOver.toScheme B S hS).obj Z ⟶ Spec (.of k)) (h : X ⟶ schemeSpace Z)
    (hP : Perf X P) :
    letI := modulesLinearOver k p h
    Module.Dual k (IntegralTransform.structureObj X ⟶ ω) → Module.Dual k (P ⟶ tensorObj P ω) :=
  letI := modulesLinearOver k p h
  fun t ↦ t ∘ₗ Linear.leftComp k ω (homEquivSheafHom P P (𝟙 _)) ∘ₗ
    (homLinearEquivSheafHomTensor k p h P P ω hP).symm.toLinearMap

/-- The value of `perfTrace` at a morphism. -/
theorem perfTrace_apply :
    letI := modulesLinearOver k p h
    ∀ (t : Module.Dual k (IntegralTransform.structureObj X ⟶ ω)) (g : P ⟶ tensorObj P ω),
      perfTrace p h hP t g =
        t (homEquivSheafHom P P (𝟙 _) ≫ (homEquivSheafHomTensor P P ω hP).symm g) :=
  fun t g ↦ congrArg (fun a ↦ t (homEquivSheafHom P P (𝟙 _) ≫ a))
    (homLinearEquivSheafHomTensor_symm_apply k p h P P ω hP g)

/-- The value of `perfTrace` at a composite `P ⟶ Q ⟶ P ⊗ ω`. -/
theorem perfTrace_comp :
    letI := modulesLinearOver k p h
    ∀ (t : Module.Dual k (IntegralTransform.structureObj X ⟶ ω)) (s : P ⟶ Q)
      (g : Q ⟶ tensorObj P ω),
      perfTrace p h hP t (s ≫ g) =
        t (homEquivSheafHom P Q s ≫ (homEquivSheafHomTensor P Q ω hP).symm g) := by
  intro t s g
  have hs : homEquivSheafHom P P (𝟙 _) ≫ ((AlgebraicSpace.sheafHom X).obj (op P)).map s =
      homEquivSheafHom P Q s := by
    rw [← homEquivSheafHom_comp, Category.id_comp]
  have h₁ : (homEquivSheafHomTensor P P ω hP).symm (s ≫ g) =
      ((AlgebraicSpace.sheafHom X).obj (op P)).map s ≫
        (homEquivSheafHomTensor P Q ω hP).symm g := by
    rw [Equiv.symm_apply_eq]
    exact ((homEquivSheafHomTensor_precomp _ _ _ _ _).trans
      (congrArg (s ≫ ·) (Equiv.apply_symm_apply _ _))).symm
  rw [perfTrace_apply, h₁, ← Category.assoc, hs]

/-- `perfTrace` is natural in the perfect complex. -/
theorem perfTrace_comp_tensor_map {P' : D B S hS X} (hP' : Perf X P') :
    letI := modulesLinearOver k p h
    ∀ (t : Module.Dual k (IntegralTransform.structureObj X ⟶ ω)) (q : P ⟶ P')
      (g : P' ⟶ tensorObj P ω),
      perfTrace p h hP' t (g ≫ ((tensor X).map q).app ω) = perfTrace p h hP t (q ≫ g) := by
  intro t q g
  have h₁ : (homEquivSheafHomTensor P' P' ω hP').symm (g ≫ ((tensor X).map q).app ω) =
      ((AlgebraicSpace.sheafHom X).map q.op).app P' ≫
        (homEquivSheafHomTensor P P' ω hP).symm g := by
    rw [Equiv.symm_apply_eq]
    exact ((homEquivSheafHomTensor_map hP hP' _ _ _ _).trans
      (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _))).symm
  rw [perfTrace_apply, perfTrace_comp, h₁, ← Category.assoc, ← homEquivSheafHom_precomp,
    Category.comp_id]

/-- If `t` identifies $\operatorname{Hom}(K, \omega)$ with the dual of
$\operatorname{Hom}(\mathcal{O}_X, K)$ for all $K \in D_{qc}(X)$, then `perfTrace` identifies
$\operatorname{Hom}(Q, P \otimes^{\mathbf{L}} \omega)$ with the dual of
$\operatorname{Hom}(P, Q)$ for $Q \in D_{qc}(X)$. -/
theorem bijective_perfTrace_comp (hQ : Dqc X Q) :
    letI := modulesLinearOver k p h
    ∀ t : Module.Dual k (IntegralTransform.structureObj X ⟶ ω), (∀ K : D B S hS X, Dqc X K →
      Function.Bijective fun g : K ⟶ ω ↦
        (t ∘ₗ Linear.rightComp k _ g : Module.Dual k (IntegralTransform.structureObj X ⟶ K))) →
    Function.Bijective fun g : Q ⟶ tensorObj P ω ↦
      (perfTrace p h hP t ∘ₗ Linear.rightComp k _ g : Module.Dual k (P ⟶ Q)) := by
  let _ := modulesLinearOver k p h
  intro t ht
  refine (congrArg Function.Bijective (funext fun g ↦ LinearMap.ext fun s ↦ ?_)).mpr
    ((homLinearEquivSheafHom k p h P Q).dualMap.bijective.comp
      ((ht _ (Dqc_sheafHomObj_of_perf hP hQ)).comp
        (homEquivSheafHomTensor P Q ω hP).symm.bijective))
  exact perfTrace_comp hP t s g

/-- Let `ω` be a complex on `X` with a linear form `t` on
$\operatorname{Hom}(\mathcal{O}_X, \omega)$ which identifies $\operatorname{Hom}(K, \omega)$ with
the dual of $\operatorname{Hom}(\mathcal{O}_X, K)$ for all $K \in D_{qc}(X)$.  Then the functor
$P \mapsto P \otimes^{\mathbf{L}} \omega$ on perfect complexes has a Serre trace. -/
theorem exists_isSerreTrace_perfTensor (hX : IsQuasiCompactSpace B S hS X.1) {ω : D B S hS X}
    (hω : DbCoh X ω) :
    letI := modulesLinearOver k p h
    ∀ t : Module.Dual k (IntegralTransform.structureObj X ⟶ ω), (∀ K : D B S hS X, Dqc X K →
      Function.Bijective fun g : K ⟶ ω ↦
        (t ∘ₗ Linear.rightComp k _ g : Module.Dual k (IntegralTransform.structureObj X ⟶ K))) →
    ∃ τ : ∀ P : (perfDbCoh X).FullSubcategory,
      Module.Dual k (P.obj ⟶ (perfTensor hX hω).obj P), IsSerreTrace (perfTensor hX hω) τ := by
  let _ := modulesLinearOver k p h
  intro t ht
  refine ⟨fun P ↦ perfTrace p h P.property t ∘ₗ (DbCoh X).ι.mapLinearMap k,
    fun P Q ↦ ?_, fun {P P'} q g ↦
      perfTrace_comp_tensor_map P.property P'.property t q.hom.hom g.hom⟩
  exact ((LinearEquiv.ofBijective ((DbCoh X).ι.mapLinearMap k)
    ((DbCoh X).fullyFaithfulι.map_bijective P.obj Q)).dualMap.bijective.comp
      (bijective_perfTrace_comp P.property (dbCoh_iff.1 Q.property).1.2 t ht)).comp
        ((DbCoh X).fullyFaithfulι.map_bijective _ _)

end Trace

section Field

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {f₁ : Y₁ ⟶ AlgebraicSpace.fieldSpace hS hk σ} {f₂ : Y₂ ⟶ AlgebraicSpace.fieldSpace hS hk σ}

/-- For `f : X ⟶ Spec k` proper, $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is in
$D^b_{\operatorname{coh}}(X)$ ([GL26, Example 8.4]). -/
theorem dbCoh_upperShriek_fieldSpace {f : X ⟶ AlgebraicSpace.fieldSpace hS hk σ}
    (hf : IsProperHom f)
    (c : Compactification f) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    IsNoetherianSpace X ∧
      DbCoh X ((upperShriek c hk'.1 hk'.2.1).obj
        (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj := by
  intro hk'
  have hX : IsNoetherianSpace X :=
    isNoetherian_of_isFiniteType_of_isQuasiSeparated B.contains_terminal X.2
      (AlgebraicSpace.fieldSpace hS hk σ).2 f.hom hf.2.1
        (isQuasiSeparated_of_isSeparated B S hS hf.1) hk'
  exact ⟨hX, Reflexivity.dbCoh_upperShriek_structureQcObj_of_isFlatHom hX hk' hf
    (isFlat_to_field B S hS X.2 (Iso.refl _) f.hom) c⟩

/-- **Serre duality for perfect complexes.**  Let `f : X ⟶ Spec k` be proper and
$\omega = f^!\mathcal{O}_{\operatorname{Spec}(k)}$.  Then
$\operatorname{Hom}(Q, P \otimes^{\mathbf{L}} \omega)$ is the dual of $\operatorname{Hom}(P, Q)$ for
$P \in \operatorname{Perf}(X)$ and $Q \in D^b_{\operatorname{coh}}(X)$, naturally in `P` and `Q`. -/
theorem exists_isSerreTrace_upperShriek {f : X ⟶ AlgebraicSpace.fieldSpace hS hk σ}
    (hf : IsProperHom f)
    (c : Compactification f) :
    let h := dbCoh_upperShriek_fieldSpace hf c
    letI := modulesLinearOver (X := X) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
    ∃ τ : ∀ P : (perfDbCoh X).FullSubcategory,
      Module.Dual k (P.obj ⟶ (perfTensor h.1.1 h.2).obj P),
        IsSerreTrace (perfTensor h.1.1 h.2) τ := by
  intro h
  obtain ⟨t, ht⟩ := exists_dual_bijective_upperShriek_fieldSpace hf c
  exact exists_isSerreTrace_perfTensor (Z := AlgebraicSpace.fieldObject hS hk σ) (p := 𝟙 _)
    (h := f) h.1.1 h.2 t ht

/-- **Lemma 2.8** (`lem:transport_duality`).  Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be
proper morphisms of algebraic spaces with `k` a field and `F` a `k`-linear equivalence
$D^b_{\operatorname{coh}}(Y_1) \to D^b_{\operatorname{coh}}(Y_2)$ which preserves perfect complexes.
Then $F(P \otimes^{\mathbf{L}} f_1^!\mathcal{O}_{\operatorname{Spec}(k)}) \cong
F(P) \otimes^{\mathbf{L}} f_2^!\mathcal{O}_{\operatorname{Spec}(k)}$, naturally in the perfect
complex `P`.

Source statement: Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Consider a $k$-linear exact equivalence
$F\colon D^b_{\operatorname{coh}}(Y_1)\to D^b_{\operatorname{coh}}(Y_2)$ which preserves perfect
complexes. Then for every $P\in\operatorname{Perf}(Y_1)$ there exists a natural isomorphism,
$F(P\otimes^{\mathbf{L}}f_1^!\mathcal{O}_{\operatorname{Spec}(k)})
\cong F(P)\otimes^{\mathbf{L}}f_2^!\mathcal{O}_{\operatorname{Spec}(k)}$.

The exactness of `F` is not needed. -/
@[paper Lan26k "lem:transport_duality"]
theorem nonempty_perfTensor_comp_iso (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (c₁ : Compactification f₁) (c₂ : Compactification f₂)
    (F : (DbCoh Y₁).FullSubcategory ⥤ (DbCoh Y₂).FullSubcategory) [F.IsEquivalence] [F.Additive]
    (hF : letI := modulesLinearOver (X := Y₁) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f₁
      letI := modulesLinearOver (X := Y₂) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f₂
      F.Linear k)
    (hperf : ∀ P : (DbCoh Y₁).FullSubcategory, Perf Y₁ P.obj → Perf Y₂ (F.obj P).obj) :
    let h₁ := dbCoh_upperShriek_fieldSpace hf₁ c₁
    let h₂ := dbCoh_upperShriek_fieldSpace hf₂ c₂
    Nonempty (perfTensor h₁.1.1 h₁.2 ⋙ F ≅
      (perfDbCoh Y₂).lift ((perfDbCoh Y₁).ι ⋙ F) (fun P ↦ hperf _ P.property) ⋙
        perfTensor h₂.1.1 h₂.2) := by
  let _ := modulesLinearOver (X := Y₁) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f₁
  let _ := modulesLinearOver (X := Y₂) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f₂
  have : F.Linear k := hF
  obtain ⟨τ₁, a⟩ := exists_isSerreTrace_upperShriek hf₁ c₁
  obtain ⟨τ₂, b⟩ := exists_isSerreTrace_upperShriek hf₂ c₂
  exact ⟨a.compareIso b (F := F) hperf⟩

/-- **Lemma 2.8** (`lem:transport_duality`) for one perfect complex `P`. -/
theorem nonempty_obj_tensorObj_upperShriek_iso (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (c₁ : Compactification f₁) (c₂ : Compactification f₂)
    (F : (DbCoh Y₁).FullSubcategory ⥤ (DbCoh Y₂).FullSubcategory) [F.IsEquivalence] [F.Additive]
    (hF : letI := modulesLinearOver (X := Y₁) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f₁
      letI := modulesLinearOver (X := Y₂) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f₂
      F.Linear k)
    (hperf : ∀ P : (DbCoh Y₁).FullSubcategory, Perf Y₁ P.obj → Perf Y₂ (F.obj P).obj)
    (P : (DbCoh Y₁).FullSubcategory) (hP : Perf Y₁ P.obj) :
    let h₁ := dbCoh_upperShriek_fieldSpace hf₁ c₁
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    Nonempty ((F.obj ⟨tensorObj P.obj ((upperShriek c₁ hk'.1 hk'.2.1).obj
        (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj, dbCoh_tensorObj_of_perf h₁.1.1 hP
          h₁.2⟩).obj ≅
      tensorObj (F.obj P).obj ((upperShriek c₂ hk'.1 hk'.2.1).obj
        (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj) := by
  intro h₁ hk'
  obtain ⟨e⟩ := nonempty_perfTensor_comp_iso hf₁ hf₂ c₁ c₂ F hF hperf
  exact ⟨(DbCoh Y₂).ι.mapIso (e.app ⟨P, hP⟩)⟩

end Field

end FourierMukai.Duality
