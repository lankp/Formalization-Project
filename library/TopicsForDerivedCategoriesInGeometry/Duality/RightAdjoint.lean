/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.Duality.DualizingSupport
public import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriek
public import TopicsForDerivedCategoriesInGeometry.Duality.PerfectSerreDuality
public import TopicsForDerivedCategoriesInGeometry.Duality.Rho
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekOfRightAdjoint
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Points.DualSupport

/-!
# Duality over a field, for any right adjoint of the direct image

Let `f : X ⟶ Spec k` be a proper morphism from an algebraic space to the spectrum of a field.  The
functor $f^!$ of `DCAG.Duality.upperShriek` is defined with a compactification of `f`
and a chosen right adjoint.  For `f` proper it is isomorphic to every right adjoint `R` of
$\mathbf{R}f_* \colon D_{qc}(X) \to D_{qc}(\operatorname{Spec}(k))$, and the results on
$f^!\mathcal{O}_{\operatorname{Spec}(k)}$ hold for $R(\mathcal{O}_{\operatorname{Spec}(k)})$.

## Main results

* `DCAG.Duality.nonempty_upperShriek_ofProper_iso`: $f^! \cong R$.
* `DCAG.Duality.exists_linearEquiv_dual_cohomologyZero_of_adjunction`: Serre duality.
* `DCAG.Duality.supp_eq_univ_of_adjunction`: the support of
  $R(\mathcal{O}_{\operatorname{Spec}(k)})$ is $|X|$.
* `DCAG.Duality.exists_nonempty_lift_tensor_comp_iso_of_adjunction`: equivalences which
  preserve perfect complexes commute with the tensor product with
  $R(\mathcal{O}_{\operatorname{Spec}(k)})$.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, 2.4 to 2.8.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

namespace DCAG.Duality

open DCAG.IntegralTransform
open DCAG.AlgebraicSpace
open DCAG.SingularityCategory (perfDbCoh)

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y Y₁ Y₂ : AlgebraicSpaces B S hS}

/-- For a proper morphism `f` to a Noetherian algebraic space, the functor $f^!$ of the
compactification $f = f \circ \mathrm{id}$ is isomorphic to every right adjoint of
$\mathbf{R}f_*$ on $D_{qc}$. -/
theorem nonempty_upperShriek_ofProper_iso {f : X ⟶ Y}
    (hf : IsProperHom f) (hY : IsNoetherianSpace Y) {hqc : IsQuasiCompact B S hS f.hom}
    {hqs : IsQuasiSeparated B S hS f.hom}
    {R : (Dqc Y).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adj : pushQc f hqc hqs ⊣ R) :
    Nonempty (upperShriek (Compactification.ofProper f hf) hY.1 hY.2.1 ≅ R) :=
  ⟨(rightAdjointCompPullQcIso (Compactification.ofProper f hf) hY adj).symm ≪≫
    Functor.isoWhiskerLeft R (pullQcIdIso X) ≪≫ Functor.rightUnitor R⟩

section Field

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {f : X ⟶ AlgebraicSpace.fieldSpace hS hk σ} {f₁ : Y₁ ⟶ AlgebraicSpace.fieldSpace hS hk σ}
  {f₂ : Y₂ ⟶ AlgebraicSpace.fieldSpace hS hk σ}

section Dualizing

variable (hf : IsProperHom f) {hqc : IsQuasiCompact B S hS f.hom}
  {hqs : IsQuasiSeparated B S hS f.hom}
  {R : (Dqc (AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤ (Dqc X).FullSubcategory}
  (adj : pushQc f hqc hqs ⊣ R)

include adj

/-- $f^!\mathcal{O}_{\operatorname{Spec}(k)} \cong R(\mathcal{O}_{\operatorname{Spec}(k)})$ for
every right adjoint `R` of $\mathbf{R}f_*$ on $D_{qc}$. -/
theorem nonempty_upperShriek_structureQcObj_iso_of_adjunction :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    Nonempty (((upperShriek (Compactification.ofProper f hf) hk'.1 hk'.2.1).obj
      (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj ≅
        (R.obj (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj) := by
  intro hk'
  obtain ⟨e⟩ := nonempty_upperShriek_ofProper_iso hf hk' adj
  exact ⟨(Dqc X).ι.mapIso (e.app (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ)))⟩

include hf

/-- $R(\mathcal{O}_{\operatorname{Spec}(k)})$ is bounded with coherent cohomology. -/
theorem dbCoh_of_adjunction :
    DbCoh X (R.obj (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj := by
  obtain ⟨e⟩ := nonempty_upperShriek_structureQcObj_iso_of_adjunction hf adj
  exact (DbCoh X).prop_of_iso e (dbCoh_upperShriek_fieldSpace hf _).2

/-- **The support of the dualizing object** ([Lan26k, Lemma 2.7]): for `f : X ⟶ Spec k` proper and
any right adjoint `R` of $\mathbf{R}f_*$ on $D_{qc}$, the support of
$R(\mathcal{O}_{\operatorname{Spec}(k)})$ is $|X|$. -/
theorem supp_eq_univ_of_adjunction :
    supp X (R.obj (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj = Set.univ := by
  obtain ⟨e⟩ := nonempty_upperShriek_structureQcObj_iso_of_adjunction hf adj
  exact (AlgebraicSpace.supp_eq_of_iso e).symm.trans (supp_upperShriek_fieldSpace hf.1 hf.2.1 _)

/-- **Serre duality** ([Lan26k, Lemma 2.5]): for `f : X ⟶ Spec k` proper, any right adjoint `R` of
$\mathbf{R}f_*$ on $D_{qc}$ and $\omega = R(\mathcal{O}_{\operatorname{Spec}(k)})$, there are
`k`-linear isomorphisms from $\operatorname{Hom}(K, \omega)$ to the dual of
$H^0(X_{\textrm{et}}, K)$, natural in $K \in D_{qc}(X)$. -/
theorem exists_linearEquiv_dual_cohomologyZero_of_adjunction :
    let ω := (R.obj (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj
    let H := cohomologyZero k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
    letI := modulesLinearOver (X := X) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
    ∃ e : ∀ K : (Dqc X).FullSubcategory, (K.obj ⟶ ω) ≃ₗ[k] Module.Dual k (H.obj K.obj),
      ∀ {K K' : (Dqc X).FullSubcategory} (a : K' ⟶ K) (g : K.obj ⟶ ω) (x : H.obj K'.obj),
        e K' (a.hom ≫ g) x = e K g ((H.map a.hom).hom x) := by
  intro ω H
  let _ := modulesLinearOver (X := X) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f
  obtain ⟨φ⟩ := nonempty_upperShriek_structureQcObj_iso_of_adjunction hf adj
  obtain ⟨e, he⟩ := exists_linearEquiv_dual_cohomologyZero hf (Compactification.ofProper f hf)
  refine ⟨fun K ↦ (Linear.homCongr k (Iso.refl K.obj) φ.symm).trans (e K), fun a g x ↦ ?_⟩
  have h := he a (g ≫ φ.inv) x
  simpa [Linear.homCongr_apply, H] using h

end Dualizing

/-- The functor $P \mapsto P \otimes^{\mathbf{L}} \omega$ from perfect complexes to
$D^b_{\operatorname{coh}}(X)$ depends on $\omega$ up to isomorphism only. -/
def perfTensorIsoOfIso (hX : IsQuasiCompactSpace B S hS X.1) {ω ω' : D B S hS X}
    (hω : DbCoh X ω) (φ : ω ≅ ω')
    (h : ∀ P : (perfDbCoh X).FullSubcategory, DbCoh X (tensorObj P.obj.obj ω')) :
    perfTensor hX hω ≅
      (DbCoh X).lift ((perfDbCoh X).ι ⋙ (DbCoh X).ι ⋙ (tensor X).flip.obj ω') h :=
  NatIso.ofComponents
    (fun P ↦ (DbCoh X).isoMk (((tensor X).flip.mapIso φ).app P.obj.obj))
    fun a ↦ ObjectProperty.hom_ext _ (((tensor X).flip.mapIso φ).hom.naturality a.hom.hom)

/-- **Equivalences and the dualizing objects** ([Lan26k, Lemma 2.8]).  Let `f₁` and `f₂` be proper
morphisms to `Spec k`, `R₁` and `R₂` right adjoints of their derived direct images on $D_{qc}$, and
$\omega_i = R_i(\mathcal{O}_{\operatorname{Spec}(k)})$.  For a `k`-linear equivalence `F` between
the bounded coherent derived categories which preserves perfect complexes,
$F(P \otimes^{\mathbf{L}} \omega_1) \cong F(P) \otimes^{\mathbf{L}} \omega_2$, naturally in the
perfect complex `P`. -/
theorem exists_nonempty_lift_tensor_comp_iso_of_adjunction (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {hqc₁ : IsQuasiCompact B S hS f₁.hom}
    {hqs₁ : IsQuasiSeparated B S hS f₁.hom} {hqc₂ : IsQuasiCompact B S hS f₂.hom}
    {hqs₂ : IsQuasiSeparated B S hS f₂.hom}
    {R₁ : (Dqc (AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
    {R₂ : (Dqc (AlgebraicSpace.fieldSpace hS hk σ)).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory}
    (adj₁ : pushQc f₁ hqc₁ hqs₁ ⊣ R₁) (adj₂ : pushQc f₂ hqc₂ hqs₂ ⊣ R₂)
    (F : (DbCoh Y₁).FullSubcategory ⥤ (DbCoh Y₂).FullSubcategory) [F.IsEquivalence] [F.Additive]
    (hF : letI := modulesLinearOver (X := Y₁) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f₁
      letI := modulesLinearOver (X := Y₂) k (P := AlgebraicSpace.fieldObject hS hk σ) (𝟙 _) f₂
      F.Linear k)
    (hperf : ∀ P : (DbCoh Y₁).FullSubcategory, Perf Y₁ P.obj → Perf Y₂ (F.obj P).obj) :
    let ω₁ := (R₁.obj (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj
    let ω₂ := (R₂.obj (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj
    ∃ (h₁ : ∀ P : (perfDbCoh Y₁).FullSubcategory, DbCoh Y₁ (tensorObj P.obj.obj ω₁))
      (h₂ : ∀ P : (perfDbCoh Y₂).FullSubcategory, DbCoh Y₂ (tensorObj P.obj.obj ω₂)),
      Nonempty
        ((DbCoh Y₁).lift ((perfDbCoh Y₁).ι ⋙ (DbCoh Y₁).ι ⋙ (tensor Y₁).flip.obj ω₁) h₁ ⋙ F ≅
          (perfDbCoh Y₂).lift ((perfDbCoh Y₁).ι ⋙ F) (fun P ↦ hperf _ P.property) ⋙
            (DbCoh Y₂).lift ((perfDbCoh Y₂).ι ⋙ (DbCoh Y₂).ι ⋙ (tensor Y₂).flip.obj ω₂) h₂) := by
  intro ω₁ ω₂
  obtain ⟨φ₁⟩ := nonempty_upperShriek_structureQcObj_iso_of_adjunction hf₁ adj₁
  obtain ⟨φ₂⟩ := nonempty_upperShriek_structureQcObj_iso_of_adjunction hf₂ adj₂
  have hd₁ := dbCoh_upperShriek_fieldSpace hf₁ (Compactification.ofProper f₁ hf₁)
  have hd₂ := dbCoh_upperShriek_fieldSpace hf₂ (Compactification.ofProper f₂ hf₂)
  have h₁ (P : (perfDbCoh Y₁).FullSubcategory) : DbCoh Y₁ (tensorObj P.obj.obj ω₁) :=
    dbCoh_tensorObj_of_perf hd₁.1.1 P.property (dbCoh_of_adjunction hf₁ adj₁)
  have h₂ (P : (perfDbCoh Y₂).FullSubcategory) : DbCoh Y₂ (tensorObj P.obj.obj ω₂) :=
    dbCoh_tensorObj_of_perf hd₂.1.1 P.property (dbCoh_of_adjunction hf₂ adj₂)
  obtain ⟨e⟩ := nonempty_perfTensor_comp_iso hf₁ hf₂ (Compactification.ofProper f₁ hf₁)
    (Compactification.ofProper f₂ hf₂) F hF hperf
  exact ⟨h₁, h₂, ⟨Functor.isoWhiskerRight (perfTensorIsoOfIso hd₁.1.1 hd₁.2 φ₁ h₁).symm F ≪≫ e ≪≫
    Functor.isoWhiskerLeft _ (perfTensorIsoOfIso hd₂.1.1 hd₂.2 φ₂ h₂)⟩⟩

end Field

end DCAG.Duality
