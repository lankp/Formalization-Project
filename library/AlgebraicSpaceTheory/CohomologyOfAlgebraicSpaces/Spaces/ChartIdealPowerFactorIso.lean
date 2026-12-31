/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartIdealPowerFactorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitChartTransport

/-!
# The restriction of `ℐᵏ𝒢` to a chart is `Iᵏ` times that of `𝒢`

Let `ℐ` be a quasi-coherent sheaf of ideals and `𝒢` a quasi-coherent module on an algebraic space,
and `A` an étale chart.  Then `chartPushFactor : (ℐᵏ𝒢)|_A ⟶ Iᵏ · 𝒢|_A` is an isomorphism.

## Main definitions

* `chartPushFactorIso`: the isomorphism.

## Main results

* `PresheafOfModules.isIso_of_bijective_app`: a morphism of presheaves of modules with bijective
  components is an isomorphism.
* `SmallEtale.mem_topology_openChartOfComparison_of_forall_nbhd`: an open cover of an open of a
  chart's scheme gives a covering sieve.
* `isIso_chartPushFactor`: the morphism is an isomorphism.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe v v₁ u₁ u m

namespace DCAG.Submodule

variable {R R' : Type*} [CommRing R] [CommRing R'] {M M' : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']

/-- An additive map `e` that is semilinear over a ring map `g` carries `J ^ k • M` into `(J.map g) ^
k • M'`. -/
theorem mem_map_pow_smul_top_of_mem_pow_smul_top (g : R →+* R') (e : M →+ M')
    (he : ∀ (r : R) (x : M), e (r • x) = g r • e x) (J : Ideal R) (k : ℕ)
    {x : M} (hx : x ∈ J ^ k • (⊤ : Submodule R M)) :
    e x ∈ (J.map g) ^ k • (⊤ : Submodule R' M') := by
  refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [he r y]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem g hr
  · rw [map_add]
    exact Submodule.add_mem _ ha hb

end DCAG.Submodule

namespace DCAG.PresheafOfModules

/-- A morphism of presheaves of modules with bijective components is an isomorphism. -/
theorem isIso_of_bijective_app {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    {M N : _root_.PresheafOfModules.{v} R} (f : M ⟶ N)
    (h : ∀ X : Cᵒᵖ, Function.Bijective (f.app X)) : IsIso f := by
  have hiso : ∀ X : Cᵒᵖ, IsIso (f.app X) :=
    fun X ↦ (ConcreteCategory.isIso_iff_bijective (f.app X)).2 (h X)
  have he : (_root_.PresheafOfModules.isoMk (fun X ↦ @asIso _ _ _ _ (f.app X) (hiso X))
      (fun _ _ g ↦ f.naturality g)).hom = f := by
    ext1 X
    rfl
  exact he ▸ inferInstance

end DCAG.PresheafOfModules

namespace DCAG.SheafOfModules

/-- A morphism of sheaves of modules with bijective components is an isomorphism. -/
theorem isIso_of_bijective_val_app {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : CategoryTheory.Sheaf J RingCat.{u}}
    {M N : _root_.SheafOfModules.{v} R} (f : M ⟶ N)
    (h : ∀ X : Cᵒᵖ, Function.Bijective (f.val.app X)) : IsIso f :=
  have : IsIso ((_root_.SheafOfModules.forget R).map f) :=
    DCAG.PresheafOfModules.isIso_of_bijective_app f.val h
  isIso_of_reflects_iso f (_root_.SheafOfModules.forget R)

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

/-! ### Ideal powers under a semilinear comparison -/

section Transport

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- A comparison of sections that carries the ideal `J` into `ℐ(P)` carries `J ^ k` times all
sections into `ℐ(P) ^ k` times all sections. -/
theorem mem_pow_chartSectionIdeal_smul_top_of_mem_pow_ideal_smul_top
    (ℐ : IdealSheaves B S hS F hF) (𝒢 : Modules.{u, u} B S hS F hF) (k : ℕ)
    {T : Scheme.{u}} (Mc : T.Modules) {V : T.Opens}
    (P : SmallEtale B S hS F)
    (g : Γ(T, V) →+* chartRing B S hS F hF P)
    (e : Γ(Mc, V) →+ 𝒢.val.obj (op P))
    (he : ∀ (r : Γ(T, V)) (y : Γ(Mc, V)), e (r • y) = g r • e y)
    (J : Ideal Γ(T, V)) (hJ : Ideal.map g J = chartSectionIdeal B S hS F hF ℐ P)
    {x : Γ(Mc, V)} (hx : x ∈ J ^ k • (⊤ : Submodule Γ(T, V) Γ(Mc, V))) :
    e x ∈ chartSectionIdeal B S hS F hF ℐ P ^ k •
      (⊤ : Submodule (chartRing B S hS F hF P) (𝒢.val.obj (op P))) := by
  rw [← hJ]
  exact DCAG.Submodule.mem_map_pow_smul_top_of_mem_pow_smul_top g e he J k hx

/-- `ℐ(P) ^ k · 𝒢(P)` is contained in `ℐᵏ(P) · 𝒢(P)`. -/
theorem pow_chartSectionIdeal_smul_top_le_chartIdealPow_smul
    (ℐ : IdealSheaves B S hS F hF) (𝒢 : Modules.{u, u} B S hS F hF) (k : ℕ)
    (P : SmallEtale B S hS F) :
    chartSectionIdeal B S hS F hF ℐ P ^ k •
        (⊤ : Submodule (chartRing B S hS F hF P) (𝒢.val.obj (op P)))
      ≤ chartIdealPow B S hS F hF ℐ k P •
        chartSubmodule B S hS F hF (⊤ : 𝒢.Submodule) P :=
  Submodule.smul_mono (pow_chartSectionIdeal_le_chartIdealPow B S hS F hF ℐ k P)
    (fun z _ ↦ DCAG.SheafOfModules.mem_top_obj z)

end Transport

/-! ### Covering sieves of the chart cut out by a Zariski open -/

section Sieves

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- A sieve on the étale chart of an open `V` of a chart's scheme is covering if every point of `V`
has a neighbourhood whose chart belongs to the sieve. -/
theorem SmallEtale.mem_topology_openChartOfComparison_of_forall_nbhd
    (A : SmallEtale B S hS X.1) {V : (chartScheme A).Opens}
    (T : Sieve (openChartOfComparison B S hS X A V))
    (hT : ∀ x : chartScheme A, x ∈ V → ∃ (W : (chartScheme A).Opens) (hWV : W ≤ V),
      x ∈ W ∧ T (openChartOfComparisonHom B S hS X A hWV)) :
    T ∈ SmallEtale.topology B S hS X.1 (openChartOfComparison B S hS X A V) := by
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro z
  obtain ⟨W, hWV, hzW, hTW⟩ := hT z.1 z.2
  refine ⟨openChartOfComparison B S hS X A W, openChartOfComparisonHom B S hS X A hWV, hTW,
    ⟨⟨z.1, hzW⟩, ?_⟩⟩
  exact ((chartScheme A).homOfLE_apply' hWV z.1 hzW).trans (Subtype.ext rfl)

/-- A sieve on the étale chart of an open `V` of a chart's scheme is covering if it contains the
charts of the affine opens in `V`. -/
theorem SmallEtale.mem_topology_openChartOfComparison_of_forall_affineOpens
    (A : SmallEtale B S hS X.1) {V : (chartScheme A).Opens}
    (T : Sieve (openChartOfComparison B S hS X A V))
    (hT : ∀ (W : (chartScheme A).affineOpens) (hW : W.1 ≤ V),
      T (openChartOfComparisonHom B S hS X A hW)) :
    T ∈ SmallEtale.topology B S hS X.1 (openChartOfComparison B S hS X A V) := by
  refine mem_topology_openChartOfComparison_of_forall_nbhd B S hS X A T fun x hx ↦ ?_
  obtain ⟨W, hWmem, hxW, hWV⟩ :=
    Opens.isBasis_iff_nbhd.mp (chartScheme A).isBasis_affineOpens hx
  exact ⟨W, hWV, hxW, hT ⟨W, hWmem⟩ hWV⟩

/-! ### The sections of `ℐᵏ𝒢` over the chart cut out by a Zariski open -/

/-- A section of `𝒢` over the étale chart of an open `V` of a chart's scheme lies in `ℐᵏ𝒢` if its
restriction to every affine open `W ≤ V` lies in `ℐᵏ(W) · 𝒢(W)`. -/
theorem mem_chartSubmodule_idealPowSubmodule_of_forall_affineOpens
    (ℐ : IdealSheaves B S hS X.1 X.2) (𝒢 : Modules.{u, u} B S hS X.1 X.2) (k : ℕ)
    (A : SmallEtale B S hS X.1) {V : (chartScheme A).Opens}
    (x : 𝒢.val.obj (op (openChartOfComparison B S hS X A V)))
    (h : ∀ (W : (chartScheme A).affineOpens) (hW : W.1 ≤ V),
      chartRestrictLinear 𝒢 (openChartOfComparisonHom B S hS X A hW) x
        ∈ chartIdealPow B S hS X.1 X.2 ℐ k (openChartOfComparison B S hS X A W.1) •
          chartSubmodule B S hS X.1 X.2 (⊤ : 𝒢.Submodule)
            (openChartOfComparison B S hS X A W.1)) :
    x ∈ chartSubmodule B S hS X.1 X.2 (idealPowSubmodule ℐ k 𝒢)
      (openChartOfComparison B S hS X A V) := by
  let R : Sieve (openChartOfComparison B S hS X A V) :=
    { arrows := fun Y f ↦ chartRestrictLinear 𝒢 f x ∈
        chartIdealPow B S hS X.1 X.2 ℐ k Y •
          chartSubmodule B S hS X.1 X.2 (⊤ : 𝒢.Submodule) Y
      downward_closed := by
        intro Y Y' f hf g
        rw [chartRestrictLinear_comp 𝒢 f g x]
        exact chartRestrictLinear_mem_chartIdealPow_smul B S hS X.1 X.2 ℐ k
          (⊤ : 𝒢.Submodule) g hf }
  exact mem_idealPowSmul_of_sieve B S hS X.1 X.2 ℐ k (⊤ : 𝒢.Submodule)
    (SmallEtale.mem_topology_openChartOfComparison_of_forall_affineOpens B S hS X A R h)
    fun _ _ hf ↦ hf

section Factor

variable (I : IdealSheaves B S hS X.1 X.2)
  (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)
  (G : Modules.{u, u} B S hS X.1 X.2)

/-- A section of the restriction of `𝒢` to a chart that lies in `Iᵏ` times it is a section of the
restriction of `ℐᵏ𝒢`. -/
theorem mem_chartSubmodule_idealPowSubmodule_of_mem_idealPowerMultiple
    (hGq : G.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) (k : ℕ)
    {V : (chartScheme A).Opens} (y : Γ(chartPush B S hS X G A, V))
    (hy : y ∈ (DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple
      (idealSheafDataOfChart B S hS X I hIc A) k
        (chartPush B S hS X G A)).toSubmodule.obj (op V)) :
    (chartPushEquiv B S hS X G A V).toAddEquiv y
      ∈ chartSubmodule B S hS X.1 X.2 (idealPowSubmodule I k G)
          (openChartOfComparison B S hS X A V) := by
  have _hqc := isQuasicoherent_chartPush B S hS X G hGq A
  have hy' : y ∈ (DCAG.AlgebraicGeometry.IdealPowerSmul.idealPowSmul
      (idealSheafDataOfChart B S hS X I hIc A) k
        (chartPush B S hS X G A)).toSubmodule.obj (op V) :=
    (congrArg (fun P : (chartPush B S hS X G A).Submodule ↦ y ∈ P.toSubmodule.obj (op V))
      (DCAG.AlgebraicGeometry.IdealPowerComparison.idealPowerMultiple_eq_idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A))).mp hy
  have haff := (DCAG.AlgebraicGeometry.IdealPowerSmul.mem_obj_idealPowSmul_iff
    (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) y).1 hy'
  refine mem_chartSubmodule_idealPowSubmodule_of_forall_affineOpens B S hS X I G k A _
    fun W hW ↦ ?_
  have hrfl : chartRestrictLinear G (openChartOfComparisonHom B S hS X A hW)
        ((chartPushEquiv B S hS X G A V).toAddEquiv y)
      = (chartPushEquiv B S hS X G A W.1).toAddEquiv
          ((chartPush B S hS X G A).presheaf.map (homOfLE hW).op y) := rfl
  rw [hrfl]
  refine pow_chartSectionIdeal_smul_top_le_chartIdealPow_smul B S hS X.1 X.2 I G k
    (openChartOfComparison B S hS X A W.1) ?_
  exact mem_pow_chartSectionIdeal_smul_top_of_mem_pow_ideal_smul_top B S hS X.1 X.2 I G k
    (chartPush B S hS X G A) (openChartOfComparison B S hS X A W.1)
    (chartSectionsRingHom B S hS X A W.1)
    (chartPushEquiv B S hS X G A W.1).toAddEquiv.toAddMonoidHom
    (fun r z ↦ chartPushEquiv_smul B S hS X G A W.1 r z)
    ((idealSheafDataOfChart B S hS X I hIc A).ideal W)
    (map_chartSectionsRingHom_openChartIdeal B S hS X I A W.1) (haff W hW)

/-! ### The factorization is an isomorphism -/

/-- The components of `chartPushFactor` are bijective. -/
theorem bijective_chartPushFactor_val_app
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hGq : G.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) (k : ℕ) (Y : ((chartScheme A).Opens)ᵒᵖ) :
    Function.Bijective ((chartPushFactor B S hS X I hIc G hIq hGq A k).val.app Y) := by
  obtain ⟨V⟩ := Y
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · have h1 := congrArg (fun z ↦ ((DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple
        (idealSheafDataOfChart B S hS X I hIc A) k
          (chartPush B S hS X G A)).ι.val.app (op V)).hom z) hab
    exact Subtype.ext h1
  · refine ⟨(chartPushEquiv B S hS X (idealPowModule I k G) A V).symm
      ⟨(chartPushEquiv B S hS X G A V).toAddEquiv y.1,
        mem_chartSubmodule_idealPowSubmodule_of_mem_idealPowerMultiple B S hS X I hIc G hGq A k
          y.1 y.2⟩, ?_⟩
    exact Subtype.ext rfl

/-- The morphism `chartPushFactor` is an isomorphism. -/
theorem isIso_chartPushFactor (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) (k : ℕ) :
    IsIso (chartPushFactor B S hS X I hIc G hIq hGq A k) :=
  DCAG.SheafOfModules.isIso_of_bijective_val_app _
    (bijective_chartPushFactor_val_app B S hS X I hIc G hIq hGq A k)

/-- The restriction of `ℐᵏ𝒢` to a chart is `Iᵏ` times the restriction of `𝒢`. -/
def chartPushFactorIso (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) (k : ℕ) :
    chartPush B S hS X (idealPowModule I k G) A ≅
      DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) :=
  @asIso _ _ _ _ (chartPushFactor B S hS X I hIc G hIq hGq A k)
    (isIso_chartPushFactor B S hS X I hIc G hIq hGq A k)

/-- The isomorphism of `chartPushFactorIso` is `chartPushFactor`. -/
theorem chartPushFactorIso_hom (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) (k : ℕ) :
    (chartPushFactorIso B S hS X I hIc G hIq hGq A k).hom
      = chartPushFactor B S hS X I hIc G hIq hGq A k := rfl

end Factor

end Sieves

end AlgebraicGeometry.Space

end
