/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProductFamilyRatio/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Consumers
public import SchemeTheory.MorphismsOfSchemes.ChartDictionary.Basic
public import SchemeTheory.MorphismsOfSchemes.ChartImmersionFinish.Basic
public import SchemeTheory.MorphismsOfSchemes.ProductFamilyTwist.Basic

/-!
# Products of generating families of sections

Let `s = (s_α)` and `t = (t_β)` be generating families of global sections of powers `ℒ^a` and `ℒ^b`
of an invertible module on a scheme `X` over `S`. They define morphisms `j : X ⟶ ℙⁿ_S` and `X ⟶
ℙᵐ_S`, and the products `s_α t_β` define a morphism `q : X ⟶ ℙ^(nm+n+m)_S`.

## Main definitions

* `DCAG.ProductFamilyRatio.segreIdx`: the index of the coordinate `T_{αβ}` of `ℙ^(nm+n+m)`.
* `DCAG.ProductFamilyRatio.chartProj`: the linear projection `T_{α'} ↦ T_{α'β}` from `D₊(T_{αβ})` to
  `ℙⁿ_S`.

## Main results

* `DCAG.ProductFamilyRatio.ratio_prodFamily`: `s_{α'} t_β / s_α t_β = s_{α'} / s_α`.
* `DCAG.ProductFamilyRatio.resLE_comp_chartProj`: over `D₊(T_{αβ})` the composite of `q` with the
  projection is `j`.
* `DCAG.ProductFamilyRatio.productFamilyImmersion`: if `j` is an immersion, then so is `q`.

## References

* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open DCAG.ModuleSectionExtension (resR)
open DCAG.Ample DCAG.ProjectiveFromSections DCAG.AmpleProjectiveImmersion
open DCAG.SectionProduct DCAG.TensorSectionNonvanishing DCAG.SectionsToProjectiveSpace

universe u

namespace DCAG.ProductFamilyRatio

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
attribute [local instance] DCAG.TensorSectionNonvanishing.isInvertibleModule_tensorObj
attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}}

/-! ### Products of sections -/

/-- The restriction of a product of global sections is the product of the restrictions. -/
theorem resT_prodSection {F G : X.Modules} (s : Γ(F, ⊤)) (t : Γ(G, ⊤)) (W : X.Opens) :
    resT W (DCAG.ProductFamilyTwist.prodSection s t) =
      mulSec F (DCAG.ProductFamilyTwist.unitOfSection G t) (resT W s) := by
  rw [DCAG.ProductFamilyTwist.prodSection, globalSection_unitMul,
    DCAG.ProductFamilyTwist.globalSection_unitOfSection]
  exact map_mulSec F (DCAG.ProductFamilyTwist.unitOfSection G t)
    (homOfLE (le_top : W ≤ ⊤)) s

/-- Multiplication by a global section is linear over the functions. -/
theorem mulSec_smul {F G : X.Modules} (f : 𝟙_ X.Modules ⟶ G) {W : X.Opens}
    (a : Γ(X, W)) (m : Γ(F, W)) :
    mulSec F f (a • m) = a • mulSec F f m :=
  Scheme.Modules.Hom.app_smul (mulRight F f) a m

/-! ### Quotients of sections -/

/-- The open where `s_α t_β` generates is contained in the open where `s_α` generates ([Stacks, Tag
01CY]). -/
theorem nvCover_prodFamily_le_left {F G : X.Modules} [IsInvertibleModule X F]
    [IsInvertibleModule X G] {ι κ : Type*} (s : ι → Γ(F, ⊤)) (t : κ → Γ(G, ⊤)) (p : ι × κ) :
    nvCover (DCAG.ProductFamilyTwist.prodFamily s t) p ≤ nvCover s p.1 := by
  rw [show nvCover (DCAG.ProductFamilyTwist.prodFamily s t) p =
      nvOpen (F ⊗ G) (DCAG.ProductFamilyTwist.prodSection (s p.1) (t p.2)) from rfl,
    DCAG.ProductFamilyTwist.nvOpen_prodSection]
  exact inf_le_left

/-- On the open where `s_α t_β` generates, `s_{α'} t_β / s_α t_β = s_{α'} / s_α`. -/
theorem ratio_prodFamily {F G : X.Modules} [IsInvertibleModule X F] [IsInvertibleModule X G]
    {ι κ : Type*} (s : ι → Γ(F, ⊤)) (t : κ → Γ(G, ⊤)) (a a' : ι) (b : κ) :
    ratio (DCAG.ProductFamilyTwist.prodFamily s t) (a, b) (a', b) =
      resR (nvCover_prodFamily_le_left s t (a, b)) (ratio s a a') := by
  refine (eq_div (DCAG.ProductFamilyTwist.prodFamily s t (a, b)) le_rfl ?_).symm
  change resR (nvCover_prodFamily_le_left s t (a, b)) (ratio s a a') •
      resT (nvCover (DCAG.ProductFamilyTwist.prodFamily s t) (a, b))
        (DCAG.ProductFamilyTwist.prodSection (s a) (t b)) =
    resT (nvCover (DCAG.ProductFamilyTwist.prodFamily s t) (a, b))
      (DCAG.ProductFamilyTwist.prodSection (s a') (t b))
  rw [resT_prodSection, resT_prodSection, ← mulSec_smul,
    resO_ratio_smul s (nvCover_prodFamily_le_left s t (a, b)) a']

/-- An isomorphism of invertible modules preserves the opens where sections generate. -/
theorem nvCover_congr_le {M N : X.Modules} [IsInvertibleModule X M] [IsInvertibleModule X N]
    {ι : Type*} (e : M ≅ N) (s : ι → Γ(M, ⊤)) (i : ι) :
    nvCover (fun j ↦ e.hom.app ⊤ (s j)) i ≤ nvCover s i :=
  le_of_eq (TopologicalSpace.Opens.ext (nonvanishingLocus_congr e (s i)))

/-- An isomorphism of invertible modules preserves the quotients of sections. -/
theorem ratio_congr {M N : X.Modules} [IsInvertibleModule X M] [IsInvertibleModule X N]
    {ι : Type*} (e : M ≅ N) (s : ι → Γ(M, ⊤)) (i k : ι) :
    ratio (fun j ↦ e.hom.app ⊤ (s j)) i k = resR (nvCover_congr_le e s i) (ratio s i k) := by
  refine (eq_div _ le_rfl ?_).symm
  have h := resO_ratio_smul s (nvCover_congr_le e s i) k
  have hn : ∀ (W : X.Opens) (x : Γ(M, ⊤)),
      resT W (e.hom.app ⊤ x) = e.hom.app W (resT W x) := fun W x ↦
    (PresheafOfModules.naturality_apply e.hom.val (homOfLE (le_top : W ≤ ⊤)).op x).symm
  rw [hn, hn, ← h, Scheme.Modules.Hom.app_smul]

/-- In `ℤ[T₀, …, Tₙ]₍Tᵢ₎` the quotient `Tᵢ / Tᵢ` is `1`. -/
theorem awayCoord_self (n : ℕ) (i : Fin (n + 1)) :
    DCAG.ChartDictionary.awayCoord.{u} n i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [DCAG.ChartDictionary.awayCoord]
  simp [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]

/-- On `D₊(Tᵢ)` in `ℙⁿ_ℤ` the function `Tᵢ / Tᵢ` is `1`. -/
theorem chartCoord_self (n : ℕ) (i : Fin (n + 1)) :
    DCAG.ChartDictionary.chartCoord.{u} n i i = 1 := by
  rw [DCAG.ChartDictionary.chartCoord, awayCoord_self]
  exact map_one _

/-! ### The linear projection -/

/-- The index of the coordinate `T_{αβ}` of `ℙ^(nm+n+m)`. -/
def segreIdx (n m : ℕ) (α : Fin (n + 1)) (β : Fin (m + 1)) : Fin (n * m + n + m + 1) :=
  (DCAG.ProductFamilyTwist.segreIndexEquiv n m).symm (α, β)

/-- The index `segreIdx n m α β` corresponds to the pair `(α, β)`. -/
@[simp] theorem segreIndexEquiv_segreIdx (n m : ℕ) (α : Fin (n + 1)) (β : Fin (m + 1)) :
    DCAG.ProductFamilyTwist.segreIndexEquiv n m (segreIdx n m α β) = (α, β) :=
  (DCAG.ProductFamilyTwist.segreIndexEquiv n m).apply_symm_apply _

/-- Every index is the index of its pair. -/
@[simp] theorem segreIdx_segreIndexEquiv (n m : ℕ) (k : Fin (n * m + n + m + 1)) :
    segreIdx n m (DCAG.ProductFamilyTwist.segreIndexEquiv n m k).1
        (DCAG.ProductFamilyTwist.segreIndexEquiv n m k).2 = k :=
  (DCAG.ProductFamilyTwist.segreIndexEquiv n m).symm_apply_apply k

/-- The function `Tₖ / Tᵢ` on `D₊(Tᵢ)` in `ℙⁿ_S`. -/
def chartCoordScheme (n : ℕ) (S : Scheme.{u}) (i k : Fin (n + 1)) :
    Γ((ProjectiveSpace.standardOpen n S i).toScheme, ⊤) :=
  (ProjectiveSpace.standardOpen n S i).topIso.inv
    (DCAG.ChartDictionary.chartCoordOver.{u} n S i k)

/-- On `D₊(Tᵢ)` in `ℙⁿ_S` the function `Tᵢ / Tᵢ` is `1`. -/
@[simp] theorem chartCoordScheme_self (n : ℕ) (S : Scheme.{u}) (i : Fin (n + 1)) :
    chartCoordScheme.{u} n S i i = 1 := by
  rw [chartCoordScheme, DCAG.ChartDictionary.chartCoordOver, chartCoord_self, map_one, map_one]

/-- The functions `T_{α'β} / T_{αβ}` on `D₊(T_{αβ})` in `ℙ^(nm+n+m)_S`, indexed by `α'`. -/
def chartProjFamily (n m : ℕ) (S : Scheme.{u}) (α : Fin (n + 1)) (β : Fin (m + 1))
    (α' : Fin (n + 1)) :
    Γ((ProjectiveSpace.standardOpen (n * m + n + m) S (segreIdx n m α β)).toScheme, ⊤) :=
  chartCoordScheme.{u} (n * m + n + m) S (segreIdx n m α β) (segreIdx n m α' β)

/-- The functions `T_{α'β} / T_{αβ}` generate the unit ideal. -/
theorem span_range_chartProjFamily (n m : ℕ) (S : Scheme.{u}) (α : Fin (n + 1))
    (β : Fin (m + 1)) : Ideal.span (Set.range (chartProjFamily.{u} n m S α β)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  exact Ideal.subset_span ⟨α, by rw [chartProjFamily, chartCoordScheme_self]⟩

/-- The linear projection `T_{α'} ↦ T_{α'β}` from `D₊(T_{αβ})` in `ℙ^(nm+n+m)_S` to `ℙⁿ_S`. -/
def chartProj (n m : ℕ) (S : Scheme.{u}) (α : Fin (n + 1)) (β : Fin (m + 1)) :
    (ProjectiveSpace.standardOpen (n * m + n + m) S (segreIdx n m α β)).toScheme ⟶
      projectiveSpaceOver n S :=
  liftOver ((ProjectiveSpace.standardOpen (n * m + n + m) S (segreIdx n m α β)).ι ≫
      pullback.fst (terminal.from S)
        (terminal.from (projectiveSpaceAtUniverse.{u} (n * m + n + m))))
    (toProjectiveSpaceAtUniverse (chartProjFamily.{u} n m S α β)
      (span_range_chartProjFamily.{u} n m S α β))

/-! ### The product family in a power of a module -/

section ProductPower

variable {L : X.Modules} [IsInvertibleModule X L]

/-- The section of `ℒ^c` with index `segreIdx n m α β` is `s_α t_β`. -/
theorem prodPowFamily_segreIdx {a b c : ℤ} (hc : a + b = c) {n m : ℕ}
    (s : Fin (n + 1) → Γ(tensorPowModule X L a, ⊤))
    (t : Fin (m + 1) → Γ(tensorPowModule X L b, ⊤)) (α : Fin (n + 1)) (β : Fin (m + 1)) :
    DCAG.ProductFamilyTwist.prodPowFamily L hc s t (segreIdx n m α β) =
      (DCAG.AmpleEventualGeneration.tensorPowAdd hc).hom.app ⊤
        (DCAG.ProductFamilyTwist.prodFamily s t (α, β)) :=
  congrArg (fun p ↦ (DCAG.AmpleEventualGeneration.tensorPowAdd hc).hom.app ⊤
    (DCAG.ProductFamilyTwist.prodFamily s t p)) (segreIndexEquiv_segreIdx n m α β)

/-- The open where this section generates is the open where `s_α t_β` generates. -/
theorem nvCover_prodPowFamily_segreIdx {a b c : ℤ} (hc : a + b = c) {n m : ℕ}
    (s : Fin (n + 1) → Γ(tensorPowModule X L a, ⊤))
    (t : Fin (m + 1) → Γ(tensorPowModule X L b, ⊤)) (α : Fin (n + 1)) (β : Fin (m + 1)) :
    nvCover (DCAG.ProductFamilyTwist.prodPowFamily L hc s t) (segreIdx n m α β) =
      nvCover (fun p ↦ (DCAG.AmpleEventualGeneration.tensorPowAdd hc).hom.app ⊤
        (DCAG.ProductFamilyTwist.prodFamily s t p)) (α, β) :=
  congrArg (nvOpen (tensorPowModule X L c)) (prodPowFamily_segreIdx hc s t α β)

/-- The open where this section generates is contained in the open where `s_α` generates. -/
theorem nvCover_prodPowFamily_le_left {a b c : ℤ} (hc : a + b = c) {n m : ℕ}
    (s : Fin (n + 1) → Γ(tensorPowModule X L a, ⊤))
    (t : Fin (m + 1) → Γ(tensorPowModule X L b, ⊤)) (α : Fin (n + 1)) (β : Fin (m + 1)) :
    nvCover (DCAG.ProductFamilyTwist.prodPowFamily L hc s t) (segreIdx n m α β) ≤
      nvCover s α :=
  (nvCover_prodPowFamily_segreIdx hc s t α β).le.trans
    ((nvCover_congr_le (DCAG.AmpleEventualGeneration.tensorPowAdd hc)
        (DCAG.ProductFamilyTwist.prodFamily s t) (α, β)).trans
      (nvCover_prodFamily_le_left s t (α, β)))

/-- On the open where `s_α t_β` generates in `ℒ^c`, `s_{α'} t_β / s_α t_β = s_{α'} / s_α`. -/
theorem ratio_prodPowFamily {a b c : ℤ} (hc : a + b = c) {n m : ℕ}
    (s : Fin (n + 1) → Γ(tensorPowModule X L a, ⊤))
    (t : Fin (m + 1) → Γ(tensorPowModule X L b, ⊤)) (α : Fin (n + 1)) (β : Fin (m + 1))
    (α' : Fin (n + 1)) :
    ratio (DCAG.ProductFamilyTwist.prodPowFamily L hc s t) (segreIdx n m α β)
        (segreIdx n m α' β) =
      resR (nvCover_prodPowFamily_le_left hc s t α β) (ratio s α α') := by
  have hQ := resO_ratio_smul (fun p ↦ (DCAG.AmpleEventualGeneration.tensorPowAdd hc).hom.app ⊤
    (DCAG.ProductFamilyTwist.prodFamily s t p)) (nvCover_prodPowFamily_segreIdx hc s t α β).le
    (α', β)
  rw [ratio_congr, ratio_prodFamily, DCAG.ChartImmersionFinish.resR_resR,
    DCAG.ChartImmersionFinish.resR_resR] at hQ
  refine (eq_div (DCAG.ProductFamilyTwist.prodPowFamily L hc s t (segreIdx n m α β))
    le_rfl ?_).symm
  have hr (γ : Fin (n + 1)) :
      resT (nvCover (DCAG.ProductFamilyTwist.prodPowFamily L hc s t) (segreIdx n m α β))
        (DCAG.ProductFamilyTwist.prodPowFamily L hc s t (segreIdx n m γ β)) = _ :=
    congrArg (resT _) (prodPowFamily_segreIdx hc s t γ β)
  rw [hr, hr]
  exact hQ

end ProductPower

/-! ### The morphism of the product family -/

/-- The morphism to `ℙᴺ_S` given by a family `P` takes the function `Tₖ / Tᵢ` to `Pₖ / Pᵢ`. -/
theorem appTop_resLE_chartCoordScheme {M : X.Modules} [IsInvertibleModule X M] {N : ℕ}
    (P : Fin (N + 1) → Γ(M, ⊤)) {S : Scheme.{u}} (q : X ⟶ projectiveSpaceOver N S)
    (i : Fin (N + 1))
    (hchart : (nvCover P i).ι ≫ q ≫ projectiveSpaceOver.toIntegralAtUniverse N S =
      toProjectiveSpaceAtUniverse (chartRatio P i) (span_range_chartRatio P i))
    (e : nvCover P i ≤ q ⁻¹ᵁ ProjectiveSpace.standardOpen N S i) (k : Fin (N + 1)) :
    (q.resLE (ProjectiveSpace.standardOpen N S i) (nvCover P i) e).appTop
        (chartCoordScheme.{u} N S i k) = chartRatio P i k := by
  have h := CategoryTheory.ConcreteCategory.congr_hom
    (DCAG.ProjGlobalSectionsAppTop.topIso_inv_resLE_appTop q e)
    (DCAG.ChartDictionary.chartCoordOver.{u} N S i k)
  exact h.trans (congrArg (fun z ↦ (nvCover P i).topIso.inv z)
    (DCAG.ChartDictionary.appLE_chartCoordOver P q i hchart e k))

/-- Let `q : X ⟶ ℙ^(nm+n+m)_S` be the morphism given by a family `P` with
`P_{α'β} / P_{αβ} = s_{α'} / s_α`. It takes `T_{α'β} / T_{αβ}` to `s_{α'} / s_α`. -/
private theorem appTop_resLE_chartProjFamily {M : X.Modules} [IsInvertibleModule X M] {n m : ℕ}
    (P : Fin (n * m + n + m + 1) → Γ(M, ⊤)) {M' : X.Modules} [IsInvertibleModule X M']
    (s : Fin (n + 1) → Γ(M', ⊤)) {S : Scheme.{u}}
    (q : X ⟶ projectiveSpaceOver (n * m + n + m) S) (α : Fin (n + 1)) (β : Fin (m + 1))
    (hqchart : (nvCover P (segreIdx n m α β)).ι ≫ q ≫
        projectiveSpaceOver.toIntegralAtUniverse (n * m + n + m) S =
      toProjectiveSpaceAtUniverse (chartRatio P (segreIdx n m α β))
        (span_range_chartRatio P (segreIdx n m α β)))
    (hle : nvCover P (segreIdx n m α β) ≤ nvCover s α)
    (hratio : ∀ α' : Fin (n + 1),
      ratio P (segreIdx n m α β) (segreIdx n m α' β) = resR hle (ratio s α α'))
    (e : nvCover P (segreIdx n m α β) ≤
      q ⁻¹ᵁ ProjectiveSpace.standardOpen (n * m + n + m) S (segreIdx n m α β))
    (α' : Fin (n + 1)) :
    (q.resLE (ProjectiveSpace.standardOpen (n * m + n + m) S (segreIdx n m α β))
        (nvCover P (segreIdx n m α β)) e).appTop (chartProjFamily.{u} n m S α β α') =
      (X.homOfLE hle).appTop (chartRatio s α α') := by
  have h3 : (X.homOfLE hle).appTop (chartRatio s α α') =
      (nvCover P (segreIdx n m α β)).topIso.inv (resR hle (ratio s α α')) :=
    DCAG.ProjectiveFromSections.homOfLE_appTop_topIso_inv hle (ratio s α α')
  have h4 := appTop_resLE_chartCoordScheme P q (segreIdx n m α β) hqchart e
    (segreIdx n m α' β)
  rw [chartProjFamily, h4, h3, chartRatio, hratio α']

/-- Let `q : X ⟶ ℙ^(nm+n+m)_S` be the morphism over `S` given by a family `P` and `j : X ⟶ ℙⁿ_S` the
one given by `s`. If `P_{α'β} / P_{αβ} = s_{α'} / s_α` for all `α'`, then over `D₊(T_{αβ})` the
composite of `q` with the linear projection is `j`. -/
theorem resLE_comp_chartProj {M : X.Modules} [IsInvertibleModule X M] {n m : ℕ}
    (P : Fin (n * m + n + m + 1) → Γ(M, ⊤)) {M' : X.Modules} [IsInvertibleModule X M']
    (s : Fin (n + 1) → Γ(M', ⊤)) {S : Scheme.{u}} {f : X ⟶ S}
    (q : X ⟶ projectiveSpaceOver (n * m + n + m) S)
    (hqf : q ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} (n * m + n + m))) = f)
    (j : X ⟶ projectiveSpaceOver n S)
    (hjf : j ≫ pullback.fst (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f)
    (α : Fin (n + 1)) (β : Fin (m + 1))
    (hqchart : (nvCover P (segreIdx n m α β)).ι ≫ q ≫
        projectiveSpaceOver.toIntegralAtUniverse (n * m + n + m) S =
      toProjectiveSpaceAtUniverse (chartRatio P (segreIdx n m α β))
        (span_range_chartRatio P (segreIdx n m α β)))
    (hjchart : (nvCover s α).ι ≫ j ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
      toProjectiveSpaceAtUniverse (chartRatio s α) (span_range_chartRatio s α))
    (hle : nvCover P (segreIdx n m α β) ≤ nvCover s α)
    (hratio : ∀ α' : Fin (n + 1),
      ratio P (segreIdx n m α β) (segreIdx n m α' β) = resR hle (ratio s α α'))
    (e : nvCover P (segreIdx n m α β) ≤
      q ⁻¹ᵁ ProjectiveSpace.standardOpen (n * m + n + m) S (segreIdx n m α β)) :
    q.resLE (ProjectiveSpace.standardOpen (n * m + n + m) S (segreIdx n m α β))
        (nvCover P (segreIdx n m α β)) e ≫ chartProj.{u} n m S α β =
      (nvCover P (segreIdx n m α β)).ι ≫ j := by
  have hgfam := appTop_resLE_chartProjFamily P s q α β hqchart hle hratio e
  have hspan1 : Ideal.span (Set.range fun α' ↦
      (q.resLE (ProjectiveSpace.standardOpen (n * m + n + m) S (segreIdx n m α β))
        (nvCover P (segreIdx n m α β)) e).appTop (chartProjFamily.{u} n m S α β α')) = ⊤ :=
    DCAG.SectionsToProjectiveSpace.span_range_comp _ _ (span_range_chartProjFamily n m S α β)
  have hspan2 : Ideal.span
      (Set.range fun α' ↦ (X.homOfLE hle).appTop (chartRatio s α α')) = ⊤ :=
    DCAG.SectionsToProjectiveSpace.span_range_comp _ _ (span_range_chartRatio s α)
  refine pullback.hom_ext ?_ ?_ <;> simp only [Category.assoc]
  · rw [show chartProj.{u} n m S α β ≫ pullback.fst (terminal.from S)
          (terminal.from (projectiveSpaceAtUniverse.{u} n)) =
        (ProjectiveSpace.standardOpen (n * m + n + m) S (segreIdx n m α β)).ι ≫
          pullback.fst (terminal.from S)
            (terminal.from (projectiveSpaceAtUniverse.{u} (n * m + n + m))) from
      liftOver_fst _ _, hjf, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hqf]
  · rw [show chartProj.{u} n m S α β ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
        toProjectiveSpaceAtUniverse (chartProjFamily.{u} n m S α β)
          (span_range_chartProjFamily.{u} n m S α β) from liftOver_snd _ _,
      DCAG.ProjGlobalSectionsAppTop.comp_toProjectiveSpaceAtUniverse _ _ _ hspan1,
      toProjectiveSpaceAtUniverse_congr (funext hgfam) hspan1 hspan2,
      ← DCAG.ProjGlobalSectionsAppTop.comp_toProjectiveSpaceAtUniverse _ _
        (span_range_chartRatio s α)
        hspan2, ← hjchart, ← Category.assoc, Scheme.homOfLE_ι]

/-- If the morphism to `ℙⁿ_S` given by a generating family of `ℒ^a` is an immersion, then so is the
morphism given by its products with a generating family of `ℒ^b`. -/
theorem productFamilyImmersion {S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [IsInvertibleModule X L] : DCAG.ProductFamilyTwist.ProductFamilyImmersion f L := by
  intro a b n m s t hs ht himm q hqf hqchart
  have hgen : GeneratesStalks (DCAG.ProductFamilyTwist.prodPowFamily L rfl s t) :=
    DCAG.ProductFamilyTwist.generatesStalks_prodPowFamily L rfl hs ht
  obtain ⟨j, hjf, hjchart⟩ :=
    DCAG.ProjectiveFromSections.exists_hom_projectiveSpaceOver_of_generatesStalks s hs f
  have hjimm : IsImmersion j := himm j hjf hjchart
  refine DCAG.ChartImmersionFinish.isImmersion_of_isImmersion_standardOpen_subcover
    (DCAG.ProductFamilyTwist.prodPowFamily L rfl s t) hgen q hqchart
    (fun p : Fin (n + 1) × Fin (m + 1) ↦ segreIdx n m p.1 p.2) ?_ ?_
  · intro x
    obtain ⟨k, hk⟩ := exists_mem_nvCover_of_generatesStalks _ hgen x
    exact ⟨DCAG.ProductFamilyTwist.segreIndexEquiv n m k, by
      simpa only [segreIdx_segreIndexEquiv] using hk⟩
  · rintro ⟨α, β⟩
    have hpre := DCAG.AmpleImmersionReduction.preimage_standardOpen
      (DCAG.ProductFamilyTwist.prodPowFamily L rfl s t) hgen q hqchart (segreIdx n m α β)
    refine ⟨q.resLE (ProjectiveSpace.standardOpen (n * m + n + m) S (segreIdx n m α β))
      (nvCover (DCAG.ProductFamilyTwist.prodPowFamily L rfl s t) (segreIdx n m α β)) hpre.ge,
      ?_, Scheme.Hom.resLE_comp_ι _ _⟩
    have hcomp := resLE_comp_chartProj (DCAG.ProductFamilyTwist.prodPowFamily L rfl s t) s q
      hqf j hjf α β (hqchart (segreIdx n m α β)) (hjchart α)
      (nvCover_prodPowFamily_le_left (rfl : a + b = a + b) s t α β)
      (ratio_prodPowFamily (rfl : a + b = a + b) s t α β) hpre.ge
    have : IsImmersion (q.resLE _ _ hpre.ge ≫ chartProj.{u} n m S α β) := by
      rw [hcomp]
      infer_instance
    exact IsImmersion.of_comp _ (chartProj.{u} n m S α β)

end DCAG.ProductFamilyRatio
