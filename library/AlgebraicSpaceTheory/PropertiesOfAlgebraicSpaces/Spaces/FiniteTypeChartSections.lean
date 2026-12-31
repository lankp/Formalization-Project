/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeChartSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import SchemeTheory.Descent.BigSiteColimits.AffineCechSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelSheafData
public import SchemeTheory.Descent.BigSiteColimits.AffineFppfFaithfullyFlat
public import SchemeTheory.Descent.BigSiteColimits.AffineLocalSpanning
public import SchemeTheory.Descent.BigSiteColimits.AffineLocallySpannedDischarge
public import SchemeTheory.Descent.BigSiteColimits.AffineSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.H1Vanishing
public import SchemeTheory.Descent.BigSiteColimits.PresheafCokernel
public import SchemeTheory.Descent.BigSiteColimits.SheafifiedCokernel
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceSums
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeFromGlobalGenerators
public import SchemeTheory.Descent.BigSiteColimits.AffineGeneratedRelations

/-!
# Sections of a module of finite type over an affine chart

## Main results

* `AlgebraicGeometry.Space.exists_finite_affine_faithfullyFlat_pi_le`: every covering sieve of an
  affine chart `U` contains a finite covering by affine charts whose product of rings is faithfully
  flat over that of `U`.
* `AlgebraicGeometry.Space.mem_span_of_forall_restrict_mem_span`: a section over an affine chart is
  a combination of given sections if its restrictions to a faithfully flat finite covering are.
* `AlgebraicGeometry.Space.span_eq_top_of_generates`: finitely many sections over an affine chart
  that generate the module locally generate its sections.
* `AlgebraicGeometry.Space.module_finite_sections_of_generates`: if finitely many sections over an
  affine chart generate the module locally, its sections are a finite module.
* `AlgebraicGeometry.Space.module_finite_sections_of_forall_module_finite`: the sections of a
  cartesian module over an affine chart are finite if those over a faithfully flat finite covering
  are.
* `AlgebraicGeometry.Space.module_finite_sections_of_coversTop`: the sections of a cartesian module
  over an affine chart are finite if those over the affine charts of a covering of the site are.
* `AlgebraicGeometry.Space.module_finite_sections_of_isFiniteTypeOnSite`: the sections of a
  quasi-coherent module of finite type over an affine chart are a finite module.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### A jointly faithfully flat finite family of affine charts inside a covering sieve -/

/-- Every covering sieve of an affine chart `U` contains a finite covering by affine charts whose
product of rings is faithfully flat over that of `U`. -/
theorem exists_finite_affine_faithfullyFlat_pi_le {U : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    {T : Sieve U} (hT : T ∈ SmallEtale.topology B S hS F U) :
    ∃ (n : ℕ) (z : Fin n → SmallEtale B S hS F) (φ : ∀ i, z i ⟶ U),
      (∀ i, IsAffine
          ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (z i))) ∧
        (∀ i, T (φ i)) ∧
        (RingHom.pi fun i ↦ chartRestrict (hF := hF) (φ i)).FaithfullyFlat := by
  obtain ⟨n, z, φ, hzaff, hzT, -, hpre⟩ :=
    SmallEtale.exists_finite_affine_etale_ofArrows_le B S hS F hU hT
  obtain ⟨hcov, het⟩ := (Scheme.ofArrows_mem_precoverage_iff _).1 hpre
  refine ⟨n, z, φ, hzaff, hzT, ?_⟩
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U)) := hU
  have (i : Fin n) : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj (z i))) := hzaff i
  have (i : Fin n) : Flat ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS F).map (φ i))) :=
    (Etale.iff_flat_and_formallyUnramified.1 (het i)).1
  exact Scheme.faithfullyFlat_pi_appTop
    (fun i ↦ (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj (z i)))
    (fun i ↦ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map (φ i)))
    fun x ↦ hcov x

variable {B S hS F hF}

/-! ### Descent of membership in a span along a finite faithfully flat family of charts -/

section Descent

variable {A ι κ : Type*} [CommRing A] [Finite ι] [Finite κ] {A' : ι → Type*}
  [∀ i, CommRing (A' i)] [∀ i, Algebra A (A' i)] {N : Type*} [AddCommGroup N] [Module A N]
  {N' : ι → Type*} [∀ i, AddCommGroup (N' i)] [∀ i, Module A (N' i)] [∀ i, Module (A' i) (N' i)]
  [∀ i, IsScalarTower A (A' i) (N' i)]

/-- The finite families of elements of `A'` are generated by those of elements of `A`. -/
private theorem surjective_liftBaseChange_compLeft (B : Type*) [CommRing B] [Algebra A B] :
    Function.Surjective (((Algebra.linearMap A B).compLeft κ).liftBaseChange B) := by
  classical
  have := Fintype.ofFinite κ
  refine (Module.BaseChange.bijective_liftBaseChange_of_basis (Pi.basisFun A κ)
    (Pi.basisFun B κ) _ fun l ↦ funext fun j ↦ ?_).2
  change algebraMap A B (Pi.basisFun A κ l j) = Pi.basisFun B κ l j
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  by_cases h : j = l
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- An element is a combination of given elements if it is one after a faithfully flat finite
covering. -/
private theorem mem_span_of_forall_mem_span [Module.FaithfullyFlat A (∀ i, A' i)]
    (r : ∀ i, N →ₗ[A] N' i) (hr : ∀ i, Function.Injective ((r i).liftBaseChange (A' i)))
    (τ : κ → N) {x : N}
    (hx : ∀ i, r i x ∈ Submodule.span (A' i) (Set.range fun l ↦ r i (τ l))) :
    x ∈ Submodule.span A (Set.range τ) := by
  have := Fintype.ofFinite κ
  rw [← Fintype.range_linearCombination]
  refine Module.BaseChange.mem_range_of_forall_mem_range_of_liftBaseChange A A' _
    (fun i ↦ Fintype.linearCombination (A' i) fun l ↦ r i (τ l))
    (fun i ↦ (Algebra.linearMap A (A' i)).compLeft κ) r (fun i q ↦ ?_)
    (fun i ↦ surjective_liftBaseChange_compLeft (A' i)) hr fun i ↦ ?_
  · rw [Fintype.linearCombination_apply, map_sum, Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl fun l _ ↦
      (map_smul (r i) (q l) (τ l)).trans (algebraMap_smul (A' i) (q l) _).symm
  · rw [Fintype.range_linearCombination]
    exact hx i

end Descent

/-- A section over an affine chart is a combination of given sections if its restrictions to a
faithfully flat finite covering are. -/
theorem mem_span_of_forall_restrict_mem_span (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {U : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    {n : ℕ} {z : Fin n → SmallEtale B S hS F} (φ : ∀ i, z i ⟶ U)
    (hz : ∀ i, IsAffine
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (z i)))
    (hff : (RingHom.pi fun i ↦ chartRestrict (hF := hF) (φ i)).FaithfullyFlat)
    {κ : Type*} [Finite κ] (τ : κ → G.val.obj (op U))
    {x : G.val.obj (op U)}
    (hx : ∀ i, chartRestrictLinear G (φ i) x ∈
      Submodule.span (chartRing B S hS F hF (z i))
        (Set.range fun l ↦ chartRestrictLinear G (φ i) (τ l))) :
    x ∈ Submodule.span (chartRing B S hS F hF U) (Set.range τ) := by
  let _ : ∀ i, Algebra (chartRing B S hS F hF U) (chartRing B S hS F hF (z i)) :=
    fun i ↦ chartAlgebra (hF := hF) (φ i)
  let _ : ∀ i, Module (chartRing B S hS F hF U) (G.val.obj (op (z i))) :=
    fun i ↦ chartSectionsModule G (φ i)
  have : ∀ i, IsScalarTower (chartRing B S hS F hF U) (chartRing B S hS F hF (z i))
      (G.val.obj (op (z i))) := fun i ↦ chartSections_isScalarTower G (φ i)
  have : Module.FaithfullyFlat (chartRing B S hS F hF U)
      (∀ i, chartRing B S hS F hF (z i)) := hff
  exact mem_span_of_forall_mem_span (fun i ↦ chartRestrictLinear G (φ i))
    (fun i ↦ (hG U (z i) hU (hz i) (φ i)).1) τ hx

/-! ### Local generation over an affine chart is generation -/

/-- Finitely many sections over an affine chart that generate the module locally generate its
sections. -/
theorem span_eq_top_of_generates (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {U : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    {k : ℕ} (s : Fin k → G.val.obj (op U))
    (hs : PresheafOfModules.Generates (SmallEtale.topology B S hS F) G.val s) :
    Submodule.span (chartRing B S hS F hF U) (Set.range s) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x ↦ ?_
  obtain ⟨T, hT, hcomb⟩ := hs U (𝟙 U) x
  obtain ⟨n, z, φ, hzaff, hzT, hff⟩ :=
    exists_finite_affine_faithfullyFlat_pi_le B S hS F hF hU hT
  refine mem_span_of_forall_restrict_mem_span G hG hU φ hzaff hff s fun i ↦ ?_
  obtain ⟨a, ha⟩ := hcomb (z i) (φ i) (hzT i)
  rw [Category.comp_id] at ha
  exact Submodule.mem_span_set'.2
    ⟨k, a, fun l ↦ ⟨chartRestrictLinear G (φ i) (s l), ⟨l, rfl⟩⟩, ha⟩

/-- If finitely many sections over an affine chart generate the module locally, its sections are a
finite module. -/
theorem module_finite_sections_of_generates (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {U : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    {k : ℕ} (s : Fin k → G.val.obj (op U))
    (hs : PresheafOfModules.Generates (SmallEtale.topology B S hS F) G.val s) :
    Module.Finite (chartRing B S hS F hF U) (G.val.obj (op U)) := by
  have hsurj : Function.Surjective (Fintype.linearCombination (chartRing B S hS F hF U) s) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact span_eq_top_of_generates G hG hU s hs
  exact Module.Finite.of_surjective _ hsurj

/-- If the sections over `z` are finite and generated by those over `W`, finitely many of the latter
generate them. -/
private theorem exists_finset_span_restrict_eq_top (G : Modules.{u, u} B S hS F hF)
    {W z : SmallEtale B S hS F} (φ : z ⟶ W)
    (hφ : Submodule.span (chartRing B S hS F hF z) (Set.range (chartRestrictLinear G φ)) = ⊤)
    (hfin : Module.Finite (chartRing B S hS F hF z) (G.val.obj (op z))) :
    ∃ t : Finset (G.val.obj (op W)), Submodule.span (chartRing B S hS F hF z)
      (Set.range fun w : t ↦ chartRestrictLinear G φ w) = ⊤ := by
  classical
  obtain ⟨s, hs, hs'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (hφ ▸ Module.finite_def.1 hfin)
  rw [← Set.image_univ] at hs
  obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 hs
  refine ⟨t, ?_⟩
  rw [← hφ, hs', Finset.coe_image]
  exact congrArg _ (Set.image_eq_range _ _).symm

/-- The sections of a cartesian module over an affine chart are finite if those over a faithfully
flat finite covering are. -/
theorem module_finite_sections_of_forall_module_finite (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {W : SmallEtale B S hS F}
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    {n : ℕ} {z : Fin n → SmallEtale B S hS F} (φ : ∀ i, z i ⟶ W)
    (hzaff : ∀ i, IsAffine
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (z i)))
    (hff : (RingHom.pi fun i ↦ chartRestrict (hF := hF) (φ i)).FaithfullyFlat)
    (hfin : ∀ i, Module.Finite (chartRing B S hS F hF (z i)) (G.val.obj (op (z i)))) :
    Module.Finite (chartRing B S hS F hF W) (G.val.obj (op W)) := by
  choose t ht using fun i ↦ exists_finset_span_restrict_eq_top G (φ i)
    ((surjective_sectionsBaseChange_iff G (φ i)).1
      (hG W (z i) hW (hzaff i) (φ i)).2) (hfin i)
  let τ : (Σ i : Fin n, t i) → G.val.obj (op W) := fun w ↦ w.2
  have hτ : ∀ i, Submodule.span (chartRing B S hS F hF (z i))
      (Set.range fun w ↦ chartRestrictLinear G (φ i) (τ w)) = ⊤ := fun i ↦ by
    refine top_unique ((ht i).ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨i, w⟩, rfl⟩
  have hsurj : Function.Surjective (Fintype.linearCombination (chartRing B S hS F hF W) τ) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    refine Submodule.eq_top_iff'.2 fun x ↦
      mem_span_of_forall_restrict_mem_span G hG hW φ hzaff hff τ fun i ↦ ?_
    rw [hτ i]
    exact Submodule.mem_top
  exact Module.Finite.of_surjective _ hsurj

/-! ### Finiteness of the sections of a module of finite type over an affine chart -/

/-- The sections of a cartesian module of finite type over an affine chart are a finite module. -/
theorem module_finite_sections_of_isCartesianOnAffineCharts_of_isFiniteTypeOnSite
    (G : Modules.{u, u} B S hS F hF) (hG : IsCartesianOnAffineCharts G)
    (hft : SheafOfModules.IsFiniteTypeOnSite G) (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Module.Finite (chartRing B S hS F hF W) (G.val.obj (op W)) := by
  obtain ⟨I, V, f, hcov, hgg⟩ := hft.locally_finitelyGenerated W
  obtain ⟨n, z, φ, hzaff, hzmem, hff⟩ :=
    exists_finite_affine_faithfullyFlat_pi_le B S hS F hF hW hcov
  refine module_finite_sections_of_forall_module_finite G hG hW φ hzaff hff fun i ↦ ?_
  obtain ⟨j, b, -⟩ := (Sieve.mem_ofArrows_iff V f (φ i)).1 (hzmem i)
  obtain ⟨m, σ, hσ⟩ :=
    DCAG.SheafOfModules.exists_generates_of_hasFiniteGlobalGenerators_over G (V j) (hgg j)
  exact module_finite_sections_of_generates G hG (hzaff i) _
    (DCAG.SheafOfModules.Sectionwise.generates_restrict b σ hσ)

/-- The sections of a cartesian module over an affine chart are finite if those over the affine
charts of a covering of the site are. -/
theorem module_finite_sections_of_coversTop (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {ι : Type*} {Y : ι → SmallEtale B S hS F}
    (hY : ∀ i, IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Y i)))
    (hcov : (SmallEtale.topology B S hS F).CoversTop Y)
    (hfin : ∀ i, Module.Finite (chartRing B S hS F hF (Y i)) (G.val.obj (op (Y i))))
    (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Module.Finite (chartRing B S hS F hF W) (G.val.obj (op W)) := by
  obtain ⟨n, z, φ, hzaff, hzT, hff⟩ :=
    exists_finite_affine_faithfullyFlat_pi_le B S hS F hF hW (hcov W)
  refine module_finite_sections_of_forall_module_finite G hG hW φ hzaff hff fun l ↦ ?_
  obtain ⟨i, ⟨ρ⟩⟩ := hzT l
  let _ := chartAlgebra (hF := hF) ρ
  let _ := chartSectionsModule G ρ
  have _ := chartSections_isScalarTower G ρ
  have := hfin i
  exact Module.Finite.of_surjective (sectionsBaseChange G ρ)
    (hG (Y i) (z l) (hY i) (hzaff l) ρ).2

/-- The sections of a quasi-coherent module of finite type over an affine chart are a finite module.
-/
theorem module_finite_sections_of_isFiniteTypeOnSite (G : Modules.{u, u} B S hS F hF)
    (hG : G.IsQuasicoherentOnSite) (hft : SheafOfModules.IsFiniteTypeOnSite G) :
    ∀ W : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
        Module.Finite (chartRing B S hS F hF W) (G.val.obj (op W)) :=
  fun W hW ↦ module_finite_sections_of_isCartesianOnAffineCharts_of_isFiniteTypeOnSite G
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF G hG) hft W hW

end AlgebraicGeometry.Space

end
