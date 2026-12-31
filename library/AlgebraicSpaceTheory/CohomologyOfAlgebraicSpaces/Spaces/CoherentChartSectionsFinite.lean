/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentChartSectionsFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import SchemeTheory.Descent.BigSiteColimits.AffineFppfFaithfullyFlat

/-!
# Finiteness of a module and of its sections over affine charts

Let `M` be a module on an algebraic space `F` that is cartesian on affine charts, for example a
quasi-coherent one.  Then `M` is of finite type if and only if its sections over every affine étale
chart `V` are a finite module over the functions on `V`.  For the direct implication, local
generators exist on a finite affine cover of `V`, and one descends along a faithfully flat ring map.

## Main results

* `mem_of_locally_mem_span_restrict`: a section over an affine chart that lies locally in a
  submodule of the sections lies in it.
* `moduleFinite_sections_of_isFiniteType`, `moduleFinite_sections_of_isCoherent`: the sections of a
  module of finite type, and of a coherent one, are finite.
* `isFiniteType_of_forall_affine_moduleFinite`: the converse.
* `isCoherent_of_isQuasicoherentOnSite_of_forall_affine_moduleFinite`: the criterion for coherence
  on a locally Noetherian algebraic space.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DL, 03DX, 07UA, 07UB
-/

@[expose] public section

open CategoryTheory Opposite TensorProduct

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Faithful flatness along a finite affine covering family of charts -/

/-- The product of the rings of functions on the members of a finite affine étale cover of an affine
chart is faithfully flat over the ring of the chart. -/
theorem faithfullyFlat_pi_chartRing {A : SmallEtale B S hS F} (hA : IsAffine (chartScheme A))
    {ι : Type*} [Finite ι] {z : ι → SmallEtale B S hS F} (φ : ∀ i, z i ⟶ A)
    (hz : ∀ i, IsAffine (chartScheme (z i)))
    (hcov : Presieve.ofArrows (fun i ↦ chartScheme (z i))
        (fun i ↦ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map (φ i))) ∈
      Scheme.etalePrecoverage (chartScheme A)) :
    letI : ∀ i, Algebra (chartRing B S hS F hF A) (chartRing B S hS F hF (z i)) := fun i ↦
      chartAlgebra (hF := hF) (φ i)
    Module.FaithfullyFlat (chartRing B S hS F hF A)
      (∀ i, chartRing B S hS F hF (z i)) := by
  let _ : ∀ i, Algebra Γ(chartScheme A, ⊤) Γ(chartScheme (z i), ⊤) := fun i ↦
    chartAlgebra (hF := hF) (φ i)
  have _ : IsAffine (chartScheme A) := hA
  have _ : ∀ i, IsAffine (chartScheme (z i)) := hz
  exact AlgebraicGeometry.faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage
    (fun i ↦ (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map (φ i)))
    (Scheme.etalePrecoverage_le_fppfPrecoverage _ hcov) fun _ ↦ rfl

/-! ### Descent of membership in a submodule of the sections -/

variable {B S hS F hF} in
/-- Restriction to a chart carries the span of a set of sections into the span of its image. -/
theorem chartRestrictLinear_mem_span {M : Modules.{u, m} B S hS F hF} {A Z : SmallEtale B S hS F}
    (ψ : Z ⟶ A) {T : Set (M.val.obj (op A))} {x : M.val.obj (op A)}
    (hx : x ∈ Submodule.span (chartRing B S hS F hF A) T) :
    chartRestrictLinear M ψ x ∈
      Submodule.span (chartRing B S hS F hF Z) (chartRestrictLinear M ψ '' T) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [chartRestrictLinear_smul]; exact Submodule.smul_mem _ _ hx

/-- Let the base change comparison along `φ : z ⟶ A` be bijective.  A section over `A` whose
restriction lies in the span of the restrictions of a submodule `N` has zero class in the base
change of the quotient by `N`. -/
private theorem one_tmul_mkQ_eq_zero_of_restrict_mem_span {M : Modules.{u, m} B S hS F hF}
    {A z : SmallEtale B S hS F} (φ : z ⟶ A)
    (hbij : Function.Bijective (sectionsBaseChange M φ))
    (N : Submodule (chartRing B S hS F hF A) (M.val.obj (op A)))
    (t : M.val.obj (op A))
    (ht : chartRestrictLinear M φ t ∈ Submodule.span (chartRing B S hS F hF z)
      (chartRestrictLinear M φ '' (N : Set (M.val.obj (op A))))) :
    letI := chartAlgebra (hF := hF) φ
    (1 : chartRing B S hS F hF z) ⊗ₜ[chartRing B S hS F hF A] (N.mkQ t) = 0 := by
  let _ := chartAlgebra (hF := hF) φ
  let _ := chartSectionsModule M φ
  have _ := chartSections_isScalarTower M φ
  have hmap : Submodule.map (sectionsBaseChange M φ)
      (N.baseChange (chartRing B S hS F hF z)) =
      Submodule.span (chartRing B S hS F hF z)
        (chartRestrictLinear M φ '' (N : Set (M.val.obj (op A)))) := by
    rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
    exact congrArg _ (Set.image_congr' fun n ↦ sectionsBaseChange_one_tmul M φ n)
  have h1 : (1 : chartRing B S hS F hF z) ⊗ₜ[chartRing B S hS F hF A] t ∈
      N.baseChange (chartRing B S hS F hF z) := by
    have hmem : sectionsBaseChange M φ
        ((1 : chartRing B S hS F hF z) ⊗ₜ[chartRing B S hS F hF A] t) ∈
        Submodule.map (sectionsBaseChange M φ) (N.baseChange (chartRing B S hS F hF z)) := by
      rwa [hmap, sectionsBaseChange_one_tmul M φ t]
    obtain ⟨y, hy, hyeq⟩ := hmem
    exact (hbij.1 hyeq) ▸ hy
  have hker : N.baseChange (chartRing B S hS F hF z) ≤
      LinearMap.ker (LinearMap.baseChange (chartRing B S hS F hF z) N.mkQ) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]
    intro x hx
    obtain ⟨n, hn, rfl⟩ := hx
    have hn0 : N.mkQ n = 0 := (Submodule.Quotient.mk_eq_zero N).2 hn
    change LinearMap.baseChange (chartRing B S hS F hF z) N.mkQ
      ((1 : chartRing B S hS F hF z) ⊗ₜ[chartRing B S hS F hF A] n) = 0
    rw [LinearMap.baseChange_tmul, hn0, TensorProduct.tmul_zero]
  have h2 := hker h1
  rwa [LinearMap.mem_ker, LinearMap.baseChange_tmul] at h2

/-- Let `M` be cartesian on affine charts, `A` an affine chart and `N` a submodule of the sections
of `M` over `A`.  A section over `A` whose restriction to every affine chart in a covering sieve
lies in the span of the restrictions of `N` lies in `N`. -/
theorem mem_of_locally_mem_span_restrict {M : Modules.{u, m} B S hS F hF}
    (hMcart : IsCartesianOnAffineCharts M)
    {A : SmallEtale B S hS F} (hA : IsAffine (chartScheme A))
    (N : Submodule (chartRing B S hS F hF A) (M.val.obj (op A))) (t : M.val.obj (op A))
    {Sv : Sieve A} (hSv : Sv ∈ SmallEtale.topology B S hS F A)
    (hloc : ∀ (w : SmallEtale B S hS F) (ρ : w ⟶ A), IsAffine (chartScheme w) → Sv ρ →
      chartRestrictLinear M ρ t ∈ Submodule.span (chartRing B S hS F hF w)
        (chartRestrictLinear M ρ '' (N : Set (M.val.obj (op A))))) :
    t ∈ N := by
  classical
  obtain ⟨n, z, φ, hzaff, hzS, -, hzet⟩ :=
    SmallEtale.exists_finite_affine_etale_ofArrows_le B S hS F hA hSv
  let _ : ∀ i, Algebra (chartRing B S hS F hF A) (chartRing B S hS F hF (z i)) := fun i ↦
    chartAlgebra (hF := hF) (φ i)
  have hff : Module.FaithfullyFlat (chartRing B S hS F hF A)
      (∀ i, chartRing B S hS F hF (z i)) :=
    faithfullyFlat_pi_chartRing B S hS F hF hA φ hzaff hzet
  have hz1 : ∀ i, (1 : chartRing B S hS F hF (z i)) ⊗ₜ[chartRing B S hS F hF A] (N.mkQ t) = 0 :=
    fun i ↦ one_tmul_mkQ_eq_zero_of_restrict_mem_span B S hS F hF (φ i)
      (hMcart A (z i) hA (hzaff i) (φ i)) N t (hloc (z i) (φ i) (hzaff i) (hzS i))
  have hsingle : ∀ i, (Pi.single i (1 : chartRing B S hS F hF (z i)) :
      ∀ j, chartRing B S hS F hF (z j)) ⊗ₜ[chartRing B S hS F hF A] (N.mkQ t) = 0 := by
    intro i
    have h : (LinearMap.rTensor (M.val.obj (op A) ⧸ N)
        (LinearMap.single (chartRing B S hS F hF A)
          (fun j ↦ chartRing B S hS F hF (z j)) i))
        ((1 : chartRing B S hS F hF (z i)) ⊗ₜ[chartRing B S hS F hF A] (N.mkQ t)) = 0 := by
      rw [hz1 i, map_zero]
    rwa [LinearMap.rTensor_tmul, LinearMap.single_apply] at h
  have hone : (1 : ∀ i, chartRing B S hS F hF (z i)) ⊗ₜ[chartRing B S hS F hF A]
      (N.mkQ t) = 0 := by
    have h1 : (1 : ∀ i, chartRing B S hS F hF (z i)) =
        ∑ i, Pi.single i (1 : chartRing B S hS F hF (z i)) := by
      simpa using (Finset.univ_sum_single (1 : ∀ i, chartRing B S hS F hF (z i))).symm
    rw [h1, TensorProduct.sum_tmul]
    exact Finset.sum_eq_zero fun i _ ↦ hsingle i
  exact (Submodule.Quotient.mk_eq_zero N).1
    ((Module.FaithfullyFlat.one_tmul_eq_zero_iff (A := ∀ i, chartRing B S hS F hF (z i))
      (chartRing B S hS F hF A) _ (N.mkQ t)).1 hone)

/-! ### Finiteness of the sections -/

/-- If finitely many sections over an affine chart generate a module that is cartesian on affine
charts, then the sections over the chart are a finite module. -/
theorem moduleFinite_sections_of_generates {M : Modules.{u, m} B S hS F hF}
    (hMcart : IsCartesianOnAffineCharts M)
    {A : SmallEtale B S hS F} (hA : IsAffine (chartScheme A))
    {n : ℕ} {s : Fin n → M.val.obj (op A)}
    (hs : PresheafOfModules.Generates (smallEtaleRingedSite B S hS F hF).J M.val s) :
    Module.Finite (chartRing B S hS F hF A) (M.val.obj (op A)) := by
  classical
  have htop : Submodule.span (chartRing B S hS F hF A) (Set.range s) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun t ↦ ?_
    obtain ⟨Sv, hSvmem, hgen⟩ := hs A (𝟙 A) t
    refine mem_of_locally_mem_span_restrict B S hS F hF hMcart hA _ t hSvmem ?_
    intro w ρ _ hρ
    obtain ⟨a, ha⟩ := hgen w ρ hρ
    have ha' : ∑ i, a i • chartRestrictLinear M (ρ ≫ 𝟙 A) (s i) =
        chartRestrictLinear M ρ t := ha
    have hid : ∀ i, chartRestrictLinear M (ρ ≫ 𝟙 A) (s i) = chartRestrictLinear M ρ (s i) :=
      fun i ↦ congrArg (fun ψ ↦ chartRestrictLinear M ψ (s i)) (Category.comp_id ρ)
    rw [← ha']
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [hid i]
    exact Submodule.subset_span ⟨s i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  refine ⟨⟨Finset.univ.image s, ?_⟩⟩
  rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ]

variable {B S hS F hF} in
/-- If the base change comparison along `φ : z ⟶ V` is surjective and the sections over `z` are a
finite module, then the restrictions of finitely many sections over `V` span the sections over `z`.
-/
private theorem exists_finset_span_restrict_eq_top {M : Modules.{u, m} B S hS F hF}
    {V z : SmallEtale B S hS F} {φ : z ⟶ V} (hφ : Function.Surjective (sectionsBaseChange M φ))
    [Module.Finite (chartRing B S hS F hF z) (M.val.obj (op z))] :
    ∃ T : Finset (M.val.obj (op V)), Submodule.span (chartRing B S hS F hF z)
      (chartRestrictLinear M φ '' (T : Set (M.val.obj (op V)))) = ⊤ := by
  classical
  let _ := chartAlgebra (hF := hF) φ
  let _ := chartSectionsModule M φ
  have _ := chartSections_isScalarTower M φ
  obtain ⟨k, w, hw⟩ := Module.Finite.exists_fin (R := chartRing B S hS F hF z)
    (M := M.val.obj (op z))
  choose ξ hξ using fun l : Fin k ↦ hφ (w l)
  choose d b y hy using fun l : Fin k ↦ TensorProduct.exists_sum_tmul_eq (ξ l)
  refine ⟨Finset.univ.biUnion fun l : Fin k ↦ Finset.univ.image (y l), top_unique ?_⟩
  rw [← hw, Submodule.span_le]
  rintro x ⟨l, rfl⟩
  have hwl : w l = ∑ p, b l p • chartRestrictLinear M φ (y l p) := by
    rw [← hξ l, hy l, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ sectionsBaseChange_tmul M φ (b l p) (y l p)
  rw [SetLike.mem_coe, hwl]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨y l p, Finset.mem_coe.2 (Finset.mem_biUnion.2
    ⟨l, Finset.mem_univ l, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩), rfl⟩

/-- The sections over an affine chart of a module of finite type that is cartesian on affine charts
are a finite module over the ring of the chart. -/
theorem moduleFinite_sections_of_isFiniteType {M : Modules.{u, m} B S hS F hF}
    (hMcart : IsCartesianOnAffineCharts M)
    (hMft : PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS F hF).J M.val)
    {V : SmallEtale B S hS F} (hV : IsAffine (chartScheme V)) :
    Module.Finite (chartRing B S hS F hF V) (M.val.obj (op V)) := by
  classical
  obtain ⟨I, U, hU, hgen⟩ := hMft.exists_generators
  obtain ⟨c, z, φ, hzaff, hzS, hzcov, -⟩ :=
    SmallEtale.exists_finite_affine_etale_ofArrows_le B S hS F hV (hU V)
  have hzfin : ∀ j, Module.Finite (chartRing B S hS F hF (z j)) (M.val.obj (op (z j))) := by
    intro j
    obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff U (φ j)).1 (hzS j)
    obtain ⟨k, s, hs⟩ := hgen i
    exact moduleFinite_sections_of_generates B S hS F hF hMcart (hzaff j)
      (DCAG.SheafOfModules.Sectionwise.generates_restrict g s hs)
  choose T hT using fun j ↦ have := hzfin j
    exists_finset_span_restrict_eq_top (hMcart V (z j) hV (hzaff j) (φ j)).2
  have htop : Submodule.span (chartRing B S hS F hF V)
      ((Finset.univ.biUnion T : Finset (M.val.obj (op V))) : Set (M.val.obj (op V))) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun t ↦ ?_
    refine mem_of_locally_mem_span_restrict B S hS F hF hMcart hV _ t hzcov ?_
    intro w ρ _ hρ
    rw [Sieve.mem_ofArrows_iff] at hρ
    obtain ⟨j, a, rfl⟩ := hρ
    rw [chartRestrictLinear_comp]
    refine Submodule.span_mono ?_ (chartRestrictLinear_mem_span a
      (Submodule.eq_top_iff'.1 (hT j) (chartRestrictLinear M (φ j) t)))
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨j, Finset.mem_univ j, hx⟩)), chartRestrictLinear_comp M (φ j) a x⟩
  exact ⟨⟨Finset.univ.biUnion T, htop⟩⟩

/-- The sections of a coherent module over an affine chart are a finite module over the ring of the
chart. -/
theorem moduleFinite_sections_of_isCoherent (M : Modules.{u, u} B S hS F hF)
    (hM : IsCoherent B S hS F hF M)
    {V : SmallEtale B S hS F} (hV : IsAffine (chartScheme V)) :
    Module.Finite (chartRing B S hS F hF V) (M.val.obj (op V)) :=
  moduleFinite_sections_of_isFiniteType B S hS F hF
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF M
      hM.toIsQuasicoherentOnSite)
    hM.toIsCoherentOnSite.isFiniteType hV

/-! ### Finite type from finite sections -/

/-- Let `M` be cartesian on affine charts.  Generators of its sections over an affine chart restrict
to generators over every affine chart above it. -/
theorem span_range_chartRestrict_generators_eq_top {M : Modules.{u, m} B S hS F hF}
    (hMcart : IsCartesianOnAffineCharts M)
    {A Z : SmallEtale B S hS F} (hA : IsAffine (chartScheme A)) (hZ : IsAffine (chartScheme Z))
    (ψ : Z ⟶ A) {n : ℕ} {s : Fin n → M.val.obj (op A)}
    (hs : Submodule.span (chartRing B S hS F hF A) (Set.range s) = ⊤) :
    Submodule.span (chartRing B S hS F hF Z)
        (Set.range fun i ↦ chartRestrictLinear M ψ (s i)) = ⊤ := by
  refine top_unique ?_
  rw [← (surjective_sectionsBaseChange_iff M ψ).1 (hMcart A Z hA hZ ψ).2,
    Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  have h := chartRestrictLinear_mem_span ψ (Submodule.eq_top_iff'.1 hs x)
  rwa [← Set.range_comp] at h

/-- A module that is cartesian on affine charts, with finite sections over the members of a cover by
affine charts, is of finite type. -/
theorem isFiniteType_of_coversTop_affine_moduleFinite (M : Modules.{u, m} B S hS F hF)
    (hMcart : IsCartesianOnAffineCharts M) {I : Type (u + 1)} (W : I → SmallEtale B S hS F)
    (hWaff : ∀ a, IsAffine (chartScheme (W a)))
    (hWcov : (smallEtaleRingedSite B S hS F hF).J.CoversTop W)
    (hfin : ∀ a, Module.Finite (chartRing B S hS F hF (W a)) (M.val.obj (op (W a)))) :
    PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS F hF).J M.val := by
  classical
  refine ⟨I, W, hWcov, fun a ↦ ?_⟩
  obtain ⟨n, s, hs⟩ := (hfin a).exists_fin
  refine ⟨n, s, fun W' ρ t ↦ ?_⟩
  obtain ⟨I', V', ι', hV'aff, hcov, -⟩ := SmallEtale.exists_affine_etale_ofArrows B S hS F W'
  refine ⟨Sieve.ofArrows V' ι', hcov, fun Zc g hg ↦ ?_⟩
  obtain ⟨j, α, rfl⟩ := Sieve.ofArrows.exists hg
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    ((span_range_chartRestrict_generators_eq_top B S hS F hF hMcart (hWaff a) (hV'aff j)
      (ι' j ≫ ρ) hs).ge (Submodule.mem_top (x := chartRestrictLinear M (ι' j) t)))
  refine ⟨fun i ↦ chartRestrict (hF := hF) α (d i), ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) ((chartRestrictLinear_sum_smul B S hS M α d
    fun i ↦ chartRestrictLinear M (ι' j ≫ ρ) (s i)).symm.trans
      ((congrArg _ hd).trans (chartRestrictLinear_comp M (ι' j) α t).symm))
  exact congrArg _ ((congrArg (chartRestrictLinear M · (s i)) (Category.assoc α (ι' j) ρ)).trans
    (chartRestrictLinear_comp M (ι' j ≫ ρ) α (s i)))

/-- A module that is cartesian on affine charts, with finite sections over every affine chart, is of
finite type. -/
theorem isFiniteType_of_forall_affine_moduleFinite (M : Modules.{u, m} B S hS F hF)
    (hMcart : IsCartesianOnAffineCharts M)
    (hfin : ∀ A : SmallEtale B S hS F, IsAffine (chartScheme A) →
      Module.Finite (chartRing B S hS F hF A) (M.val.obj (op A))) :
    PresheafOfModules.IsFiniteType (smallEtaleRingedSite B S hS F hF).J M.val :=
  isFiniteType_of_coversTop_affine_moduleFinite B S hS F hF M hMcart
    (fun A : {A : SmallEtale B S hS F // IsAffine (chartScheme A)} ↦ A.1) (fun A ↦ A.2)
    (SmallEtale.coversTop_affineCharts B S hS F) fun A ↦ hfin A.1 A.2

/-- On a locally Noetherian algebraic space a quasi-coherent module with finite sections over every
affine chart is coherent. -/
theorem isCoherent_of_isQuasicoherentOnSite_of_forall_affine_moduleFinite
    (hN : HasEtaleLocalProperty B S hS F (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (M : Modules.{u, u} B S hS F hF) (hqc : M.IsQuasicoherentOnSite)
    (hfin : ∀ A : SmallEtale B S hS F, IsAffine (chartScheme A) →
      Module.Finite (chartRing B S hS F hF A) (M.val.obj (op A))) :
    IsCoherent B S hS F hF M := by
  have : Fact (HasEtaleLocalProperty B S hS F
    (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hN⟩
  exact (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS F hF M).2
    ⟨hqc, isFiniteType_of_forall_affine_moduleFinite B S hS F hF M
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF M hqc) hfin⟩

end AlgebraicGeometry.Space

end
