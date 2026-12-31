/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartBasicOpenLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent

/-!
# Sections over the basic opens of an affine étale chart

## Main results

* `AlgebraicGeometry.Space.isLocalization_away_chartRing_openChart_basicOpen`,
  `AlgebraicGeometry.Space.isLocalizedModule_chartRestrictLinear_openChart_basicOpen`: the
  functions, and the sections of a cartesian module, over the basic open of `g` are the
  localizations away from `g`.
* `AlgebraicGeometry.Space.sectionSupportedIn_iff_exists_pow_le_annihilator`: over an affine chart,
  a section of a quasi-coherent module is supported in `T` if and only if a power of an ideal
  cutting out `T` annihilates it.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_supportedSectionsSubmodule`: the submodule of the
  sections supported in `T` is quasi-coherent.

## References

* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A basic open of an affine étale chart is an affine étale chart. -/
theorem isAffine_chartScheme_openChart_basicOpen (U : SmallEtale B S hS F)
    (hU : IsAffine (chartScheme U)) (g : Γ(chartScheme U, ⊤)) :
    IsAffine (chartScheme (openChart B S hS F U ((chartScheme U).basicOpen g))) :=
  inferInstanceAs (IsAffine ((chartScheme U).basicOpen g).toScheme)

/-! ### Regular functions on a Zariski-open chart -/

variable {F} (hF : IsAlgebraicSpace B S hS F)

/-- The restriction of functions to a Zariski-open chart is that to the open subscheme. -/
theorem chartRestrict_openChartInclusion (U : SmallEtale B S hS F)
    (O : (chartScheme U).Opens) :
    chartRestrict (hF := hF) (openChartInclusion B S hS F U O) = O.ι.appTop.hom :=
  congrArg (fun k : O.toScheme ⟶ chartScheme U ↦ k.appTop.hom)
    (toScheme_map_toOver_map_openChartInclusion B S hS F U O)

/-- The basic open of `g` in the basic open of `g` is everything. -/
theorem basicOpen_appTop_ι_basicOpen (X : Scheme.{u}) (g : Γ(X, ⊤)) :
    (X.basicOpen g).toScheme.basicOpen ((X.basicOpen g).ι.appTop g) = ⊤ := by
  rw [← Scheme.preimage_basicOpen_top]
  exact Scheme.Opens.ι_preimage_self _

/-! ### The basic-open chart as a localization -/

/-- The functions on the basic open of `g` in an affine chart are the localization away from `g`. -/
theorem isLocalization_away_chartRing_openChart_basicOpen (U : SmallEtale B S hS F)
    (hU : IsAffine (chartScheme U)) (g : chartRing B S hS F hF U) :
    letI := chartAlgebra (hF := hF)
      (openChartInclusion B S hS F U ((chartScheme U).basicOpen g))
    IsLocalization.Away g
      (chartRing B S hS F hF (openChart B S hS F U ((chartScheme U).basicOpen g))) := by
  have halg : chartAlgebra (hF := hF)
      (openChartInclusion B S hS F U ((chartScheme U).basicOpen g)) =
      ΓRestrictAlgebra ((chartScheme U).basicOpen g) :=
    congrArg RingHom.toAlgebra
      (chartRestrict_openChartInclusion B S hS hF U ((chartScheme U).basicOpen g))
  exact halg ▸ Γ_restrict_isLocalization (chartScheme U) g

/-- A function restricts to a unit on its basic open. -/
theorem isUnit_chartRestrict_openChartInclusion_basicOpen (U : SmallEtale B S hS F)
    (hU : IsAffine (chartScheme U)) (g : chartRing B S hS F hF U) :
    IsUnit (chartRestrict (hF := hF)
      (openChartInclusion B S hS F U ((chartScheme U).basicOpen g)) g) := by
  let _ := chartAlgebra (hF := hF)
    (openChartInclusion B S hS F U ((chartScheme U).basicOpen g))
  have := isLocalization_away_chartRing_openChart_basicOpen B S hS hF U hU g
  exact IsLocalization.map_units
    (chartRing B S hS F hF (openChart B S hS F U ((chartScheme U).basicOpen g)))
    (⟨g, 1, pow_one g⟩ : Submonoid.powers g)

/-- The sections of a cartesian module over the basic open of `g` in an affine chart are the
localization away from `g`. -/
theorem isLocalizedModule_chartRestrictLinear_openChart_basicOpen
    (G : Modules.{u, u} B S hS F hF) (hG : IsCartesianOnAffineCharts G)
    (U : SmallEtale B S hS F) (hU : IsAffine (chartScheme U))
    (g : chartRing B S hS F hF U) :
    letI := chartSectionsModule G
      (openChartInclusion B S hS F U ((chartScheme U).basicOpen g))
    IsLocalizedModule.Away g
      (chartRestrictLinear G
        (openChartInclusion B S hS F U ((chartScheme U).basicOpen g))) := by
  let j := openChartInclusion B S hS F U ((chartScheme U).basicOpen g)
  let _ := chartAlgebra (hF := hF) j
  let _ := chartSectionsModule G j
  have := chartSections_isScalarTower G j
  have := isLocalization_away_chartRing_openChart_basicOpen B S hS hF U hU g
  let m := TensorProduct.mk (chartRing B S hS F hF U)
    (chartRing B S hS F hF (openChart B S hS F U ((chartScheme U).basicOpen g)))
    (G.val.obj (op U)) 1
  have hmk : IsLocalizedModule (Submonoid.powers g) m :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers g)
      (chartRing B S hS F hF (openChart B S hS F U ((chartScheme U).basicOpen g))) _).mpr
      (TensorProduct.isBaseChange _ _ _)
  have hbij : Function.Bijective (sectionsBaseChange G j) :=
    hG U (openChart B S hS F U ((chartScheme U).basicOpen g)) hU
      (isAffine_chartScheme_openChart_basicOpen B S hS F U hU g) _
  have hcomp : chartRestrictLinear G j =
      (sectionsBaseChange G j).restrictScalars (chartRing B S hS F hF U) ∘ₗ m :=
    LinearMap.ext fun x ↦ (sectionsBaseChange_one_tmul G j x).symm
  change IsLocalizedModule (Submonoid.powers g) (chartRestrictLinear G j)
  rw [hcomp]
  exact (IsLocalizedModule.comp_iff_of_bijective_left (Submonoid.powers g)
    ((sectionsBaseChange G j).restrictScalars (chartRing B S hS F hF U)) hbij).mpr hmk

/-! ### Supported sections as torsion -/

section Torsion

attribute [local instance] pointTopology

/-- A point of a chart carried to the scheme of the chart and back is unchanged. -/
private theorem chartPointsMap_schemePointsHomeomorph (U : SmallEtale B S hS F)
    (x : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj U))) :
    chartPointsMap U (schemePointsHomeomorph B S hS ((SmallEtale.toOver B S hS F).obj U) x) =
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj U)) U.1.hom x :=
  congrArg (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj U)) U.1.hom)
    ((schemePointsHomeomorph B S hS ((SmallEtale.toOver B S hS F).obj U)).symm_apply_apply x)

/-- The points of a Zariski-open chart are those of the chart that lie in the open. -/
private theorem range_pointsMap_openChartInclusion (U : SmallEtale B S hS F)
    (O : (chartScheme U).Opens) :
    Set.range (pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS F).obj (openChart B S hS F U O)))
        (yoneda.map ((SmallEtale.toOver B S hS F).map (openChartInclusion B S hS F U O)))) =
      schemePointsHomeomorph B S hS ((SmallEtale.toOver B S hS F).obj U) ⁻¹'
        (O : Set (chartScheme U)) := by
  rw [range_pointsMap_yoneda_eq_preimage, toScheme_map_toOver_map_openChartInclusion]
  exact congrArg (fun A ↦ pointsToScheme B S hS ((SmallEtale.toOver B S hS F).obj U) ⁻¹' A)
    (Scheme.Opens.range_ι O)

/-- A section of a cartesian module over an affine chart vanishes on the basic open of `g` if and
only if a power of `g` annihilates it. -/
theorem chartRestrictLinear_openChart_basicOpen_eq_zero_iff
    (G : Modules.{u, u} B S hS F hF) (hG : IsCartesianOnAffineCharts G)
    (U : SmallEtale B S hS F) (hU : IsAffine (chartScheme U))
    (g : chartRing B S hS F hF U) (s : G.val.obj (op U)) :
    G.val.map (openChartInclusion B S hS F U ((chartScheme U).basicOpen g)).op s = 0 ↔
      ∃ k : ℕ, (g ^ k) • s = 0 := by
  let _ := chartAlgebra (hF := hF)
    (openChartInclusion B S hS F U ((chartScheme U).basicOpen g))
  let _ := chartSectionsModule G
    (openChartInclusion B S hS F U ((chartScheme U).basicOpen g))
  have := isLocalizedModule_chartRestrictLinear_openChart_basicOpen B S hS hF G hG U hU g
  refine Iff.trans (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
    (chartRestrictLinear G
      (openChartInclusion B S hS F U ((chartScheme U).basicOpen g)))) ?_
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨⟨g ^ k, k, rfl⟩, hk⟩⟩
  rintro ⟨⟨_, k, rfl⟩, ht⟩
  exact ⟨k, ht⟩

/-- If `I` cuts out the preimage of `T`, the basic opens of its elements avoid this preimage. -/
private theorem pointsMap_openChartInclusion_basicOpen_notMem {T : Set (points B S hS F)}
    (U : SmallEtale B S hS F) {I : Ideal (chartRing B S hS F hF U)}
    (hI : chartPointsMap U ⁻¹' T =
      (chartScheme U).zeroLocus (U := ⊤) (I : Set (chartRing B S hS F hF U)))
    {g : chartRing B S hS F hF U} (hg : g ∈ I)
    (y : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj
        (openChart B S hS F U ((chartScheme U).basicOpen g))))) :
    pointsMap B S hS _ (yoneda.map ((SmallEtale.toOver B S hS F).map
        (openChartInclusion B S hS F U ((chartScheme U).basicOpen g)))) y ∉
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj U)) U.1.hom ⁻¹' T := by
  intro hmem
  have hx : pointsMap B S hS _ (yoneda.map ((SmallEtale.toOver B S hS F).map
      (openChartInclusion B S hS F U ((chartScheme U).basicOpen g)))) y ∈
      schemePointsHomeomorph B S hS ((SmallEtale.toOver B S hS F).obj U) ⁻¹'
        ((chartScheme U).basicOpen g : Set (chartScheme U)) := by
    rw [← range_pointsMap_openChartInclusion B S hS U ((chartScheme U).basicOpen g)]
    exact Set.mem_range_self y
  have hTmem : chartPointsMap U (schemePointsHomeomorph B S hS
      ((SmallEtale.toOver B S hS F).obj U) (pointsMap B S hS _
        (yoneda.map ((SmallEtale.toOver B S hS F).map
          (openChartInclusion B S hS F U ((chartScheme U).basicOpen g)))) y)) ∈ T := by
    rwa [chartPointsMap_schemePointsHomeomorph]
  exact (Scheme.mem_zeroLocus_iff _ _ _).mp ((Set.ext_iff.mp hI _).mp hTmem) g hg hx

/-- If `I` cuts out the preimage of `T`, a point outside it lies in the basic open of an element of
`I`. -/
private theorem exists_mem_basicOpen_of_pointsMap_notMem {T : Set (points B S hS F)}
    (U : SmallEtale B S hS F) {I : Ideal (chartRing B S hS F hF U)}
    (hI : chartPointsMap U ⁻¹' T =
      (chartScheme U).zeroLocus (U := ⊤) (I : Set (chartRing B S hS F hF U)))
    (x : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj U)))
    (hx : pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj U)) U.1.hom x ∉ T) :
    ∃ g ∈ (I : Set (chartRing B S hS F hF U)),
      schemePointsHomeomorph B S hS ((SmallEtale.toOver B S hS F).obj U) x ∈
        (chartScheme U).basicOpen g := by
  by_contra hno
  apply hx
  have hzl : schemePointsHomeomorph B S hS ((SmallEtale.toOver B S hS F).obj U) x ∈
      (chartScheme U).zeroLocus (U := ⊤) (I : Set (chartRing B S hS F hF U)) :=
    (Scheme.mem_zeroLocus_iff _ _ _).mpr fun f hf hxf ↦ hno ⟨f, hf, hxf⟩
  have hmem := (Set.ext_iff.mp hI _).mpr hzl
  rwa [Set.mem_preimage, chartPointsMap_schemePointsHomeomorph] at hmem

/-- A section supported in `T` vanishes on the basic opens of the elements of an ideal cutting out
the preimage of `T`. -/
private theorem map_openChartInclusion_basicOpen_eq_zero {G : Modules.{u, u} B S hS F hF}
    {T : Set (points B S hS F)} {U : SmallEtale B S hS F} {I : Ideal (chartRing B S hS F hF U)}
    (hI : chartPointsMap U ⁻¹' T =
      (chartScheme U).zeroLocus (U := ⊤) (I : Set (chartRing B S hS F hF U)))
    {g : chartRing B S hS F hF U} (hg : g ∈ I) {s : G.val.obj (op U)}
    (hs : SectionSupportedIn B S hS F hF T G U s) :
    G.val.map (openChartInclusion B S hS F U ((chartScheme U).basicOpen g)).op s = 0 := by
  refine (largestOpenZeroLocus_restrict_iff B S hS F (moduleAddSheaf B S hS F hF G) U s _
    (openChartInclusion B S hS F U ((chartScheme U).basicOpen g))).2 ?_
  intro y
  by_contra hcon
  exact pointsMap_openChartInclusion_basicOpen_notMem B S hS hF U hI hg y (hs hcon)

/-- Let `T` be a set of points of an algebraic space `F` and `I` a finitely generated ideal of the
functions on an affine étale chart `U` whose zero locus is the preimage of `T`. A section over `U`
of a quasi-coherent module is supported in `T` if and only if a power of `I` annihilates it. -/
@[stacks 0859 "part (2): the supported sections over an affine chart are the ideal-power torsion"]
theorem sectionSupportedIn_iff_exists_pow_le_annihilator
    (G : Modules.{u, u} B S hS F hF) (hG : G.IsQuasicoherentOnSite)
    (T : Set (points B S hS F)) (U : SmallEtale B S hS F) (hU : IsAffine (chartScheme U))
    {I : Ideal (chartRing B S hS F hF U)} (hIfg : I.FG)
    (hI : chartPointsMap U ⁻¹' T =
      (chartScheme U).zeroLocus (U := ⊤) (I : Set (chartRing B S hS F hF U)))
    (s : G.val.obj (op U)) :
    SectionSupportedIn B S hS F hF T G U s ↔ ∃ n : ℕ, ∀ a ∈ I ^ n, a • s = 0 := by
  have hcart : IsCartesianOnAffineCharts G :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF G hG
  set J : Ideal (chartRing B S hS F hF U) := (Submodule.span _ {s}).annihilator
  have hJmem : ∀ a : chartRing B S hS F hF U, a ∈ J ↔ a • s = 0 :=
    Submodule.mem_annihilator_span_singleton _
  constructor
  · intro hs
    have hrad : I ≤ J.radical := fun g hg ↦
      ((chartRestrictLinear_openChart_basicOpen_eq_zero_iff B S hS hF G hcart U hU g s).mp
        (map_openChartInclusion_basicOpen_eq_zero B S hS hF hI hg hs)).imp
          fun k hk ↦ (hJmem (g ^ k)).mpr hk
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad hIfg
    exact ⟨n, fun a ha ↦ (hJmem a).mp (hn ha)⟩
  · rintro ⟨n, hn⟩ x hx
    by_contra hcon
    obtain ⟨g, hg, hxg⟩ := exists_mem_basicOpen_of_pointsMap_notMem B S hS hF U hI x hcon
    have hzero : G.val.map (openChartInclusion B S hS F U
        ((chartScheme U).basicOpen g)).op s = 0 :=
      (chartRestrictLinear_openChart_basicOpen_eq_zero_iff
        B S hS hF G hcart U hU g s).mpr ⟨n, hn _ (Ideal.pow_mem_pow hg n)⟩
    obtain ⟨y, hy⟩ : x ∈ Set.range (pointsMap B S hS _ (yoneda.map
        ((SmallEtale.toOver B S hS F).map (openChartInclusion B S hS F U
          ((chartScheme U).basicOpen g))))) := by
      rwa [range_pointsMap_openChartInclusion B S hS U ((chartScheme U).basicOpen g)]
    exact hx ⟨openChart B S hS F U ((chartScheme U).basicOpen g),
      openChartInclusion B S hS F U ((chartScheme U).basicOpen g), hzero, y, hy⟩

end Torsion

/-- The preimage of the zero locus of an ideal is the zero locus of the ideal it generates. -/
private theorem preimage_zeroLocus_ideal_map {X Y : Scheme.{u}} (φ : Y ⟶ X) (J : Ideal Γ(X, ⊤)) :
    φ ⁻¹' X.zeroLocus (U := ⊤) (J : Set Γ(X, ⊤)) =
      Y.zeroLocus (U := ⊤) ((Ideal.map φ.appTop.hom J : Ideal Γ(Y, ⊤)) : Set Γ(Y, ⊤)) := by
  rw [Scheme.preimage_zeroLocus]
  exact (Scheme.zeroLocus_span _ _).symm

/-! ### Torsion and flat base change -/

/-- The map `x ↦ (a i • x)` on a base change. -/
private theorem piRight_lTensor_pi_lsmul {A A' M ι : Type*} [CommRing A] [CommRing A']
    [Algebra A A'] [AddCommGroup M] [Module A M] [Fintype ι] [DecidableEq ι] (a : ι → A)
    (z : TensorProduct A A' M) (i : ι) :
    TensorProduct.piRight A A A' (fun _ : ι ↦ M)
      (LinearMap.lTensor A' (LinearMap.pi fun i ↦ LinearMap.lsmul A M (a i)) z) i = a i • z := by
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    rw [LinearMap.lTensor_tmul, TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
    exact TensorProduct.tmul_smul (a i) b x
  | add z w hz hw => rw [map_add, map_add, Pi.add_apply, hz, hw, smul_add]

/-- Let `A'` be flat over `A`, let `I` be a finitely generated ideal of `A` and let the submodule
`P` of `M` contain the elements that `I ^ n` annihilates. Then the elements of `A' ⊗ M` that
`I ^ n` annihilates come from `A' ⊗ P`. -/
private theorem mem_range_lTensor_of_pow_smul_eq_zero
    {A : Type u} [CommRing A] {A' : Type u} [CommRing A'] [Algebra A A']
    [Module.Flat A A'] {M : Type u} [AddCommGroup M] [Module A M]
    (P : Submodule A M) {I : Ideal A} (hIfg : I.FG) {n : ℕ}
    (hP : ∀ x : M, (∀ a ∈ I ^ n, a • x = 0) → x ∈ P)
    (y : TensorProduct A A' M) (hy : ∀ a ∈ I ^ n, a • y = 0) :
    y ∈ LinearMap.range (LinearMap.lTensor A' P.subtype) := by
  classical
  obtain ⟨s, hs⟩ := hIfg.pow (n := n)
  let φ : M →ₗ[A] (s → M) := LinearMap.pi fun i ↦ LinearMap.lsmul A M i.1
  have hker : LinearMap.ker φ ≤ P := by
    intro x hx
    have hspan : I ^ n ≤ (Submodule.span A {x}).annihilator := by
      rw [← hs, Ideal.span_le]
      exact fun a ha ↦ (Submodule.mem_annihilator_span_singleton _ _).mpr
        (congrFun (LinearMap.mem_ker.mp hx) ⟨a, ha⟩)
    exact hP x fun a ha ↦ (Submodule.mem_annihilator_span_singleton _ _).mp (hspan ha)
  have hzero : LinearMap.lTensor A' φ y = 0 := by
    refine (TensorProduct.piRight A A A' (fun _ : s ↦ M)).injective (funext fun i ↦ ?_)
    rw [map_zero]
    exact (piRight_lTensor_pi_lsmul (fun i : s ↦ i.1) y i).trans
      (hy i.1 (hs ▸ Ideal.subset_span i.2))
  obtain ⟨z, hz⟩ :=
    (Module.Flat.lTensor_exact A' (LinearMap.exact_subtype_ker_map φ) y).mp hzero
  exact ⟨LinearMap.lTensor A' (Submodule.inclusion hker) z, by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]; exact hz⟩

/-- The image of `I` under `f` to the power `n` annihilates `x` if and only if the image of `I ^ n`
does. -/
private theorem forall_mem_map_pow_smul_eq_zero_iff {A A' M : Type*} [CommRing A] [CommRing A']
    [AddCommGroup M] [Module A' M] (f : A →+* A') (I : Ideal A) (n : ℕ) (x : M) :
    (∀ b ∈ Ideal.map f I ^ n, b • x = 0) ↔ ∀ a ∈ I ^ n, f a • x = 0 := by
  simp_rw [← Submodule.mem_annihilator_span_singleton, ← Ideal.map_pow]
  exact Ideal.map_le_iff_le_comap (K := (Submodule.span A' {x}).annihilator)

/-! ### Quasi-coherence of the supported sections -/

section Quasicoherent

attribute [local instance] pointTopology

/-- The map on points of a chart over `U` factors through that of `U`. -/
theorem chartPointsMap_comp {U V : SmallEtale B S hS F} (g : V ⟶ U) (x : chartScheme V) :
    chartPointsMap V x =
      chartPointsMap U
        (((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map g)) x) := by
  have hconj := congrFun (pointsMap_yoneda_eq_conj B S hS ((SmallEtale.toOver B S hS F).map g))
      ((schemePointsHomeomorph B S hS ((SmallEtale.toOver B S hS F).obj V)).symm x)
  rw [Function.comp_apply, Function.comp_apply, Homeomorph.apply_symm_apply] at hconj
  exact (pointsMap_chart_hom B S hS F g
      ((schemePointsHomeomorph B S hS ((SmallEtale.toOver B S hS F).obj V)).symm x)).symm.trans
    (congrArg (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS F).obj U)) U.obj.hom)
      hconj)

/-- If an ideal cuts out `T` on a chart, its image cuts out `T` on every chart over it. -/
theorem preimage_chartPointsMap_eq_zeroLocus_map {T : Set (points B S hS F)}
    {U V : SmallEtale B S hS F} (g : V ⟶ U) (I : Ideal (chartRing B S hS F hF U))
    (hI : chartPointsMap U ⁻¹' T =
      (chartScheme U).zeroLocus (U := ⊤) (I : Set (chartRing B S hS F hF U))) :
    chartPointsMap V ⁻¹' T =
      (chartScheme V).zeroLocus (U := ⊤)
        ((Ideal.map (chartRestrict (hF := hF) g) I : Ideal (chartRing B S hS F hF V)) :
          Set (chartRing B S hS F hF V)) := by
  have hpre : chartPointsMap V ⁻¹' T =
      ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map g)) ⁻¹'
        (chartPointsMap U ⁻¹' T) :=
    Set.ext fun x ↦ Iff.of_eq (congrArg (fun p ↦ p ∈ T) (chartPointsMap_comp B S hS g x))
  rw [hpre, hI]
  exact preimage_zeroLocus_ideal_map
    ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map g)) I

/-- If the ideal `I` cuts out `T` on the chart `U`, a section over an affine chart over `U` is
supported in `T` if and only if the restriction of a power of `I` annihilates it. -/
private theorem mem_supportedSectionsSubmodule_iff_exists_pow (G : Modules.{u, u} B S hS F hF)
    (hG : G.IsQuasicoherentOnSite) {T : Set (points B S hS F)} {U V : SmallEtale B S hS F}
    (hV : IsAffine (chartScheme V)) (g : V ⟶ U) {I : Ideal (chartRing B S hS F hF U)}
    (hIfg : I.FG) (hI : chartPointsMap U ⁻¹' T =
      (chartScheme U).zeroLocus (U := ⊤) (I : Set (chartRing B S hS F hF U)))
    (x : G.val.obj (op V)) :
    x ∈ (supportedSectionsSubmodule B S hS F hF T G).toSubmodule.obj (op V) ↔
      ∃ n : ℕ, ∀ a ∈ I ^ n, chartRestrict (hF := hF) g a • x = 0 :=
  (mem_supportedSectionsSubmodule_iff B S hS F hF T G V x).trans <|
    (sectionSupportedIn_iff_exists_pow_le_annihilator B S hS hF G hG T V hV (hIfg.map _)
      (preimage_chartPointsMap_eq_zeroLocus_map B S hS hF g I hI) x).trans <|
      exists_congr fun n ↦
        forall_mem_map_pow_smul_eq_zero_iff (chartRestrict (hF := hF) g) I n x

/-- The base change map of the submodule of supported sections is bijective for a morphism of
affine étale charts. -/
theorem bijective_sectionsBaseChange_supportedSectionsSubmodule
    (G : Modules.{u, u} B S hS F hF) (hG : G.IsQuasicoherentOnSite)
    {T : Set (points B S hS F)} (hT : IsClosed T) {O : Subfunctor F}
    (hO : IsOpenSubspace B S hS O)
    (hOT : Set.range (pointsMap B S hS O.toFunctor O.ι) = Tᶜ)
    (hOqc : IsQuasiCompact B S hS O.ι) {U V : SmallEtale B S hS F}
    (hU : IsAffine (chartScheme U)) (hV : IsAffine (chartScheme V)) (g : V ⟶ U) :
    Function.Bijective (sectionsBaseChange
      (supportedSectionsSubmodule B S hS F hF T G).toSheafOfModules g) := by
  let N := supportedSectionsSubmodule B S hS F hF T G
  let _ := chartAlgebra (hF := hF) g
  let _ := chartSectionsModule G g
  have hflat : Module.Flat (chartRing B S hS F hF U) (chartRing B S hS F hF V) :=
    flat_chartRestrict_of_isAffine g hU hV
  have hGbij : Function.Bijective (sectionsBaseChange G g) :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF G hG U V hU hV g
  obtain ⟨I, hIfg, hI⟩ : ∃ I : Ideal (chartRing B S hS F hF U), I.FG ∧
      chartPointsMap U ⁻¹' T =
        (chartScheme U).zeroLocus (U := ⊤) (I : Set (chartRing B S hS F hF U)) :=
    exists_fg_ideal_zeroLocus_eq_preimage_chartPointsMap hF hT hO hOT hOqc U hU
  have hinjι (W) : Function.Injective (N.ι.val.app (op W)) :=
    fun _ _ hab ↦ Subtype.val_injective hab
  refine ⟨injective_sectionsBaseChange_of_injective_app N.ι g
    (flat_chartRestrict_of_isAffine g hU hV) (fun _ _ hab ↦ hinjι U hab) hGbij, fun t ↦ ?_⟩
  obtain ⟨n, hn⟩ := (mem_supportedSectionsSubmodule_iff_exists_pow B S hS hF G hG hV g hIfg hI
    (N.ι.val.app (op V) t)).mp t.2
  obtain ⟨y, hy⟩ := hGbij.2 (N.ι.val.app (op V) t)
  have hytors : ∀ a ∈ I ^ n, a • y = 0 := fun a ha ↦ hGbij.1 (by
    rw [map_zero, ← algebraMap_smul (chartRing B S hS F hF V) a y, map_smul, hy]
    exact hn a ha)
  obtain ⟨z, hz⟩ := mem_range_lTensor_of_pow_smul_eq_zero (N.toSubmodule.obj (op U)) hIfg
    (fun x hx ↦ (mem_supportedSectionsSubmodule_iff B S hS F hF T G U x).mpr
      ((sectionSupportedIn_iff_exists_pow_le_annihilator B S hS hF G hG T U hU hIfg hI x).mpr
        ⟨n, hx⟩)) y hytors
  refine ⟨z, hinjι V ?_⟩
  rw [app_sectionsBaseChange N.ι g z, ← hy]
  exact congrArg (sectionsBaseChange G g) hz

/-- Let `T ⊆ |F|` be closed with complement the points of an open subspace with quasi-compact
inclusion, and let `G` be a quasi-coherent module. The submodule of the sections of `G` supported
in `T` is quasi-coherent. -/
@[stacks 0859 "part (3): the subsheaf of sections supported on T is quasi-coherent"]
theorem isQuasicoherentOnSite_supportedSectionsSubmodule
    (G : Modules.{u, u} B S hS F hF) (hG : G.IsQuasicoherentOnSite)
    {T : Set (points B S hS F)} (hT : IsClosed T) {O : Subfunctor F}
    (hO : IsOpenSubspace B S hS O)
    (hOT : Set.range (pointsMap B S hS O.toFunctor O.ι) = Tᶜ)
    (hOqc : IsQuasiCompact B S hS O.ι) :
    (supportedSectionsSubmodule B S hS F hF T G).toSheafOfModules.IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS F hF _).mpr
    fun _ _ hU hV g ↦
      bijective_sectionsBaseChange_supportedSectionsSubmodule B S hS hF G hG hT hO hOT hOqc
        hU hV g

end Quasicoherent

end AlgebraicGeometry.Space
