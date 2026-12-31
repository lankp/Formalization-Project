/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartComponentDetermination.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartSchemeModuleSectionsNaturality
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitChartTransport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentHomColimitInjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartIdealSupportUnitLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.ExtensionByZeroQuasiCompact

/-!
# The components of a morphism over a chart, over the complement of `V(ℐ)`

Let `ℐ` be a sheaf of ideals on an algebraic space `X`, `U = X ∖ V(ℐ)`, and `𝒢`, `ℱ` modules on `X`.
Let `α` be a morphism of the restrictions of two modules to the slice at a chart `W` of `X`, the
first module quasi-coherent.  If the components of `α` at the opens of the scheme of `W` that miss
the support of the ideal belong to a family on the charts of `U` that is compatible with
restriction, then so do its components at all charts of `U` over `W`.

## Main definitions

* `ChartFamily`, `ChartFamily.IsNatural`: a family of maps on sections over the charts of `U`, and
  its compatibility with restriction.
* `idealPowChartFamily`: the family given by `ℐᵏ𝒢 ⟶ 𝒢` and `θ : 𝒢|_U ⟶ ℱ|_U`.

## Main results

* `exists_affineOpens_le_preimage`: affine neighbourhoods adapted to a morphism of charts.
* `val_app_eq_of_pc_eq`: the determination of the components.
* `chartAlpha_val_app_eq_homOnChart`: its case for `chartAlpha`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (I : IdealSheaves B S hS X.1 X.2)

/-! ### A chart of the open complement lies off the support -/

variable (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)

/-- The scheme of a chart of `U = X ∖ V(ℐ)` misses the support of the ideal. -/
theorem mem_support_compl_of_pc_eq
    {P : SmallEtale B S hS (idealComplement B S hS X I).1} {Z : SmallEtale B S hS X.1}
    (hP : pc B S hS X I P = Z) (x : chartScheme Z) :
    x ∈ ((idealSheafDataOfChart B S hS X I hIc Z).support.compl : (chartScheme Z).Opens) := by
  subst hP
  refine mem_support_compl_of_mem_chartUnitLocusPreimage B S hS X I hIc _ x ?_
  exact (mem_chartUnitLocusPreimage_iff_pointsMap B S hS X I _ x).2
    (mem_idealUnitLocus_pc B S hS X I P _)

/-! ### The affine cover of a chart of the open complement over a chart -/

/-- Let `h : Z ⟶ W` be a morphism of charts with `Z` a chart of `U`.  Every point of the scheme of
`Z` has an affine neighbourhood that maps into an affine open of the scheme of `W` that misses the
support. -/
theorem exists_affineOpens_le_preimage
    {P : SmallEtale B S hS (idealComplement B S hS X I).1} {Z W : SmallEtale B S hS X.1}
    (hP : pc B S hS X I P = Z) (h : Z ⟶ W) (x : chartScheme Z) :
    ∃ (V : (chartScheme W).affineOpens) (Ω : (chartScheme Z).affineOpens),
      V.1 ≤ ((idealSheafDataOfChart B S hS X I hIc W).support.compl :
          (chartScheme W).Opens) ∧
        x ∈ Ω.1 ∧ Ω.1 ≤ chartSchemeMap h ⁻¹ᵁ V.1 := by
  have hx : x ∈ chartSchemeMap h ⁻¹ᵁ
      ((idealSheafDataOfChart B S hS X I hIc W).support.compl : (chartScheme W).Opens) :=
    (support_compl_idealSheafDataOfChart B S hS X I hIc h).le
      (mem_support_compl_of_pc_eq B S hS X I hIc hP x)
  obtain ⟨V, hVmem, hxV, hVle⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (chartScheme W).isBasis_affineOpens
      (show (chartSchemeMap h).base x ∈
        ((idealSheafDataOfChart B S hS X I hIc W).support.compl :
          (chartScheme W).Opens) from hx)
  obtain ⟨Ω, hΩmem, hxΩ, hΩle⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (chartScheme Z).isBasis_affineOpens
      (show x ∈ chartSchemeMap h ⁻¹ᵁ V from hxV)
  exact ⟨⟨V, hVmem⟩, ⟨Ω, hΩmem⟩, hVle, hxΩ, hΩle⟩

/-! ### The component determination -/

/-- An `𝒪_X`-module, as a sheaf of modules over `structureRingSheaf`. -/
abbrev asStructureSheafModule (M : Modules.{u, u} B S hS X.1 X.2) :
    SheafOfModules.{u} (structureRingSheaf B S hS X) := M

variable (N₁ N₂ : SheafOfModules.{u} (structureRingSheaf B S hS X))

/-- A family of maps from the sections of `N₁` to those of `N₂` over the charts of `U = X ∖ V(ℐ)`.
-/
abbrev ChartFamily : Type _ :=
  ∀ (P : SmallEtale B S hS (idealComplement B S hS X I).1) (Q : SmallEtale B S hS X.1),
    pc B S hS X I P = Q → (N₁.val.obj (op Q) ⟶ N₂.val.obj (op Q))

/-- The family commutes with restriction. -/
def ChartFamily.IsNatural (τ : ChartFamily B S hS X I N₁ N₂) : Prop :=
  ∀ (P' P : SmallEtale B S hS (idealComplement B S hS X I).1)
    (Q' Q : SmallEtale B S hS X.1) (hP' : pc B S hS X I P' = Q')
    (hP : pc B S hS X I P = Q) (m : Q' ⟶ Q) (x : N₁.val.obj (op Q)),
      (τ P' Q' hP').hom (N₁.val.map m.op x) = N₂.val.map m.op ((τ P Q hP).hom x)

/-- The component of `α` agrees with the family on the restrictions of sections from the larger
chart. -/
theorem val_app_eq_of_map {W : SmallEtale B S hS X.1} (α : N₁.over W ⟶ N₂.over W)
    (τ : ChartFamily B S hS X I N₁ N₂) (hτ : ChartFamily.IsNatural B S hS X I N₁ N₂ τ)
    (hbase : ∀ (V : (chartScheme W).Opens)
      (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc W).support.compl :
        (chartScheme W).Opens))
      (y : N₁.val.obj (op (openChart B S hS X.1 W V))),
        (α.val.app (op (Over.mk (openChartInclusion B S hS X.1 W V)))).hom y =
          (τ (idealComplementChart B S hS X I hIc W V hV) (openChart B S hS X.1 W V)
            (pc_idealComplementChart B S hS X I hIc W V hV)).hom y)
    {Z : SmallEtale B S hS X.1} (h : Z ⟶ W)
    {V : (chartScheme W).Opens} {Ω : (chartScheme Z).Opens}
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc W).support.compl : (chartScheme W).Opens))
    (hΩV : Ω ≤ chartSchemeMap h ⁻¹ᵁ V)
    (P' : SmallEtale B S hS (idealComplement B S hS X I).1)
    (hP' : pc B S hS X I P' = openChart B S hS X.1 Z Ω)
    (z : N₁.val.obj (op (openChart B S hS X.1 W V))) :
    (α.val.app (op (Over.mk (openChartInclusion B S hS X.1 Z Ω ≫ h)))).hom
        (N₁.val.map
          (openChartHomOfLE B S hS X.1 Z hΩV ≫ openChartRestrict B S hS X.1 h V).op z) =
      (τ P' (openChart B S hS X.1 Z Ω) hP').hom
        (N₁.val.map
          (openChartHomOfLE B S hS X.1 Z hΩV ≫ openChartRestrict B S hS X.1 h V).op z) := by
  let f := openChartHomOfLE B S hS X.1 Z hΩV ≫ openChartRestrict B S hS X.1 h V
  have hα' := PresheafOfModules.naturality_apply α.val
    (Over.homMk f
      (openChartHomOfLE_comp_openChartRestrict_comp_openChartInclusion
        B S hS X.1 h V hΩV) :
      Over.mk (openChartInclusion B S hS X.1 Z Ω ≫ h) ⟶
        Over.mk (openChartInclusion B S hS X.1 W V)).op z
  exact hα'.trans ((congrArg (fun w ↦ N₂.val.map f.op w) (hbase V hV z)).trans
    (hτ P' (idealComplementChart B S hS X I hIc W V hV) (openChart B S hS X.1 Z Ω)
      (openChart B S hS X.1 W V) hP' (pc_idealComplementChart B S hS X I hIc W V hV)
      f z).symm)

/-- The component of `α` agrees with the family over an affine open that maps into an affine open
that misses the support. -/
theorem val_app_eq_of_affineOpens (hN₁ : N₁.IsQuasicoherentOnSite)
    {W : SmallEtale B S hS X.1} (α : N₁.over W ⟶ N₂.over W)
    (τ : ChartFamily B S hS X I N₁ N₂) (hτ : ChartFamily.IsNatural B S hS X I N₁ N₂ τ)
    (hbase : ∀ (V : (chartScheme W).Opens)
      (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc W).support.compl :
        (chartScheme W).Opens))
      (y : N₁.val.obj (op (openChart B S hS X.1 W V))),
        (α.val.app (op (Over.mk (openChartInclusion B S hS X.1 W V)))).hom y =
          (τ (idealComplementChart B S hS X I hIc W V hV) (openChart B S hS X.1 W V)
            (pc_idealComplementChart B S hS X I hIc W V hV)).hom y)
    {Z : SmallEtale B S hS X.1} (h : Z ⟶ W)
    {V : (chartScheme W).Opens} {Ω : (chartScheme Z).Opens}
    (hVaff : IsAffineOpen V) (hΩaff : IsAffineOpen Ω)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc W).support.compl : (chartScheme W).Opens))
    (hΩV : Ω ≤ chartSchemeMap h ⁻¹ᵁ V)
    (P' : SmallEtale B S hS (idealComplement B S hS X I).1)
    (hP' : pc B S hS X I P' = openChart B S hS X.1 Z Ω)
    (y : (N₁.over W).val.obj (op (Over.mk (openChartInclusion B S hS X.1 Z Ω ≫ h)))) :
    (α.val.app (op (Over.mk (openChartInclusion B S hS X.1 Z Ω ≫ h)))).hom y =
      (τ P' (openChart B S hS X.1 Z Ω) hP').hom y := by
  let f := openChartHomOfLE B S hS X.1 Z hΩV ≫ openChartRestrict B S hS X.1 h V
  let _ := chartAlgebra (hF := X.2) f
  let _ := chartSectionsModule N₁ f
  have _ := chartSections_isScalarTower N₁ f
  have hspan := (surjective_sectionsBaseChange_iff N₁ f).1
    (bijective_sectionsBaseChange_openChartRestrict B S hS X.1 X.2 N₁ hN₁ h
      hVaff hΩaff hΩV).2
  have hspan' : Submodule.span
      (↑(((structureRingSheaf B S hS X).over W).obj.obj
        (op (Over.mk (openChartInclusion B S hS X.1 Z Ω ≫ h)))))
      (Set.range (fun w : ((N₁.over W).val.obj
            (op (Over.mk (openChartInclusion B S hS X.1 W V))) : Type u) =>
          N₁.val.map f.op w) :
        Set ((N₁.over W).val.obj
          (op (Over.mk (openChartInclusion B S hS X.1 Z Ω ≫ h))) : Type u)) = ⊤ := hspan
  have hy := hspan'.ge (Submodule.mem_top (x := y))
  induction hy using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      exact val_app_eq_of_map B S hS X I hIc N₁ N₂ α τ hτ hbase h hV hΩV P' hP' w
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add x₁ x₂ _ _ ih₁ ih₂ =>
      refine (map_add _ x₁ x₂).trans (Eq.trans ?_ (map_add _ x₁ x₂).symm)
      exact congrArg₂ (fun p q ↦ p + q) ih₁ ih₂
  | smul b x _ ih =>
      refine (map_smul _ b x).trans (Eq.trans ?_ (map_smul _ b x).symm)
      exact congrArg (fun z ↦ b • z) ih

/-- Let `α` be a morphism of the restrictions of `N₁` and `N₂` to the slice at `W`, with `N₁`
quasi-coherent, and `τ` a natural family.  If they agree at the opens of the scheme of `W` that miss
the support, then they agree at every chart of `U` over `W`. -/
theorem val_app_eq_of_pc_eq (hN₁ : N₁.IsQuasicoherentOnSite)
    {W : SmallEtale B S hS X.1} (α : N₁.over W ⟶ N₂.over W)
    (τ : ChartFamily B S hS X I N₁ N₂) (hτ : ChartFamily.IsNatural B S hS X I N₁ N₂ τ)
    (hbase : ∀ (V : (chartScheme W).Opens)
      (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc W).support.compl :
        (chartScheme W).Opens))
      (y : N₁.val.obj (op (openChart B S hS X.1 W V))),
        (α.val.app (op (Over.mk (openChartInclusion B S hS X.1 W V)))).hom y =
          (τ (idealComplementChart B S hS X I hIc W V hV) (openChart B S hS X.1 W V)
            (pc_idealComplementChart B S hS X I hIc W V hV)).hom y)
    {P : SmallEtale B S hS (idealComplement B S hS X I).1} {Z : SmallEtale B S hS X.1}
    (hP : pc B S hS X I P = Z) (h : Z ⟶ W) (y : N₁.val.obj (op Z)) :
    (α.val.app (op (Over.mk h))).hom y = (τ P Z hP).hom y := by
  choose V Ω hV hxΩ hΩV using fun x : chartScheme Z ↦
    exists_affineOpens_le_preimage B S hS X I hIc hP h x
  have hcov : ⨆ x, (Ω x).1 = ⊤ := by
    refine eq_top_iff.2 fun z _ ↦ ?_
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨z, hxΩ z⟩
  refine (Presieve.isSeparatedFor_iff_generate.2
    (DCAG.SheafOfModules.isSeparated_presheaf N₂ _
      (ofArrows_openChartInclusion_mem_topology B S hS X.1 Z
        (fun x ↦ (Ω x).1) hcov))).ext ?_
  rintro Y g ⟨x⟩
  obtain ⟨P'', hP''⟩ := exists_pc_eq B S hS X I
    (openChartInclusion B S hS X.1 Z (Ω x).1 ≫ eqToHom hP.symm)
  have hαn := PresheafOfModules.naturality_apply α.val
    (Over.homMk (openChartInclusion B S hS X.1 Z (Ω x).1) rfl :
      Over.mk (openChartInclusion B S hS X.1 Z (Ω x).1 ≫ h) ⟶ Over.mk h).op y
  have haff := val_app_eq_of_affineOpens B S hS X I hIc N₁ N₂ hN₁ α τ hτ hbase h
    (V x).2 (Ω x).2 (hV x) (hΩV x) P'' hP''
    (N₁.val.map (openChartInclusion B S hS X.1 Z (Ω x).1).op y)
  have hτn := hτ P'' P (openChart B S hS X.1 Z (Ω x).1) Z hP'' hP
    (openChartInclusion B S hS X.1 Z (Ω x).1) y
  exact hαn.symm.trans (haff.trans hτn)

/-! ### The component determination for the transport of `θ` -/

variable (G F : Modules.{u, u} B S hS X.1 X.2)
    (θ : (restrictToIdealComplement B S hS X I).obj G ⟶
      (restrictToIdealComplement B S hS X I).obj F)

/-- The family given by the inclusion `ℐᵏ𝒢 ⟶ 𝒢` followed by `θ`. -/
def idealPowChartFamily (k : ℕ) :
    ChartFamily B S hS X I (idealPowModule I k G) F :=
  fun _ Q hP ↦
    (idealPowModuleι I k G).val.app (op Q) ≫ homOnChart B S hS X I G F θ hP

/-- The family `idealPowChartFamily` commutes with restriction. -/
theorem isNatural_idealPowChartFamily (k : ℕ) :
    ChartFamily.IsNatural B S hS X I (idealPowModule I k G) F
      (idealPowChartFamily B S hS X I G F θ k) := by
  intro P' P Q' Q hP' hP m x
  obtain ⟨l, hl⟩ := exists_pcMap_eq_of_pc_eq B S hS X I hP' hP m
  have hι := PresheafOfModules.naturality_apply (idealPowModuleι I k G).val m.op x
  have hn := homOnChart_naturality B S hS X I G F θ hP' hP m l hl
    (((idealPowModuleι I k G).val.app (op Q)).hom x)
  refine (DCAG.ModuleCat.comp_hom_apply ((idealPowModuleι I k G).val.app (op Q'))
      (homOnChart B S hS X I G F θ hP') _).trans ?_
  refine Eq.trans ?_ (congrArg (fun z : F.val.obj (op Q) ↦ F.val.map m.op z)
    (DCAG.ModuleCat.comp_hom_apply ((idealPowModuleι I k G).val.app (op Q))
      (homOnChart B S hS X I G F θ hP) x).symm)
  exact (congrArg (fun z : G.val.obj (op Q') ↦
    (homOnChart B S hS X I G F θ hP').hom z) hι).trans hn

/-- Let the components of a morphism `(ℐᵏ𝒢)|_W ⟶ ℱ|_W` at the opens of the scheme of `W` that miss
the support be `ℐᵏ𝒢 ⟶ 𝒢` followed by `θ`.  Then so are its components at the charts of `U` over `W`.
-/
theorem val_app_eq_homOnChart (k : ℕ)
    (hIGq : (idealPowModule I k G).IsQuasicoherentOnSite)
    {W : SmallEtale B S hS X.1}
    (α : (asStructureSheafModule B S hS X (idealPowModule I k G)).over W ⟶
      (asStructureSheafModule B S hS X F).over W)
    (hbase : ∀ (V : (chartScheme W).Opens)
      (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc W).support.compl :
        (chartScheme W).Opens))
      (y : (idealPowModule I k G).val.obj (op (openChart B S hS X.1 W V))),
        (α.val.app (op (Over.mk (openChartInclusion B S hS X.1 W V)))).hom y =
          (complementHomOnChart B S hS X I G F θ hIc W V hV).hom
            (((idealPowModuleι I k G).val.app
              (op (openChart B S hS X.1 W V))).hom y))
    {P : SmallEtale B S hS (idealComplement B S hS X I).1} {Z : SmallEtale B S hS X.1}
    (hP : pc B S hS X I P = Z) (h : Z ⟶ W)
    (y : (idealPowModule I k G).val.obj (op Z)) :
    (α.val.app (op (Over.mk h))).hom y =
      (homOnChart B S hS X I G F θ hP).hom
        (((idealPowModuleι I k G).val.app (op Z)).hom y) :=
  (val_app_eq_of_pc_eq B S hS X I hIc (idealPowModule I k G) F hIGq α
      (idealPowChartFamily B S hS X I G F θ k)
      (isNatural_idealPowChartFamily B S hS X I G F θ k)
      (fun V hV y ↦ (hbase V hV y).trans
        (DCAG.ModuleCat.comp_hom_apply _ _ y).symm) hP h y).trans
    (DCAG.ModuleCat.comp_hom_apply ((idealPowModuleι I k G).val.app (op Z))
      (homOnChart B S hS X I G F θ hP) y)

/-- The morphism `chartAlpha`, for modules over `structureRingSheaf`. -/
abbrev chartAlphaSheaf
    (hN : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A) :
    (asStructureSheafModule B S hS X (idealPowModule I k G)).over A ⟶
      (asStructureSheafModule B S hS X F).over A :=
  chartAlpha B S hS X I hIc G F hN hIq hFq hG A k φ

/-- `val_app_eq_homOnChart` for `chartAlpha`. -/
theorem chartAlpha_val_app_eq_homOnChart
    (hN : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (hbase : ∀ (V : (chartScheme A).Opens)
      (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl :
        (chartScheme A).Opens))
      (y : (idealPowModule I k G).val.obj (op (openChart B S hS X.1 A V))),
        ((chartAlphaSheaf B S hS X I hIc G F hN hIq hFq hG A k φ).val.app
            (op (Over.mk (openChartInclusion B S hS X.1 A V)))).hom y =
          (complementHomOnChart B S hS X I G F θ hIc A V hV).hom
            (((idealPowModuleι I k G).val.app
              (op (openChart B S hS X.1 A V))).hom y))
    {P : SmallEtale B S hS (idealComplement B S hS X I).1} {Z : SmallEtale B S hS X.1}
    (hP : pc B S hS X I P = Z) (h : Z ⟶ A)
    (y : (idealPowModule I k G).val.obj (op Z)) :
    ((chartAlphaSheaf B S hS X I hIc G F hN hIq hFq hG A k φ).val.app
        (op (Over.mk h))).hom y =
      (homOnChart B S hS X I G F θ hP).hom
        (((idealPowModuleι I k G).val.app (op Z)).hom y) :=
  val_app_eq_homOnChart B S hS X I hIc G F θ k
    (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k)
    (chartAlphaSheaf B S hS X I hIc G F hN hIq hFq hG A k φ) hbase hP h y

end AlgebraicGeometry.Space

end
