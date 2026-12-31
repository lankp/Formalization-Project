/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjModuleSheafDegreeZeroMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.DirectSum.RangeGrading
public import Preliminaries.MoreOnAlgebra.Derivation.Extension
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjShiftedSectionModule
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjShiftedSectionScalar
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.BasicOpen
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjLeftGradedTensorGlueChart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjModuleSheafDegreeZero
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeGluing
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative

/-!
# The map from the part of degree zero of a graded module to its sheaf

Let `π : X ⟶ S` be the relative `Proj` of a quasi-coherent graded algebra `𝒜`, `ℳ` a graded
`𝒜`-module with quasi-coherent pieces and `ℳ̃` its sheaf on `X`. There is a canonical map
`π^*ℳ₀ ⟶ ℳ̃`. The adjoint map `ℳ₀ ⟶ π_*ℳ̃` sends a section `m` over an affine open `W` to the
section `m / 1` of `ℳ̃` over `π⁻¹(W)`, which is the chart `Proj 𝒜(W)`.

## Main definitions

* `DCAG.RelativeProj.Situation.degreeZeroSection`: the section `m / 1` of `ℳ̃` over `π⁻¹(W)`.
* `DCAG.RelativeProj.Situation.degreeZeroPushforwardHom`: the map `ℳ₀ ⟶ π_*ℳ̃`.
* `DCAG.RelativeProj.Situation.degreeZeroSheafMap`: the map `π^*ℳ₀ ⟶ ℳ̃`.

## Main results

* `DCAG.RelativeProj.Situation.degreeZeroPushforwardHom_app_apply`: the map `ℳ₀ ⟶ π_*ℳ̃` on the
  sections over an affine open.
* `DCAG.RelativeProj.Situation.chartSectionsIso_hom_degreeZeroSection`: the section `m / 1` on the
  chart.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
* [Stacks Project, Tag 009U](https://stacks.math.columbia.edu/tag/009U)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.ProjModuleComparison DCAG.SheafOfModules DCAG.GradedLocalization
open DCAG.AlgebraicGeometry.ProjStalkGlobalSections

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance] DCAG.RelativeProj.Situation.sectionModuleDecomposition

namespace DCAG.AlgebraicGeometry.ProjStalkGlobalSections

variable {S M σ τ : Type u}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [DirectSum.Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]

omit [DirectSum.Decomposition 𝒨] in
/-- Let `a` and `m` have degree zero. The global section of `M̃` given by `a m` is the product of
the function on `Proj 𝒮` given by `a` with the section given by `m`. -/
theorem degreeZeroToGlobalSections_pullbackDegreeZero (a : 𝒮 0) (m am : 𝒨 0)
    (ham : (am : M) = (a : S) • (m : M)) :
    degreeZeroToGlobalSections 𝒮 𝒨 am =
      DCAG.AlgebraicGeometry.ProjShiftedSections.pullbackDegreeZero 𝒮 a •
        degreeZeroToGlobalSections 𝒮 𝒨 m := by
  refine (associatedModuleSheafSectionsEquiv 𝒮 𝒨 ⊤).injective ?_
  refine Subtype.ext (funext fun x ↦ ?_)
  have hscalar : HomogeneousLocalization.val
      ((DCAG.AlgebraicGeometry.ProjShiftedSections.pullbackDegreeZero 𝒮 a).1 x) =
      algebraMap S (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) (a : S) :=
    DCAG.AlgebraicGeometry.ProjEulerSequence.toSpecZero_appTop_val 𝒮 a x.1
  change LocalizedModule.mk (am : M) (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) =
    HomogeneousLocalization.val
      ((DCAG.AlgebraicGeometry.ProjShiftedSections.pullbackDegreeZero 𝒮 a).1 x) •
      LocalizedModule.mk (m : M) (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl)
  rw [ham, hscalar, algebraMap_smul, LocalizedModule.smul'_mk]

end DCAG.AlgebraicGeometry.ProjStalkGlobalSections

namespace DCAG.RelativeProj.Situation

/-- Equal morphisms of schemes give equal maps on sections. -/
theorem appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

/-- Let `U` be an affine open of `Y`, `φ : Γ(Y, U) ⟶ A` a homomorphism and `g : X ⟶ Spec A`. The
composite `X ⟶ Spec A ⟶ U ⊆ Y` acts on the functions on `U` by `φ` followed by `A ⟶ Γ(X, V)`. -/
private theorem appLE_comp_spec_map_fromSpec {X Y : Scheme.{u}} {A : CommRingCat.{u}}
    {U : Y.Opens} (hU : IsAffineOpen U) (g : X ⟶ Spec A) (φ : Γ(Y, U) ⟶ A) (V : X.Opens)
    (e : V ≤ ((g ≫ Spec.map φ) ≫ hU.fromSpec) ⁻¹ᵁ U) :
    ((g ≫ Spec.map φ) ≫ hU.fromSpec).appLE U V e =
      φ ≫ (Scheme.ΓSpecIso A).inv ≫ g.appLE ⊤ V le_top := by
  have e₁ : V ≤ (g ≫ Spec.map φ) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) := e
  have e₂ : V ≤ (g ≫ Spec.map φ) ⁻¹ᵁ ⊤ := le_top
  calc ((g ≫ Spec.map φ) ≫ hU.fromSpec).appLE U V e
      = hU.fromSpec.app U ≫ (g ≫ Spec.map φ).appLE (hU.fromSpec ⁻¹ᵁ U) V e₁ :=
        Scheme.Hom.comp_appLE _ _ _ _ _
    _ = (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ ((Spec Γ(Y, U)).presheaf.map
          (eqToHom hU.fromSpec_preimage_self).op ≫
          (g ≫ Spec.map φ).appLE (hU.fromSpec ⁻¹ᵁ U) V e₁) := by
        rw [hU.fromSpec_app_self, Category.assoc]
    _ = (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ (g ≫ Spec.map φ).appLE ⊤ V e₂ := by
        rw [Scheme.Hom.map_appLE]
    _ = (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ (Spec.map φ).app ⊤ ≫ g.appLE ⊤ V le_top := by
        exact congrArg (fun k ↦ (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ k) (Scheme.Hom.comp_appLE _ _ _ _ _)
    _ = φ ≫ (Scheme.ΓSpecIso A).inv ≫ g.appLE ⊤ V le_top :=
        (Scheme.ΓSpecIso_inv_naturality_assoc φ _).symm

variable (s : Situation.{u})

/-- The chart over `W` followed by the morphism to the base is `Proj 𝒜(W) ⟶ Spec 𝒜(W)₀ ⟶ W ⊆ S`. -/
theorem relativeProjChart_comp_relativeProjToBase (W : s.base.affineOpens) :
    relativeProjChart s W ≫ relativeProjToBase s =
      Proj.toSpecZero (s.sectionRingGrading W.1) ≫ Spec.map (sectionRingZeroMap s W.1) ≫
        W.2.fromSpec := by
  refine (relativeProjChart_isPullback s W).w.trans ?_
  exact (Category.assoc _ _ _).trans
    (congrArg (fun k ↦ Proj.toSpecZero (s.sectionRingGrading W.1) ≫ k) (Category.assoc _ _ _))

/-- Let `r` be a function on an affine open `W` of the base. Its inverse image on the chart over `W`
is the fraction `r / 1` of degree zero given by the image of `r` in `𝒜(W)₀`. -/
theorem relativeProjToBase_app_relativeProjChart_app (W : s.base.affineOpens) :
    (relativeProjToBase s).app W.1 ≫
        (relativeProjChart s W).app (relativeProjToBase s ⁻¹ᵁ W.1) =
      sectionRingZeroMap s W.1 ≫
        DCAG.AlgebraicGeometry.ProjShiftedSections.degreeZeroPullbackHom
          (s.sectionRingGrading W.1) ≫
        (AlgebraicGeometry.Proj (s.sectionRingGrading W.1)).presheaf.map
          (homOfLE le_top).op := by
  have h₁ : (relativeProjToBase s).app W.1 ≫
        (relativeProjChart s W).app (relativeProjToBase s ⁻¹ᵁ W.1) =
      (relativeProjChart s W ≫ relativeProjToBase s).appLE W.1 _ le_rfl :=
    (Scheme.Hom.comp_appLE _ _ _ _ _).symm
  refine h₁.trans ((appLE_eq_of_eq ((relativeProjChart_comp_relativeProjToBase s W).trans
    (Category.assoc _ _ _).symm) _ _ _).trans
      ((appLE_comp_spec_map_fromSpec W.2 _ _ _ _).trans ?_))
  exact congrArg (fun z ↦ sectionRingZeroMap s W.1 ≫ z) (Category.assoc _ _ _).symm

variable {s} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra)

/-- The inverse image of an affine open `W` of the base is contained in the chart over `W`. -/
theorem preimage_le_opensRange_relativeProjChart (W : s.base.affineOpens) :
    relativeProjToBase s ⁻¹ᵁ W.1 ≤ (relativeProjChart s W).opensRange :=
  (opensRange_relativeProjChart s W).ge

/-- A section of `ℳ₀` over `U` as an element of degree zero of the graded module `Γ(U, ℳ)`. -/
def degreeZeroSectionElem (U : s.base.Opens) (m : (ℳ.piece 0).val.obj (op U)) :
    sectionModuleGrading ℳ U 0 :=
  ⟨DirectSum.of (sectionModulePieces ℳ U) 0 m, mem_sectionModuleGrading_of ℳ U m⟩

/-- The element given by `r • m`, for a function `r` on `U`, is the product of the image of `r` in
`𝒜(U)₀` with the element given by `m`. -/
theorem degreeZeroSectionElem_smul (U : s.base.Opens)
    (r : s.base.ringCatSheaf.obj.obj (op U))
    (m : (ℳ.piece 0).val.obj (op U)) :
    ((degreeZeroSectionElem ℳ U (r • m) : sectionModuleGrading ℳ U 0) : sectionModule ℳ U) =
      ((sectionRingZeroMap s U r : s.sectionRingGrading U 0) : s.sectionRing U) •
        ((degreeZeroSectionElem ℳ U m : sectionModuleGrading ℳ U 0) : sectionModule ℳ U) := by
  have h : ((sectionRingZeroMap s U r : s.sectionRingGrading U 0) : s.sectionRing U) =
      s.sectionRingBaseMap U r :=
    congrArg Subtype.val
      (GradedRing.projZeroRingHom'_apply_coe _ ⟨_, sectionRingBaseMap_mem_zero s U r⟩)
  rw [h]
  exact (sectionRingBaseMap_smul_of ℳ U 0 r m).symm

variable [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

/-- The section `m / 1` of the sheaf on the chart over `W`, over the inverse image of `W`, for a
section `m` of `ℳ₀` over `W`. -/
def degreeZeroChartSection (W : s.base.affineOpens) (m : (ℳ.piece 0).val.obj (op W.1)) :
    ToType ((moduleChart ℳ W).val.obj
      (op (relativeProjChart s W ⁻¹ᵁ (relativeProjToBase s ⁻¹ᵁ W.1)))) :=
  (moduleChart ℳ W).val.map (homOfLE le_top).op
    (degreeZeroToGlobalSections (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1)
      (degreeZeroSectionElem ℳ W.1 m))

/-- The section `m / 1` of `ℳ̃` over `π⁻¹(W)`, for a section `m` of `ℳ₀` over the affine open
`W`. -/
def degreeZeroSection (W : s.base.affineOpens) (m : (ℳ.piece 0).val.obj (op W.1)) :
    ToType ((moduleSheaf ℳ).val.obj (op (relativeProjToBase s ⁻¹ᵁ W.1))) :=
  ((modulesDirectedGlueData ℳ).chartSectionsIso W
    (preimage_le_opensRange_relativeProjChart W)).inv.hom (degreeZeroChartSection ℳ W m)

/-- The inverse image on `π⁻¹(W)` of a function on the affine open `W` of the base, as a scalar for
sheaves of modules. -/
def baseFunction (W : s.base.affineOpens) (r : s.base.ringCatSheaf.obj.obj (op W.1)) :
    ToType ((relativeProj s).ringCatSheaf.obj.obj (op (relativeProjToBase s ⁻¹ᵁ W.1))) :=
  (relativeProjToBase s).app W.1 r

/-- The inverse image on the chart over `W` of a function on the affine open `W` of the base, as a
scalar for sheaves of modules. -/
def chartBaseFunction (W : s.base.affineOpens) (r : s.base.ringCatSheaf.obj.obj (op W.1)) :
    ToType ((AlgebraicGeometry.Proj (s.sectionRingGrading W.1)).ringCatSheaf.obj.obj
      (op (relativeProjChart s W ⁻¹ᵁ (relativeProjToBase s ⁻¹ᵁ W.1)))) :=
  (relativeProjChart s W).app (relativeProjToBase s ⁻¹ᵁ W.1) (baseFunction W r)

omit [∀ (n : ℤ), (ℳ.piece n).IsQuasicoherent] in
/-- On the chart, `(r m) / 1 = r (m / 1)` for a function `r` on `W`. -/
theorem degreeZeroChartSection_smul (W : s.base.affineOpens)
    (r : s.base.ringCatSheaf.obj.obj (op W.1)) (m : (ℳ.piece 0).val.obj (op W.1)) :
    degreeZeroChartSection ℳ W (r • m) =
      chartBaseFunction W r • degreeZeroChartSection ℳ W m := by
  have hfun : chartBaseFunction W r =
      (AlgebraicGeometry.Proj (s.sectionRingGrading W.1)).presheaf.map (homOfLE le_top).op
        (DCAG.AlgebraicGeometry.ProjShiftedSections.degreeZeroPullbackHom
          (s.sectionRingGrading W.1) (sectionRingZeroMap s W.1 r)) :=
    congrArg (fun k ↦ k r) (relativeProjToBase_app_relativeProjChart_app s W)
  have hsec := degreeZeroToGlobalSections_pullbackDegreeZero (s.sectionRingGrading W.1)
    (sectionModuleGrading ℳ W.1) (sectionRingZeroMap s W.1 r) (degreeZeroSectionElem ℳ W.1 m)
    (degreeZeroSectionElem ℳ W.1 (r • m)) (degreeZeroSectionElem_smul ℳ W.1 r m)
  refine (congrArg (fun z ↦ (moduleChart ℳ W).val.map (homOfLE le_top).op z) hsec).trans ?_
  refine (PresheafOfModules.map_smul (moduleChart ℳ W).val (homOfLE le_top).op _ _).trans ?_
  exact congrArg (fun t ↦ t • degreeZeroChartSection ℳ W m) hfun.symm

omit [∀ (n : ℤ), (ℳ.piece n).IsQuasicoherent] in
/-- On the chart, `(m + m') / 1 = m / 1 + m' / 1`. -/
theorem degreeZeroChartSection_add (W : s.base.affineOpens)
    (m m' : (ℳ.piece 0).val.obj (op W.1)) :
    degreeZeroChartSection ℳ W (m + m') =
      degreeZeroChartSection ℳ W m + degreeZeroChartSection ℳ W m' := by
  have helem : degreeZeroSectionElem ℳ W.1 (m + m') =
      degreeZeroSectionElem ℳ W.1 m + degreeZeroSectionElem ℳ W.1 m' :=
    Subtype.ext (map_add (DirectSum.of (sectionModulePieces ℳ W.1) 0) m m')
  refine (congrArg (fun z ↦ (moduleChart ℳ W).val.map (homOfLE le_top).op
    (degreeZeroToGlobalSections (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1) z))
      helem).trans ?_
  refine (congrArg (fun z ↦ (moduleChart ℳ W).val.map (homOfLE le_top).op z)
    (map_add (degreeZeroToGlobalSections (s.sectionRingGrading W.1)
      (sectionModuleGrading ℳ W.1)) _ _)).trans ?_
  exact map_add ((moduleChart ℳ W).val.map (homOfLE le_top).op).hom _ _

/-- In `ℳ̃`, `(r m) / 1 = r (m / 1)` for a function `r` on `W`. -/
theorem degreeZeroSection_smul (W : s.base.affineOpens)
    (r : s.base.ringCatSheaf.obj.obj (op W.1)) (m : (ℳ.piece 0).val.obj (op W.1)) :
    degreeZeroSection ℳ W (r • m) = baseFunction W r • degreeZeroSection ℳ W m := by
  unfold degreeZeroSection
  rw [degreeZeroChartSection_smul]
  exact ((modulesDirectedGlueData ℳ).chartSectionsIso W
    (preimage_le_opensRange_relativeProjChart W)).inv.hom.map_smul (baseFunction W r)
      (degreeZeroChartSection ℳ W m)

/-- In `ℳ̃`, `(m + m') / 1 = m / 1 + m' / 1`. -/
theorem degreeZeroSection_add (W : s.base.affineOpens)
    (m m' : (ℳ.piece 0).val.obj (op W.1)) :
    degreeZeroSection ℳ W (m + m') = degreeZeroSection ℳ W m + degreeZeroSection ℳ W m' := by
  unfold degreeZeroSection
  rw [degreeZeroChartSection_add]
  exact map_add _ _ _

/-- The sections of `π_*ℳ̃` over the affine open `W`, as a module over the functions on `W`. -/
def pushforwardSections (W : s.base.affineOpens) :
    ModuleCat (s.base.ringCatSheaf.obj.obj (op W.1)) :=
  ((Scheme.Modules.pushforward (relativeProjToBase s)).obj (moduleSheaf ℳ)).val.obj (op W.1)

/-- The linear map `ℳ₀(W) ⟶ (π_*ℳ̃)(W)`, `m ↦ m / 1`. -/
def degreeZeroSectionLinearMap (W : s.base.affineOpens) :
    (ℳ.piece 0).val.obj (op W.1) →ₗ[s.base.ringCatSheaf.obj.obj (op W.1)]
      pushforwardSections ℳ W where
  toFun := degreeZeroSection ℳ W
  map_add' := degreeZeroSection_add ℳ W
  map_smul' := degreeZeroSection_smul ℳ W

/-- The map `m ↦ m / 1` as a morphism in the category of modules over the functions on `W`. -/
def degreeZeroSectionHom (W : s.base.affineOpens) :
    (ℳ.piece 0).val.obj (op W.1) ⟶ pushforwardSections ℳ W :=
  ModuleCat.ofHom (X := (ℳ.piece 0).val.obj (op W.1)) (Y := pushforwardSections ℳ W)
    (degreeZeroSectionLinearMap ℳ W)

/-- For an isomorphism `e` of modules, `e (e⁻¹ y) = y`. -/
theorem iso_hom_inv_apply {R : Type u} [Ring R] {X Y : ModuleCat.{u} R} (e : X ≅ Y)
    (y : Y) : e.hom.hom (e.inv.hom y) = y :=
  congrArg (fun k : Y ⟶ Y ↦ k.hom y) e.inv_hom_id

/-- For an isomorphism `e` of modules, `e⁻¹ (e x) = x`. -/
private theorem iso_inv_hom_apply {R : Type u} [Ring R] {X Y : ModuleCat.{u} R} (e : X ≅ Y)
    (x : X) : e.inv.hom (e.hom.hom x) = x :=
  congrArg (fun k : X ⟶ X ↦ k.hom x) e.hom_inv_id

/-- The restriction of a restriction of a section is the restriction. -/
private theorem map_map_le {X : Scheme.{u}} (M : X.Modules) {A B C : X.Opens} (hAB : A ≤ B)
    (hBC : B ≤ C) (x : ToType (M.val.obj (op C))) :
    M.val.map (homOfLE hAB).op (M.val.map (homOfLE hBC).op x) =
      M.val.map (homOfLE (hAB.trans hBC)).op x :=
  (PresheafOfModules.map_comp_apply M.val (homOfLE hBC).op (homOfLE hAB).op x).symm

/-- On the chart over `W' ⊆ W`, the restriction to `π⁻¹(W')` of the section `m / 1` of `ℳ̃` is
`m / 1`. -/
private theorem chartSectionsIso_hom_map_degreeZeroSection {W W' : s.base.affineOpens}
    (h : W'.1 ≤ W.1) (m : (ℳ.piece 0).val.obj (op W.1)) :
    ((modulesDirectedGlueData ℳ).chartSectionsIso W'
        (preimage_le_opensRange_relativeProjChart W')).hom.hom
      (((Scheme.Modules.pushforward (relativeProjToBase s)).obj (moduleSheaf ℳ)).val.map
        (homOfLE h).op (degreeZeroSection ℳ W m)) =
      degreeZeroChartSection ℳ W' ((ℳ.piece 0).val.map (homOfLE h).op m) := by
  have hV' := preimage_le_opensRange_relativeProjChart W'
  have hV := preimage_le_opensRange_relativeProjChart W
  have hle : relativeProjToBase s ⁻¹ᵁ W'.1 ≤ relativeProjToBase s ⁻¹ᵁ W.1 :=
    (relativeProjToBase s).preimage_mono h
  refine (modulePushforwardMap_chartSectionsIso ℳ (W := W') (W' := W) h hV' _).symm.trans ?_
  have hres := (modulesDirectedGlueData ℳ).toModulesGlueData.chartSectionsIso_restrict W hV hle
    (degreeZeroSection ℳ W m)
  have hstep : ((Scheme.Modules.pushforward (relativeProjChart s W)).obj
      (moduleChart ℳ W)).val.restrictₛₗ (homOfLE hle).op (degreeZeroChartSection ℳ W m) =
      (moduleChart ℳ W).val.map (homOfLE le_top).op
        (degreeZeroToGlobalSections (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1)
          (degreeZeroSectionElem ℳ W.1 m)) :=
    map_map_le (moduleChart ℳ W) ((relativeProjChart s W).preimage_mono hle) le_top _
  refine (congrArg (fun t ↦ ((modulePushforwardMap ℳ (W := W') (W' := W) h).val.app
    (op (relativeProjToBase s ⁻¹ᵁ W'.1))).hom t) (hres.trans
      ((congrArg (((Scheme.Modules.pushforward (relativeProjChart s W)).obj
        (moduleChart ℳ W)).val.restrictₛₗ (homOfLE hle).op)
        (iso_hom_inv_apply ((modulesDirectedGlueData ℳ).chartSectionsIso W hV)
          (degreeZeroChartSection ℳ W m))).trans hstep))).trans ?_
  refine (modulePushforwardMap_degreeZeroToGlobalSections (ℳ := ℳ) (W := W') (W' := W) h
    (V := relativeProjToBase s ⁻¹ᵁ W'.1) (degreeZeroSectionElem ℳ W.1 m)).trans ?_
  refine congrArg (fun e ↦ (moduleChart ℳ W').val.map (homOfLE le_top).op
    (degreeZeroToGlobalSections (s.sectionRingGrading W'.1) (sectionModuleGrading ℳ W'.1) e))
      (Subtype.ext ?_)
  exact sectionModuleRestrict_of ℳ h m

/-- The section `m / 1` of `ℳ̃` commutes with restriction to a smaller affine open of the base. -/
theorem degreeZeroSection_restrict {W W' : s.base.affineOpens} (h : W'.1 ≤ W.1)
    (m : (ℳ.piece 0).val.obj (op W.1)) :
    degreeZeroSection ℳ W' ((ℳ.piece 0).val.map (homOfLE h).op m) =
      ((Scheme.Modules.pushforward (relativeProjToBase s)).obj (moduleSheaf ℳ)).val.map
        (homOfLE h).op (degreeZeroSection ℳ W m) := by
  let e := (modulesDirectedGlueData ℳ).chartSectionsIso W'
    (preimage_le_opensRange_relativeProjChart W')
  exact (congrArg (fun y ↦ e.inv.hom y)
    (chartSectionsIso_hom_map_degreeZeroSection ℳ h m)).symm.trans (iso_inv_hom_apply e _)

/-- The section `m / 1` of `ℳ̃` corresponds to the section `m / 1` on the chart. -/
theorem chartSectionsIso_hom_degreeZeroSection (W : s.base.affineOpens)
    (m : (ℳ.piece 0).val.obj (op W.1)) :
    ((modulesDirectedGlueData ℳ).chartSectionsIso W
        (preimage_le_opensRange_relativeProjChart W)).hom.hom (degreeZeroSection ℳ W m) =
      degreeZeroChartSection ℳ W m :=
  iso_hom_inv_apply _ _

/-- The affine opens of the base form a basis of its topology. -/
theorem isBasis_range_affineOpens :
    Opens.IsBasis (Set.range (fun W : s.base.affineOpens ↦ W.1)) := by
  rw [Subtype.range_coe]
  exact s.base.isBasis_affineOpens

/-- The maps `m ↦ m / 1` commute with restriction between affine opens. -/
theorem isCompatibleOnBasis_degreeZeroSectionHom :
    DCAG.BasisRestriction.IsCompatibleOnBasis (ℳ.piece 0)
      ((Scheme.Modules.pushforward (relativeProjToBase s)).obj (moduleSheaf ℳ))
      (fun W : s.base.affineOpens ↦ W.1) (fun W ↦ degreeZeroSectionHom ℳ W) :=
  fun _ _ h m ↦ degreeZeroSection_restrict ℳ h m

/-- The map `ℳ₀ ⟶ π_*ℳ̃` that sends a section `m` over an affine open to `m / 1`. -/
def degreeZeroPushforwardHom :
    ℳ.piece 0 ⟶ (Scheme.Modules.pushforward (relativeProjToBase s)).obj (moduleSheaf ℳ) :=
  DCAG.BasisRestriction.moduleSheafHomOfSectionHomOnBasis (ℳ.piece 0)
    ((Scheme.Modules.pushforward (relativeProjToBase s)).obj (moduleSheaf ℳ))
    (fun W : s.base.affineOpens ↦ W.1) (fun W ↦ degreeZeroSectionHom ℳ W)
    (isBasis_range_affineOpens (s := s)) (isCompatibleOnBasis_degreeZeroSectionHom ℳ)

/-- Over an affine open the map `ℳ₀ ⟶ π_*ℳ̃` is `m ↦ m / 1`. -/
theorem degreeZeroPushforwardHom_app_apply (W : s.base.affineOpens)
    (m : (ℳ.piece 0).val.obj (op W.1)) :
    ((degreeZeroPushforwardHom ℳ).val.app (op W.1)).hom m = degreeZeroSection ℳ W m :=
  congrArg (fun k ↦ k.hom m)
    (DCAG.BasisRestriction.moduleSheafHomOfSectionHomOnBasis_app (ℳ.piece 0)
      ((Scheme.Modules.pushforward (relativeProjToBase s)).obj (moduleSheaf ℳ))
      (fun W : s.base.affineOpens ↦ W.1) (fun W ↦ degreeZeroSectionHom ℳ W)
      (isBasis_range_affineOpens (s := s)) (isCompatibleOnBasis_degreeZeroSectionHom ℳ) W)

/-- The canonical map `π^*ℳ₀ ⟶ ℳ̃` on a relative `Proj`, for a graded module `ℳ` with quasi-coherent
pieces. It is adjoint to the map `ℳ₀ ⟶ π_*ℳ̃` that sends a section `m` over an affine open `W` of
the base to the section `m / 1`. -/
@[stacks 01O7 "property (3): the canonical map from the pullback of the degree-zero part of a
graded module to its associated sheaf on the relative projective spectrum",
  ega "II 3.3.2" "Map (3.3.2.4) for n = 0"]
def degreeZeroSheafMap :
    (Scheme.Modules.pullback (relativeProjToBase s)).obj (ℳ.piece 0) ⟶ moduleSheaf ℳ :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (relativeProjToBase s)).homEquiv _ _).symm
    (degreeZeroPushforwardHom ℳ)

/-- The map adjoint to `π^*ℳ₀ ⟶ ℳ̃` is `ℳ₀ ⟶ π_*ℳ̃`. -/
theorem homEquiv_degreeZeroSheafMap :
    (Scheme.Modules.pullbackPushforwardAdjunction (relativeProjToBase s)).homEquiv _ _
        (degreeZeroSheafMap ℳ) = degreeZeroPushforwardHom ℳ :=
  Equiv.apply_symm_apply _ _

end DCAG.RelativeProj.Situation

end
