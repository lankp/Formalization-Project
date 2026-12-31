/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjModuleSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Descent
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistTransition

/-!
# The sheaf of a graded module on a relative `Proj`

Let `s` be a quasi-coherent graded algebra `𝒜` on a scheme and `ℳ` a graded `𝒜`-module with
quasi-coherent pieces. The relative `Proj` is glued from the charts `Proj 𝒜(W)`, for the affine
opens `W` of the base, and each chart carries the sheaf of the graded module `ℳ(W)` of sections. For
`W ≤ W'` the restriction of the sheaf of `ℳ(W')` to the chart over `W` is the sheaf of `ℳ(W)`. These
isomorphisms are locally directed glueing data, and `ℳ~` is the glued sheaf.

## Main definitions

* `DCAG.RelativeProj.Situation.moduleChart`: the sheaf of `ℳ(W)` on the chart over `W`.
* `DCAG.RelativeProj.Situation.modulePushforwardMap`: the comparison of the direct images of these
  sheaves for two charts.
* `DCAG.RelativeProj.Situation.modulesDirectedGlueData`: the glueing data.
* `DCAG.RelativeProj.Situation.moduleSheaf`: the sheaf `ℳ~`.
* `DCAG.RelativeProj.Situation.moduleSheafChartIso`: the restriction of `ℳ~` to a chart is the sheaf
  of `ℳ(W)`.

## Main results

* `DCAG.RelativeProj.Situation.bijective_modulePushforwardMap_app`: the comparison is bijective on
  the sections over an open of the smaller chart.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.ProjModuleComparison DCAG.SheafOfModules DCAG.GradedLocalization
open scoped DCAG.GradedLocalization

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] DCAG.RelativeProj.Situation.sectionModuleDecomposition

namespace DCAG.ProjModuleComparison

variable {A B C M N P : Type u} {σ τ ρ μ ν π : Type u}
  [CommRing A] [CommRing B] [CommRing C]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [AddCommGroup P] [Module C P]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike ρ C] [AddSubgroupClass ρ C]
  [SetLike μ M] [AddSubgroupClass μ M] [SetLike ν N] [AddSubgroupClass ν N]
  [SetLike π P] [AddSubgroupClass π P]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ρ} [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]
  {𝒨 : ℤ → μ} {𝒩 : ℤ → ν} {𝒬 : ℤ → π}
  [DirectSum.Decomposition 𝒨] [DirectSum.Decomposition 𝒩] [DirectSum.Decomposition 𝒬]

/-- The map on the fibres of the sheaves of graded modules at a point given by a composite of
homomorphisms is the composite of the maps given by the factors. -/
theorem fibreMap_comp_of_eq (φ : 𝒜 →+*ᵍ ℬ) (hφ : ℬ₊ ≤ 𝒜₊.map φ)
    (f : M →ₛₗ[φ.toRingHom] N) (ψ : ℬ →+*ᵍ 𝒞) (hψ : 𝒞₊ ≤ ℬ₊.map ψ)
    (f' : N →ₛₗ[ψ.toRingHom] P) (χ : 𝒜 →+*ᵍ 𝒞) (hχ : 𝒞₊ ≤ 𝒜₊.map χ) (hc : χ = ψ.comp φ)
    (fχ : M →ₛₗ[χ.toRingHom] P) (hfc : ∀ m : M, fχ m = f' (f m))
    (x : ProjectiveSpectrum 𝒞) {Q : ProjectiveSpectrum 𝒜 → Prop}
    (a : ∀ q : Subtype Q, ModuleFiber (M := M) 𝒜 q.1)
    (h₁ : Q (ProjectiveSpectrum.comapFun χ hχ x))
    (h₂ : Q (ProjectiveSpectrum.comapFun φ hφ (ProjectiveSpectrum.comapFun ψ hψ x))) :
    fibreMap χ hχ fχ x (a ⟨_, h₁⟩)
      = fibreMap ψ hψ f' x
          (fibreMap φ hφ f (ProjectiveSpectrum.comapFun ψ hψ x) (a ⟨_, h₂⟩)) := by
  subst hc
  exact fibreMap_comp φ hφ f ψ hψ f' hχ fχ hfc x (a ⟨_, h₁⟩)

end DCAG.ProjModuleComparison

namespace DCAG.RelativeProj.Situation

variable {s : Situation.{u}} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra)

/-- The sheaf of the graded module `ℳ(W)` on the chart `Proj 𝒜(W)`. It is an abbreviation so that
the instances for sheaves of graded modules apply. -/
noncomputable abbrev moduleChart (W : s.base.affineOpens) :
    (AlgebraicGeometry.Proj (s.sectionRingGrading W.1)).Modules :=
  associatedModuleSheaf (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1)

variable [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

/-- For `W ≤ W'`, the comparison of the direct images in the relative `Proj` of the sheaves of
`ℳ(W')` and of `ℳ(W)` on the charts. -/
def modulePushforwardMap {W W' : s.base.affineOpens} (h : W ≤ W') :
    (Scheme.Modules.pushforward (relativeProjChart s W')).obj (moduleChart ℳ W') ⟶
      (Scheme.Modules.pushforward (relativeProjChart s W)).obj (moduleChart ℳ W) :=
  (Scheme.Modules.pushforward (relativeProjChart s W')).map
      (pushforwardModuleMap (gradedSectionRestriction s W.1 W'.1 h)
        (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2)
        (sectionModuleRestrictₛₗ ℳ h) (sectionModuleRestrictₛₗ_mem_grading ℳ h)) ≫
    (Scheme.Modules.pushforwardComp
        (projInclusionMap s W.1 W'.1 h W.2 W'.2) (relativeProjChart s W')).hom.app _ ≫
    (Scheme.Modules.pushforwardCongr (relativeProjChart_transition s h)).hom.app _

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- On the sections over `V`, the comparison is the map of sheaves given by the restriction
`ℳ(W') ⟶ ℳ(W)`. -/
theorem modulePushforwardMap_apply {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens}
    (y : ToType (openSections (relativeProjChart s W') (moduleChart ℳ W') V)) :
    ((modulePushforwardMap ℳ h).val.app (op V)).hom y =
      (moduleChart ℳ W).presheaf.map (eqToHom (preimage_relativeProjChart_eq s h V)).op
        (sectionsMap (gradedSectionRestriction s W.1 W'.1 h)
          (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2)
          (sectionModuleRestrictₛₗ ℳ h) (sectionModuleRestrictₛₗ_mem_grading ℳ h)
          (relativeProjChart s W' ⁻¹ᵁ V) y) := rfl

/-- The comparison is bijective on the sections over an open contained in the chart over `W`. -/
theorem bijective_modulePushforwardMap_app {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens} (hV : V ≤ (relativeProjChart s W).opensRange) :
    Function.Bijective ((modulePushforwardMap ℳ h).val.app (op V)).hom := by
  have hfun : ⇑((modulePushforwardMap ℳ h).val.app (op V)).hom =
      (fun z ↦ (moduleChart ℳ W).presheaf.map
          (eqToHom (preimage_relativeProjChart_eq s h V)).op z) ∘
        sectionsMap (gradedSectionRestriction s W.1 W'.1 h)
          (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2)
          (sectionModuleRestrictₛₗ ℳ h) (sectionModuleRestrictₛₗ_mem_grading ℳ h)
          (relativeProjChart s W' ⁻¹ᵁ V) :=
    funext (modulePushforwardMap_apply ℳ h)
  rw [hfun]
  refine Function.Bijective.comp (bijective_presheaf_map_eqToHom _ _) ?_
  refine bijective_sectionsMap_sectionModuleRestrict ℳ h W.2 W'.2 _ fun x ↦ ?_
  obtain ⟨z, hz⟩ := hV x.2
  refine ⟨z, (relativeProjChart s W').isOpenEmbedding.injective ?_⟩
  change relativeProjChart s W' (projInclusionMap s W.1 W'.1 h W.2 W'.2 z) = _
  rwa [← Scheme.Hom.comp_apply, relativeProjChart_transition s h]

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- The comparison for `W ≤ W''` is the composite of those for `W' ≤ W''` and `W ≤ W'`. -/
theorem modulePushforwardMap_comp_apply {W W' W'' : s.base.affineOpens} (h : W ≤ W')
    (h' : W' ≤ W'') {V : (relativeProj s).Opens}
    (y : ToType (openSections (relativeProjChart s W'') (moduleChart ℳ W'') V)) :
    ((modulePushforwardMap ℳ (h.trans h')).val.app (op V)).hom y
      = ((modulePushforwardMap ℳ h).val.app (op V)).hom
          (((modulePushforwardMap ℳ h').val.app (op V)).hom y) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  exact fibreMap_comp_of_eq (gradedSectionRestriction s W'.1 W''.1 h')
    (irrelevant_le_map_gradedSectionRestriction s W'.1 W''.1 h' W'.2 W''.2)
    (sectionModuleRestrictₛₗ ℳ h')
    (gradedSectionRestriction s W.1 W'.1 h)
    (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2)
    (sectionModuleRestrictₛₗ ℳ h)
    (gradedSectionRestriction s W.1 W''.1 (h.trans h'))
    (irrelevant_le_map_gradedSectionRestriction s W.1 W''.1 (h.trans h') W.2 W''.2)
    (gradedSectionRestriction_comp s W.1 W'.1 W''.1 h h')
    (sectionModuleRestrictₛₗ ℳ (h.trans h')) (sectionModuleRestrictₛₗ_trans ℳ h h') x.1 y.1
    (comapFun_gradedSectionRestriction_mem s (h.trans h') x)
    (comapFun_gradedSectionRestriction_mem s h' ⟨_, comapFun_gradedSectionRestriction_mem s h x⟩)

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- The comparison commutes with restriction. -/
theorem modulePushforwardMap_naturality {W W' : s.base.affineOpens} (h : W ≤ W')
    {V U : (relativeProj s).Opens} (hUV : U ≤ V)
    (y : ToType (openSections (relativeProjChart s W') (moduleChart ℳ W') V)) :
    ((modulePushforwardMap ℳ h).val.app (op U)).hom
        (((Scheme.Modules.pushforward (relativeProjChart s W')).obj
          (moduleChart ℳ W')).val.map (homOfLE hUV).op y)
      = ((Scheme.Modules.pushforward (relativeProjChart s W)).obj
          (moduleChart ℳ W)).val.map (homOfLE hUV).op
          (((modulePushforwardMap ℳ h).val.app (op V)).hom y) :=
  PresheafOfModules.naturality_apply (modulePushforwardMap ℳ h).val (homOfLE hUV).op y

/-- For an open `V` of the chart over `W ≤ W'`, the linear isomorphism of the sections over `V` of
the sheaf on the chart over `W` with those of the sheaf on the chart over `W'`, inverse to the
comparison. -/
def moduleTransEquiv {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens} (hV : V ≤ (relativeProjChart s W).opensRange) :
    openSections (relativeProjChart s W) (moduleChart ℳ W) V
      ≃ₗ[ToType ((relativeProj s).ringCatSheaf.obj.obj (op V))]
      openSections (relativeProjChart s W') (moduleChart ℳ W') V :=
  (LinearEquiv.ofBijective ((modulePushforwardMap ℳ h).val.app (op V)).hom
    (bijective_modulePushforwardMap_app ℳ h hV)).symm

/-- The comparison is a left inverse of `moduleTransEquiv`. -/
theorem modulePushforwardMap_moduleTransEquiv {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens} (hV : V ≤ (relativeProjChart s W).opensRange)
    (t : ToType (openSections (relativeProjChart s W) (moduleChart ℳ W) V)) :
    ((modulePushforwardMap ℳ h).val.app (op V)).hom (moduleTransEquiv ℳ h hV t) = t :=
  (LinearEquiv.ofBijective _ (bijective_modulePushforwardMap_app ℳ h hV)).apply_symm_apply t

/-- The locally directed glueing data of the sheaves of `ℳ(W)` on the charts. -/
def modulesDirectedGlueData :
    ModulesDirectedGlueData (relativeProj s) (relativeProjChart s) where
  mod := moduleChart ℳ
  opensRange_mono := opensRange_relativeProjChart_mono s
  locallyDirected := locallyDirected_relativeProjChart s
  trans := fun {_ _} h {_} hV ↦ moduleTransEquiv ℳ h hV
  trans_map := by
    intro W W' h V U hV hUV t
    refine (bijective_modulePushforwardMap_app ℳ h (hUV.trans hV)).1 ?_
    refine (modulePushforwardMap_moduleTransEquiv ℳ h (hUV.trans hV) _).trans
      ((modulePushforwardMap_naturality ℳ h hUV _).trans (congrArg
        (fun z ↦ ((Scheme.Modules.pushforward (relativeProjChart s W)).obj
          (moduleChart ℳ W)).val.map (homOfLE hUV).op z)
        (modulePushforwardMap_moduleTransEquiv ℳ h hV t))).symm
  trans_trans := by
    intro W W' W'' h h' V hV t
    refine (bijective_modulePushforwardMap_app ℳ (h.trans h') hV).1 ?_
    rw [modulePushforwardMap_moduleTransEquiv ℳ (h.trans h') hV,
      modulePushforwardMap_comp_apply ℳ h h',
      modulePushforwardMap_moduleTransEquiv ℳ h'
        (hV.trans (opensRange_relativeProjChart_mono s h)),
      modulePushforwardMap_moduleTransEquiv ℳ h hV]

/-- The sheaf `ℳ~` of a graded module on a relative `Proj`. It is an abbreviation so that the
results on glued sheaves apply. -/
noncomputable abbrev moduleSheaf : (relativeProj s).Modules :=
  (modulesDirectedGlueData ℳ).glued

/-- The restriction of `ℳ~` to the chart over `W` is the sheaf of `ℳ(W)`. -/
noncomputable def moduleSheafChartIso (W : s.base.affineOpens) :
    (moduleSheaf ℳ).restrict (relativeProjChart s W) ≅ moduleChart ℳ W :=
  (modulesDirectedGlueData ℳ).chartIso W

end DCAG.RelativeProj.Situation

end
