/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.ModuleHomGlue
public import FourierMukai.ForStacks.AlgebraicGeometry.ProjTwistDegreeOneCover.ModuleTwist
public import StacksFrontier.AlgebraicGeometry.RelativeProjSituation.DegreeOneGeneration
public import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.Invertible
public import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.RelativeProjModuleSheafShiftedSum

/-!
# Twists of the sheaf of a graded module on the relative `Proj`

Let `𝒜` be a quasi-coherent graded algebra on a scheme `X`, let `P` be its relative `Proj` and let
`ℳ` be a graded `𝒜`-module with quasi-coherent pieces, with associated sheaf `ℳ~` on `P`.  This
file constructs the canonical morphism `ℳ~ ⊗ 𝒪(m) ⟶ ℳ(m)~`.  If `𝒜` is generated in degree one over
`𝒜₀`, then `𝒪(m)` is invertible, the morphism is an isomorphism, and
`ℳ(m)~ ≅ ℳ~ ⊗ 𝒪(1)^{⊗m}` for every integer `m`.  Over an affine open `W` of `X` these are the
statements of [Stacks, Tag 01MT] for the graded ring `Γ(W, 𝒜)` and the graded module `Γ(W, ℳ)`.

## Main definitions

In the namespace `Stacks.RelativeProj.Situation`:

* `moduleSheafTwistHom`: the morphism `ℳ~ ⊗ 𝒪(m) ⟶ ℳ(m)~`.
* `moduleSheafTwistIso`: the same as an isomorphism, for `𝒜` generated in degree one.

## Main results

* `isInvertibleModule_twistSheaf`: `𝒪(m)` is invertible for every integer `m`.
* `isIso_moduleSheafTwistHom`: `ℳ~ ⊗ 𝒪(m) ⟶ ℳ(m)~` is an isomorphism.
* `nonempty_moduleSheaf_shift_iso`: `ℳ(m)~ ≅ ℳ~ ⊗ 𝒪(1)^{⊗m}`.

## Implementation notes

The degree `n` of `Γ(W, ℳ(m))` is the degree `n + m` of `Γ(W, ℳ)`, but the two graded modules are
different direct sums; the chart of `ℳ(m)~` is compared with the sheaf of `Γ(W, ℳ)(m)` by
AxiomMath's `sectionModuleShiftLinearMap`.

## References

* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public section

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ModuleHomGlue Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover
open Stacks.GradedLocalization Stacks.ProjModuleComparison Stacks.RelativeVeryAmple
open Stacks.SheafOfModules

namespace Stacks.SheafOfModules.ModulesGlueData

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ S}
  [∀ i, IsOpenImmersion (f i)] (D : ModulesGlueData S f)

/-- Over an open `V` contained in the chart `Y i`, the restriction of the glued module to the chart
is, on sections, the identification `chartSectionsIso`. -/
theorem chartIso_hom_app_map_eqToHom (i : ι) {V : S.Opens} (hV : V ≤ (f i).opensRange)
    (p : f i ''ᵁ (f i ⁻¹ᵁ V) = V) (a : ToType (D.glued.val.obj (op V))) :
    ((D.chartIso i).hom.val.app (op (f i ⁻¹ᵁ V))).hom
        ((D.glued.val.presheaf.map (eqToHom p).op) a) =
      (D.chartSectionsIso i hV).hom a := by
  refine Eq.trans (D.chartIso_hom_app i (f i ⁻¹ᵁ V) _) ?_
  refine Eq.trans (congrArg _ (D.chartSectionsIso_restrict i hV (le_of_eq p) a)) ?_
  have h {U U' : (Opens (Y i))ᵒᵖ} (g : U ⟶ U') (g' : U' ⟶ U) :
      (D.mod i).val.presheaf.map g ≫ (D.mod i).val.presheaf.map g' = 𝟙 _ :=
    (Functor.map_comp _ g g').symm.trans
      ((congrArg _ (Subsingleton.elim _ _)).trans (CategoryTheory.Functor.map_id _ U))
  exact ConcreteCategory.congr_hom (h _ _) _

end Stacks.SheafOfModules.ModulesGlueData

namespace Stacks.RelativeProj.Situation

attribute [local instance] sectionModuleDecomposition

variable (s : Situation.{u})

/-! ### Invertibility of the twists -/

/-- If `𝒜` is generated in degree one over the affine open `W`, then the opens `D₊(f)`, `f` of
degree one, cover `Proj Γ(W, 𝒜)`. -/
theorem degreeOneCover_sectionRingGrading (W : s.base.affineOpens)
    (hgen : s.IsLocallyDegreeOneGenerated W.1) : DegreeOneCover (s.sectionRingGrading W.1) :=
  Stacks.AlgebraicGeometry.ProjRepresentsF1.iSup_basicOpen_degreeOne_eq_top _
    (s.adjoin_sectionRingGrading_one_eq_top W.1 W.2 hgen)

/-- If `𝒜` is generated in degree one, then the sheaf `𝒪(n)` on the relative `Proj` is invertible
for every integer `n`.  On a chart this is AxiomMath's
`Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf`
([Stacks, Tag 01MT]). -/
theorem isInvertibleModule_twistSheaf
    (hgen : ∀ W : s.base.affineOpens, s.IsLocallyDegreeOneGenerated W.1) (n : ℤ) :
    Stacks.Ample.IsInvertibleModule (relativeProj s) (twistSheaf s n) :=
  (twistGlueData (twistTransition s n)).isInvertibleModule_glued
    (iSup_opensRange_relativeProjChart s)
    fun W ↦ isInvertibleModule_twistingSheaf _ (s.degreeOneCover_sectionRingGrading W (hgen W)) n

variable {s} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra)

/-! ### The morphism on a chart -/

/-- The identification of `Γ(-, ℳ(m))` with `Γ(-, ℳ)(m)` is compatible with restriction. -/
theorem sectionModuleRestrict_sectionModuleShiftLinearMap {U V : s.base.Opens} (h : U ≤ V)
    (m : ℤ) (z : sectionModule (ℳ.shift m) V) :
    sectionModuleRestrictₛₗ ℳ h (sectionModuleShiftLinearMap ℳ V m z) =
      sectionModuleShiftLinearMap ℳ U m (sectionModuleRestrictₛₗ (ℳ.shift m) h z) := by
  suffices H : (sectionModuleRestrict ℳ h).comp (sectionModuleShiftAddHom ℳ V m) =
      (sectionModuleShiftAddHom ℳ U m).comp (sectionModuleRestrict (ℳ.shift m) h) from
    DFunLike.congr_fun H z
  refine DirectSum.addHom_ext fun k x ↦ ?_
  refine (congrArg (sectionModuleRestrict ℳ h) (sectionModuleShiftAddHom_of ℳ V m k x)).trans ?_
  refine (sectionModuleRestrict_of ℳ h _).trans ?_
  exact ((congrArg (sectionModuleShiftAddHom ℳ U m)
    (sectionModuleRestrict_of (ℳ.shift m) h x)).trans
      (sectionModuleShiftAddHom_of ℳ U m k _)).symm

/-- The identification `Γ(U, ℳ(m)) ⟶ Γ(U, ℳ)(m)` is injective in each degree. -/
theorem eq_zero_of_sectionModuleShiftLinearMap_eq_zero (U : s.base.Opens) (m j : ℤ)
    (z : sectionModule (ℳ.shift m) U) (hz : z ∈ sectionModuleGrading (ℳ.shift m) U j)
    (h : sectionModuleShiftLinearMap ℳ U m z = 0) : z = 0 := by
  obtain ⟨x, rfl⟩ := hz
  have hx : DirectSum.of (sectionModulePieces ℳ U) (j + m) x = 0 :=
    (sectionModuleShiftAddHom_of ℳ U m j x).symm.trans h
  have h0 : x = 0 := DirectSum.of_injective (j + m) (hx.trans (map_zero _).symm)
  exact (congrArg _ h0).trans (map_zero _)

/-- The identification `Γ(U, ℳ(m)) ⟶ Γ(U, ℳ)(m)` is surjective in each degree. -/
theorem exists_sectionModuleShiftLinearMap_eq (U : s.base.Opens) (m j : ℤ)
    (y : sectionModule ℳ U)
    (hy : y ∈ Stacks.GradedModule.shiftedGrading (sectionModuleGrading ℳ U) m j) :
    ∃ z, z ∈ sectionModuleGrading (ℳ.shift m) U j ∧ sectionModuleShiftLinearMap ℳ U m z = y := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨_, mem_sectionModuleGrading_of (ℳ.shift m) U x, sectionModuleShiftAddHom_of ℳ U m j x⟩

/-- The morphism `ℳ~ ⊗ 𝒪(m) ⟶ ℳ(m)~` on the chart over an affine open `W`: the morphism of
[Stacks, Tag 01MT] for the graded module `Γ(W, ℳ)`. -/
def moduleChartTwistHom (W : s.base.affineOpens) (m : ℤ) :
    tensorModules (AlgebraicGeometry.Proj (s.sectionRingGrading W.1))
      (moduleChart ℳ W) (twistChart s m W) ⟶ moduleChart (ℳ.shift m) W :=
  moduleTwistHomOfBijective (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1)
    (sectionModuleGrading (ℳ.shift m) W.1) m (sectionModuleShiftLinearMap ℳ W.1 m)
    (sectionModuleShiftLinearMap_mem ℳ W.1 m)
    (eq_zero_of_sectionModuleShiftLinearMap_eq_zero ℳ W.1 m)
    (exists_sectionModuleShiftLinearMap_eq ℳ W.1 m)

/-- The morphism on the chart over `W` is an isomorphism if `𝒜` is generated in degree one
over `W`. -/
theorem isIso_moduleChartTwistHom (W : s.base.affineOpens)
    (hgen : s.IsLocallyDegreeOneGenerated W.1) (m : ℤ) : IsIso (moduleChartTwistHom ℳ W m) :=
  isIso_moduleTwistHomOfBijective _ _ _ m _ _ _ _ (s.degreeOneCover_sectionRingGrading W hgen)

/-- The morphisms on the charts over affine opens `W ≤ W'` are compatible with restriction, on the
sections `a ⊗ b`. -/
theorem modulePushforwardMap_moduleChartTwistHom {W W' : s.base.affineOpens} (h : W ≤ W')
    (m : ℤ) {V : (relativeProj s).Opens}
    (a : ToType ((moduleChart ℳ W').val.obj (op (relativeProjChart s W' ⁻¹ᵁ V))))
    (b : ToType ((twistChart s m W').val.obj (op (relativeProjChart s W' ⁻¹ᵁ V)))) :
    ((modulePushforwardMap (ℳ.shift m) h).val.app (op V)).hom
        (((moduleChartTwistHom ℳ W' m).val.app (op (relativeProjChart s W' ⁻¹ᵁ V))).hom
          (RelativeVeryAmple.tmulSection (moduleChart ℳ W') (twistChart s m W') _ a b)) =
      ((moduleChartTwistHom ℳ W m).val.app (op (relativeProjChart s W ⁻¹ᵁ V))).hom
        (RelativeVeryAmple.tmulSection (moduleChart ℳ W) (twistChart s m W) _
          (((modulePushforwardMap ℳ h).val.app (op V)).hom a)
          (((twistPushforwardMap s m h).val.app (op V)).hom b)) := by
  refine moduleSections_ext_of_bijective (s.sectionRingGrading W.1)
    (Stacks.GradedModule.shiftedGrading (sectionModuleGrading ℳ W.1) m)
    (sectionModuleGrading (ℳ.shift m) W.1) (sectionModuleShiftLinearMap ℳ W.1 m)
    (sectionModuleShiftLinearMap_mem ℳ W.1 m)
    (eq_zero_of_sectionModuleShiftLinearMap_eq_zero ℳ W.1 m)
    (exists_sectionModuleShiftLinearMap_eq ℳ W.1 m) fun x ↦ ?_
  refine Eq.trans ?_ (map_moduleTwistHomOfBijective_tmulSection _ _ _ m _ _ _ _ _ _ _ x).symm
  refine Eq.trans (fibreMap_localizedModuleMap (gradedSectionRestriction s W.1 W'.1 h)
    (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2)
    (sectionModuleRestrictₛₗ (ℳ.shift m) h) (sectionModuleRestrictₛₗ ℳ h)
    (sectionModuleShiftLinearMap ℳ W'.1 m) (sectionModuleShiftLinearMap ℳ W.1 m)
    (sectionModuleRestrict_sectionModuleShiftLinearMap ℳ h m) x.1 _).symm ?_
  refine Eq.trans (congrArg (fibreMap (gradedSectionRestriction s W.1 W'.1 h)
      (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2)
      (sectionModuleRestrictₛₗ ℳ h) x.1)
    (map_moduleTwistHomOfBijective_tmulSection _ _ _ m _ _ _ _ _ a b
      ⟨_, comapFun_gradedSectionRestriction_mem s h x⟩)) ?_
  exact fibreMap_smul (gradedSectionRestriction s W.1 W'.1 h)
    (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2)
    (sectionModuleRestrictₛₗ ℳ h) x.1 _ _

/-! ### Glueing -/

variable [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

/-- The restriction of `ℳ~ ⊗ 𝒪(m) ⟶ ℳ(m)~` to the open of the relative `Proj` over an affine
open `W`. -/
def moduleSheafTwistChartHom (m : ℤ) (W : s.base.affineOpens) :
    (tensorModules (relativeProj s) (moduleSheaf ℳ) (twistSheaf s m)).restrict
        (relativeProjChart s W) ⟶
      (moduleSheaf (ℳ.shift m)).restrict (relativeProjChart s W) :=
  restrictTensorModulesHom (relativeProjChart s W) (moduleSheafChartIso ℳ W)
    (twistSheafChartIso s m W) (moduleSheafChartIso (ℳ.shift m) W) (moduleChartTwistHom ℳ W m)

/-- The value of the restriction to the chart over `W` on a section `a ⊗ b`, read on the chart. -/
theorem chartSectionsIso_localApp_moduleSheafTwistChartHom (m : ℤ) (W : s.base.affineOpens)
    {V : (relativeProj s).Opens} (hV : V ≤ (relativeProjChart s W).opensRange)
    (p : relativeProjChart s W ''ᵁ (relativeProjChart s W ⁻¹ᵁ V) = V)
    (a : ToType ((moduleSheaf ℳ).val.obj (op V))) (b : ToType ((twistSheaf s m).val.obj (op V))) :
    ((modulesDirectedGlueData (ℳ.shift m)).chartSectionsIso W hV).hom
        (localApp (relativeProjChart s W) (moduleSheafTwistChartHom ℳ m W) p
          (RelativeVeryAmple.tmulSection (moduleSheaf ℳ) (twistSheaf s m) (op V) a b)) =
      ((moduleChartTwistHom ℳ W m).val.app (op (relativeProjChart s W ⁻¹ᵁ V))).hom
        (RelativeVeryAmple.tmulSection (moduleChart ℳ W) (twistChart s m W)
          (op (relativeProjChart s W ⁻¹ᵁ V))
          (((modulesDirectedGlueData ℳ).chartSectionsIso W hV).hom a)
          ((twistSectionsIso (twistTransition s m) W hV).hom b)) := by
  refine Eq.trans (congrArg _ (localApp_restrictTensorModulesHom (relativeProjChart s W)
    (moduleSheafChartIso ℳ W) (twistSheafChartIso s m W) (moduleSheafChartIso (ℳ.shift m) W)
    (moduleChartTwistHom ℳ W m) p a b)) ?_
  refine Eq.trans (chartSectionsIso_map_eqToHom_moduleSheafChartIso_inv (ℳ.shift m) W hV p _) ?_
  exact congrArg₂ (fun z w ↦ ((moduleChartTwistHom ℳ W m).val.app
      (op (relativeProjChart s W ⁻¹ᵁ V))).hom
        (RelativeVeryAmple.tmulSection (moduleChart ℳ W) (twistChart s m W)
          (op (relativeProjChart s W ⁻¹ᵁ V)) z w))
    (moduleSheafChartIso_hom_map_eqToHom ℳ W hV p a)
    ((twistGlueData (twistTransition s m)).chartIso_hom_app_map_eqToHom W hV p b)

/-- The restrictions to the charts over affine opens `W ≤ W'` agree on the chart over `W`. -/
theorem localApp_moduleSheafTwistChartHom_eq_of_le (m : ℤ) {W W' : s.base.affineOpens}
    (h : W ≤ W') {V : (relativeProj s).Opens}
    {U₁ : (AlgebraicGeometry.Proj (s.sectionRingGrading W.1)).Opens}
    {U₂ : (AlgebraicGeometry.Proj (s.sectionRingGrading W'.1)).Opens}
    (h₁ : relativeProjChart s W ''ᵁ U₁ = V) (h₂ : relativeProjChart s W' ''ᵁ U₂ = V) :
    localApp (relativeProjChart s W) (moduleSheafTwistChartHom ℳ m W) h₁ =
      localApp (relativeProjChart s W') (moduleSheafTwistChartHom ℳ m W') h₂ := by
  refine localApp_eq_of_tmulSection _ _ _ _ h₁ h₂ fun V₀ p₁ p₂ a b ↦ ?_
  have hV : V₀ ≤ (relativeProjChart s W).opensRange :=
    (le_of_eq p₁.symm).trans ((relativeProjChart s W).image_le_opensRange _)
  have hV' : V₀ ≤ (relativeProjChart s W').opensRange :=
    hV.trans (opensRange_relativeProjChart_mono s h)
  refine ((modulesDirectedGlueData (ℳ.shift m)).chartSectionsIso W hV).toLinearEquiv.injective ?_
  refine Eq.trans (chartSectionsIso_localApp_moduleSheafTwistChartHom ℳ m W hV p₁ a b) ?_
  refine Eq.trans ?_ (modulePushforwardMap_chartSectionsIso (ℳ.shift m) h hV _)
  refine Eq.trans ?_ (congrArg
    (fun z ↦ ((modulePushforwardMap (ℳ.shift m) h).val.app (op V₀)).hom z)
    (chartSectionsIso_localApp_moduleSheafTwistChartHom ℳ m W' hV' p₂ a b)).symm
  refine Eq.trans ?_ (modulePushforwardMap_moduleChartTwistHom ℳ h m _ _).symm
  exact congrArg₂ (fun z w ↦ ((moduleChartTwistHom ℳ W m).val.app
      (op (relativeProjChart s W ⁻¹ᵁ V₀))).hom
        (RelativeVeryAmple.tmulSection (moduleChart ℳ W) (twistChart s m W)
          (op (relativeProjChart s W ⁻¹ᵁ V₀)) z w))
    (modulePushforwardMap_chartSectionsIso ℳ h hV a).symm
    (twistPushforwardMap_twistSectionsIso s m h hV b).symm

/-- The restrictions to the charts over any two affine opens agree on the overlap. -/
theorem localApp_moduleSheafTwistChartHom_eq (m : ℤ) (W W' : s.base.affineOpens)
    (U₁ : (AlgebraicGeometry.Proj (s.sectionRingGrading W.1)).Opens)
    (U₂ : (AlgebraicGeometry.Proj (s.sectionRingGrading W'.1)).Opens)
    (V : (relativeProj s).Opens)
    (h₁ : relativeProjChart s W ''ᵁ U₁ = V) (h₂ : relativeProjChart s W' ''ᵁ U₂ = V) :
    localApp (relativeProjChart s W) (moduleSheafTwistChartHom ℳ m W) h₁ =
      localApp (relativeProjChart s W') (moduleSheafTwistChartHom ℳ m W') h₂ :=
  localApp_relativeProjChart_eq_of_nested (moduleSheafTwistChartHom ℳ m)
    (fun _ _ hle _ _ _ q₁ q₂ ↦ (localApp_moduleSheafTwistChartHom_eq_of_le ℳ m hle q₂ q₁).symm)
    W W' U₁ U₂ V h₁ h₂

/-- The canonical morphism `ℳ~ ⊗ 𝒪(m) ⟶ ℳ(m)~` on the relative `Proj`, glued from the morphisms of
[Stacks, Tag 01MT] on the charts. -/
def moduleSheafTwistHom (m : ℤ) :
    tensorModules (relativeProj s) (moduleSheaf ℳ) (twistSheaf s m) ⟶ moduleSheaf (ℳ.shift m) :=
  AlgebraicGeometry.ModuleHomGlue.glueHom (relativeProjChart s)
    (iSup_opensRange_relativeProjChart s)
    (moduleSheafTwistChartHom ℳ m) (localApp_moduleSheafTwistChartHom_eq ℳ m)

/-- The restriction of `ℳ~ ⊗ 𝒪(m) ⟶ ℳ(m)~` to the chart over an affine open. -/
theorem restrictFunctor_map_moduleSheafTwistHom (m : ℤ) (W : s.base.affineOpens) :
    (Scheme.Modules.restrictFunctor (relativeProjChart s W)).map (moduleSheafTwistHom ℳ m) =
      moduleSheafTwistChartHom ℳ m W :=
  restrictFunctor_map_glueHom _ _ _ _ W

/-! ### Generation in degree one -/

/-- If `𝒜` is generated in degree one, then `ℳ~ ⊗ 𝒪(m) ⟶ ℳ(m)~` is an isomorphism. -/
theorem isIso_moduleSheafTwistHom
    (hgen : ∀ W : s.base.affineOpens, s.IsLocallyDegreeOneGenerated W.1) (m : ℤ) :
    IsIso (moduleSheafTwistHom ℳ m) :=
  isIso_glueHom _ _ _ _ fun W ↦
    isIso_restrictTensorModulesHom _ _ _ _ _ (isIso_moduleChartTwistHom ℳ W (hgen W) m)

/-- The isomorphism `ℳ~ ⊗ 𝒪(m) ≅ ℳ(m)~` on the relative `Proj` of an algebra generated in degree
one. -/
def moduleSheafTwistIso
    (hgen : ∀ W : s.base.affineOpens, s.IsLocallyDegreeOneGenerated W.1) (m : ℤ) :
    tensorModules (relativeProj s) (moduleSheaf ℳ) (twistSheaf s m) ≅ moduleSheaf (ℳ.shift m) :=
  have := isIso_moduleSheafTwistHom ℳ hgen m
  asIso (moduleSheafTwistHom ℳ m)

/-- The isomorphism of associated sheaves attached to an isomorphism of graded modules. -/
@[simps]
def moduleSheafMapIso {ℳ 𝒩 : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra}
    [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] [∀ n : ℤ, (𝒩.piece n).IsQuasicoherent] (e : ℳ ≅ 𝒩) :
    moduleSheaf ℳ ≅ moduleSheaf 𝒩 where
  hom := moduleSheafMap e.hom
  inv := moduleSheafMap e.inv
  hom_inv_id := by rw [← moduleSheafMap_comp, e.hom_inv_id, moduleSheafMap_id]
  inv_hom_id := by rw [← moduleSheafMap_comp, e.inv_hom_id, moduleSheafMap_id]

/-- If `𝒜` is generated in degree one, then `ℳ(m)~ ≅ ℳ~ ⊗ 𝒪(1)^{⊗m}` on the relative `Proj` for
every integer `m`.  The isomorphism is obtained from `moduleSheafTwistIso` for `m = 1` and all
shifts of `ℳ`. -/
theorem nonempty_moduleSheaf_shift_iso
    (hgen : ∀ W : s.base.affineOpens, s.IsLocallyDegreeOneGenerated W.1) (m : ℤ) :
    have := s.isInvertibleModule_twistSheaf hgen 1
    Nonempty (moduleSheaf (ℳ.shift m) ≅ tensorModules (relativeProj s) (moduleSheaf ℳ)
      (Stacks.Ample.tensorPowModule (relativeProj s) (twistSheaf s 1) m)) :=
  have := s.isInvertibleModule_twistSheaf hgen 1
  nonempty_iso_tensorModules_tensorPowModule (twistSheaf s 1) (moduleSheaf ℳ)
    (fun n ↦ moduleSheaf (ℳ.shift n)) (moduleSheafTwistIso ℳ hgen 1)
    (fun n ↦ moduleSheafTwistIso (ℳ.shift n) hgen 1 ≪≫ moduleSheafMapIso (ℳ.shiftShiftIso n 1)) m

end Stacks.RelativeProj.Situation
