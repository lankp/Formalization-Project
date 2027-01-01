/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentCartesianOnAffineCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.AffineEtaleCartesianModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleFibreProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianRelations
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.ModulesOnSites.CartesianLocalOnCover
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import SchemeTheory.Descent.SectionUniverseLift
public import SchemeTheory.TopologiesOnSchemes.CartesianModulesOnAffineSite
public import SchemeTheory.TopologiesOnSchemes.CartesianOfGlobalPresentation
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite

/-!
# Quasi-coherent modules on an algebraic space are cartesian on affine charts

Let `F` be an algebraic space over `S`. A module on the small étale site of `F` is quasi-coherent
if and only if, for every morphism `V ⟶ U` of affine étale charts, the base change
`𝒪(V) ⊗ M(U) ⟶ M(V)` is bijective.

## Main definitions

* `AlgebraicGeometry.Space.affineEtaleChartRings`: the presheaf of rings of functions on the affine
  étale charts of `F`.
* `DCAG.SheafOfModules.restrictionAlongContinuous`: the restriction of modules along a continuous
  functor of sites.

## Main results

* `AlgebraicGeometry.Space.isSheaf_of_cartesian_affineEtaleChart`: a cartesian presheaf of modules
  on the affine étale charts is a sheaf.
* `AlgebraicGeometry.Space.isIso_restrictionBaseChange_affineEtaleChart_of_isQuasicoherentOnSite`:
  a quasi-coherent sheaf of modules on the affine étale charts is cartesian.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_iff_isCartesianOnAffineCharts`: a module on the
  small étale site is quasi-coherent if and only if it is cartesian on affine charts.

## References

* [Stacks, Tag 03DX], for schemes
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r m t u₁ v₁ u₂ v₂

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The restriction of sheaves of modules over a sheaf of commutative rings `𝒪` along a continuous
functor `G` of sites, over the restriction of `𝒪`. -/
noncomputable abbrev restrictionAlongContinuous (G : D ⥤ C) [G.IsContinuous K J]
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{r})
    (h𝒪 : Presheaf.IsSheaf J (𝒪 ⋙ forget₂ CommRingCat RingCat)) :
    SheafOfModules.{max m r}
        (⟨𝒪 ⋙ forget₂ CommRingCat RingCat, h𝒪⟩ : Sheaf J RingCat.{r}) ⥤
      SheafOfModules.{max m r}
        ((G.sheafPushforwardContinuous RingCat.{r} K J).obj
          (⟨𝒪 ⋙ forget₂ CommRingCat RingCat, h𝒪⟩ : Sheaf J RingCat.{r})) :=
  _root_.SheafOfModules.pushforward (𝟙 _)

end DCAG.SheafOfModules

namespace DCAG.PresheafOfModules

/-- A map is bijective if and only if its conjugate by bijections is. -/
private theorem bijective_iff_of_comp_eq {α β γ δ : Type*} {φ : α → β} {ψ : γ → δ} {e : α → γ}
    {d : β → δ} (he : Function.Bijective e) (hd : Function.Bijective d) (h : d ∘ φ = ψ ∘ e) :
    Function.Bijective φ ↔ Function.Bijective ψ := by
  rw [← Function.Bijective.of_comp_iff _ he, ← h]
  exact (Function.Bijective.of_comp_iff' hd _).symm

/-- If the base change comparison along `f` of the lift of `N` to a larger universe is an
isomorphism, then that of `N` is bijective. -/
theorem bijective_restrictionBaseChange_of_uliftForPresentation
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Cᵒᵖ ⥤ CommRingCat.{r})
    (hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
    (N : SheafOfModules.{max m r}
      (⟨R ⋙ forget₂ CommRingCat RingCat, hR⟩ : Sheaf J RingCat.{r}))
    {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (h : IsIso (restrictionBaseChange.{u, v, r, max t m}
      (_root_.SheafOfModules.uliftForPresentation.{u, v, r, max m r, t} N).val f)) :
    Function.Bijective (restrictionBaseChange.{u, v, r, m} N.val f) := by
  have hb : Function.Bijective (restrictionBaseChange.{u, v, r, max t m}
      (_root_.SheafOfModules.uliftForPresentation.{u, v, r, max m r, t} N).val f) :=
    ConcreteCategory.bijective_of_isIso _
  let _ : Algebra (R.obj X) (R.obj Y) := (R.map f).hom.toAlgebra
  let d : ULift.{t} (N.val.obj Y) ≃ₗ[R.obj Y] (N.val.obj Y) := ULift.moduleEquiv
  let e : TensorProduct (R.obj X) (R.obj Y) (ULift.{t} (N.val.obj X)) ≃ₗ[R.obj Y]
      TensorProduct (R.obj X) (R.obj Y) (N.val.obj X) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (R.obj Y) (R.obj Y))
      ULift.moduleEquiv
  let L₁ : TensorProduct (R.obj X) (R.obj Y) (ULift.{t} (N.val.obj X)) →ₗ[R.obj Y]
      (N.val.obj Y) :=
    d.toLinearMap ∘ₗ (restrictionBaseChange.{u, v, r, max t m}
      (_root_.SheafOfModules.uliftForPresentation.{u, v, r, max m r, t} N).val f).hom
  let L₂ : TensorProduct (R.obj X) (R.obj Y) (ULift.{t} (N.val.obj X)) →ₗ[R.obj Y]
      (N.val.obj Y) :=
    (restrictionBaseChange.{u, v, r, m} N.val f).hom ∘ₗ e.toLinearMap
  have key : L₁ = L₂ := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b x =>
      refine Eq.trans ?_ (restrictionBaseChange_tmul N.val f b (ULift.down x)).symm
      refine (congrArg d (restrictionBaseChange_tmul.{u, v, r, max t m}
        (_root_.SheafOfModules.uliftForPresentation.{u, v, r, max m r, t} N).val f b x)).trans ?_
      refine (map_smul d b _).trans ?_
      rfl
  exact (bijective_iff_of_comp_eq e.bijective d.bijective (congrArg (⇑) key)).1 hb

/-- If the base change comparison along `f` of the restriction of `M` along `G` is bijective, then
so is that of `M` along `G.map f`. -/
theorem bijective_restrictionBaseChange_of_restriction
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (G : D ⥤ C)
    [G.IsContinuous K J]
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{r})
    (h𝒪 : Presheaf.IsSheaf J (𝒪 ⋙ forget₂ CommRingCat RingCat))
    (M : SheafOfModules.{max m r}
      (⟨𝒪 ⋙ forget₂ CommRingCat RingCat, h𝒪⟩ : Sheaf J RingCat.{r}))
    {X Y : D} (f : X ⟶ Y)
    (h : Function.Bijective (restrictionBaseChange.{u₂, v₂, r, m} (R := G.op ⋙ 𝒪)
      ((DCAG.SheafOfModules.restrictionAlongContinuous.{r, m, u₁, v₁, u₂, v₂}
        (K := K) G 𝒪 h𝒪).obj M).val f.op)) :
    Function.Bijective (restrictionBaseChange.{u₁, v₁, r, m} (R := 𝒪) M.val (G.map f).op) := h

end DCAG.PresheafOfModules

namespace AlgebraicGeometry.Space

open DCAG.PresheafOfModules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The presheaf of rings of functions on the affine étale charts of `F`. -/
abbrev affineEtaleChartRings : (AffineEtale B S hS F)ᵒᵖ ⥤ CommRingCat.{u} :=
  (AffineEtale.inclusion B S hS F).op ⋙ structurePresheaf B S hS F

/-- The restriction maps between the rings of affine étale charts are flat. -/
theorem flat_affineEtaleChartRings_map {U V : AffineEtale B S hS F} (f : U ⟶ V) :
    ((affineEtaleChartRings B S hS F).map f.op).hom.Flat := by
  change (((AffineEtale.toScheme B S hS F).map f).appTop).hom.Flat
  exact HasRingHomProperty.appTop (P := @Flat) _ (AffineEtale.flat_toScheme_map B S hS F f)

/-- For a finite covering of an affine étale chart by flat morphisms of affine étale charts, the
map from its ring to the product of the rings of the members is faithfully flat. -/
theorem faithfullyFlat_pi_affineEtaleChartRings {U : AffineEtale B S hS F}
    {I : Type v} [Finite I] (V : I → AffineEtale B S hS F) (g : ∀ i, V i ⟶ U)
    (hcover : ∀ x, ∃ i, x ∈ Set.range ((AffineEtale.toScheme B S hS F).map (g i)))
    (hflat : ∀ i, Flat ((AffineEtale.toScheme B S hS F).map (g i))) :
    (RingHom.pi
      (fun i ↦ ((affineEtaleChartRings B S hS F).map (g i).op).hom)).FaithfullyFlat := by
  change (RingHom.pi
    (fun i ↦ (((AffineEtale.toScheme B S hS F).map (g i)).appTop).hom)).FaithfullyFlat
  exact AlgebraicGeometry.Scheme.faithfullyFlat_pi_appTop
    (fun i ↦ (AffineEtale.toScheme B S hS F).obj (V i))
    (fun i ↦ (AffineEtale.toScheme B S hS F).map (g i)) hcover

/-- The rings of a fibre product square of affine étale charts form a pushout square. -/
theorem isPushout_affineEtaleChartRings
    {X Y Z P : AffineEtale B S hS F}
    {fst : P ⟶ X} {snd : P ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}
    (h : IsPullback fst snd a b) :
    IsPushout ((affineEtaleChartRings B S hS F).map a.op)
      ((affineEtaleChartRings B S hS F).map b.op)
      ((affineEtaleChartRings B S hS F).map fst.op)
      ((affineEtaleChartRings B S hS F).map snd.op) := by
  change IsPushout (((AffineEtale.toScheme B S hS F).map a).appTop)
    (((AffineEtale.toScheme B S hS F).map b).appTop)
    (((AffineEtale.toScheme B S hS F).map fst).appTop)
    (((AffineEtale.toScheme B S hS F).map snd).appTop)
  exact isPushout_appTop_of_isPullback
    (Functor.map_isPullback (AffineEtale.toScheme B S hS F) h)

/-- The rings of a fibre product square in a slice of the affine étale site form a pushout square.
-/
theorem isPushout_affineEtaleChartRings_over (U : AffineEtale B S hS F)
    {X Y Z P : Over U}
    {fst : P ⟶ X} {snd : P ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z}
    (h : IsPullback fst snd a b) :
    IsPushout (((Over.forget U).op ⋙ affineEtaleChartRings B S hS F).map a.op)
      (((Over.forget U).op ⋙ affineEtaleChartRings B S hS F).map b.op)
      (((Over.forget U).op ⋙ affineEtaleChartRings B S hS F).map fst.op)
      (((Over.forget U).op ⋙ affineEtaleChartRings B S hS F).map snd.op) := by
  have _ : PreservesLimitsOfShape WalkingCospan
      (Over.forget U ⋙ AffineEtale.toScheme B S hS F) := by
    apply comp_preservesLimitsOfShape
  have _ : IsAffine ((Over.forget U ⋙ AffineEtale.toScheme B S hS F).obj X) :=
    AffineEtale.isAffine_toScheme B S hS F X.left
  have _ : IsAffine ((Over.forget U ⋙ AffineEtale.toScheme B S hS F).obj Y) :=
    AffineEtale.isAffine_toScheme B S hS F Y.left
  have _ : IsAffine ((Over.forget U ⋙ AffineEtale.toScheme B S hS F).obj Z) :=
    AffineEtale.isAffine_toScheme B S hS F Z.left
  change IsPushout (((Over.forget U ⋙ AffineEtale.toScheme B S hS F).map a).appTop)
    (((Over.forget U ⋙ AffineEtale.toScheme B S hS F).map b).appTop)
    (((Over.forget U ⋙ AffineEtale.toScheme B S hS F).map fst).appTop)
    (((Over.forget U ⋙ AffineEtale.toScheme B S hS F).map snd).appTop)
  exact isPushout_appTop_of_isPullback
    (Functor.map_isPullback (Over.forget U ⋙ AffineEtale.toScheme B S hS F) h)

/-- A cartesian presheaf of modules on the affine étale site of `F` is a sheaf. -/
theorem isSheaf_of_cartesian_affineEtaleChart
    (M : PresheafOfModules.{max m (u + 1)}
      (affineEtaleChartRings B S hS F ⋙ forget₂ CommRingCat RingCat))
    (hM : ∀ {X Y : (AffineEtale B S hS F)ᵒᵖ} (f : X ⟶ Y),
      IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)} M f)) :
    Presheaf.IsSheaf (AffineEtale.topology B S hS F) M.presheaf := by
  refine isSheaf_of_cartesian_of_flat_covers.{u, u + 1, u, max m (u + 1), u, u + 1}
    (AffineEtale.toScheme B S hS F) (affineEtaleChartRings B S hS F) ?_ ?_ M hM
    (AffineEtale.precoverage B S hS F) ?_
  · intro U E _ hE
    obtain ⟨hcov, hfl⟩ := (Scheme.presieve₀_mem_precoverage_iff
      (E.map (AffineEtale.toScheme B S hS F))).mp hE
    exact faithfullyFlat_pi_affineEtaleChartRings B S hS F E.X E.f hcov hfl
  · intro _ _ _ _ _ _ _ _ h
    exact isPushout_affineEtaleChartRings B S hS F h
  · intro U P hP
    obtain ⟨E, rfl, hE⟩ := hP
    refine ⟨E, rfl, hE.2, ?_⟩
    obtain ⟨hs, het⟩ := (Scheme.presieve₀_mem_precoverage_iff
      (E.map (AffineEtale.toScheme B S hS F))).mp hE.1.2
    exact (Scheme.presieve₀_mem_precoverage_iff _).mpr
      ⟨hs, fun i ↦ by have := het i; infer_instance⟩

/-- A cartesian presheaf of modules on a slice of the affine étale site of `F` is a sheaf. -/
theorem isSheaf_of_cartesian_affineEtaleChart_over (U : AffineEtale B S hS F)
    (M : PresheafOfModules.{max m (u + 1)}
      ((Over.forget U).op ⋙ affineEtaleChartRings B S hS F ⋙ forget₂ CommRingCat RingCat))
    (hM : ∀ {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y),
      IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)}
        (R := (Over.forget U).op ⋙ affineEtaleChartRings B S hS F) M f)) :
    Presheaf.IsSheaf ((AffineEtale.topology B S hS F).over U) M.presheaf := by
  have _ : PreservesLimitsOfShape WalkingCospan
      (Over.forget U ⋙ AffineEtale.toScheme B S hS F) := by
    apply comp_preservesLimitsOfShape
  refine isSheaf_of_cartesian_of_flat_refinements.{u, u + 1, u, m, u}
    (Over.forget U ⋙ AffineEtale.toScheme B S hS F)
    ((Over.forget U).op ⋙ affineEtaleChartRings B S hS F) ?_ ?_ M hM _ ?_
  · intro V E _ hE
    obtain ⟨hcov, hfl⟩ := (Scheme.presieve₀_mem_precoverage_iff
      (E.map (Over.forget U ⋙ AffineEtale.toScheme B S hS F))).mp hE
    exact faithfullyFlat_pi_affineEtaleChartRings B S hS F (fun k ↦ (E.X k).left)
      (fun k ↦ (E.f k).left) hcov hfl
  · intro _ _ _ _ _ _ _ _ h
    exact isPushout_affineEtaleChartRings_over B S hS F U h
  · intro V T hT
    exact DCAG.Sites.exists_finite_flat_refinement_over
      (AffineEtale.toScheme B S hS F) (AffineEtale.precoverage B S hS F)
      (finite_and_mem_flatPrecoverage_of_mem_affineEtalePrecoverage B S hS F) U T hT

/-- A sheaf of modules on the affine étale site of `F` which has a global presentation on the slice
over `U` is cartesian on that slice. -/
theorem isIso_restrictionBaseChange_chart_over_of_hasGlobalPresentation
    (hRing : Presheaf.IsSheaf (AffineEtale.topology B S hS F)
      (affineEtaleChartRings B S hS F ⋙ forget₂ CommRingCat RingCat))
    (M : SheafOfModules.{max m (u + 1)}
      (⟨affineEtaleChartRings B S hS F ⋙ forget₂ CommRingCat RingCat, hRing⟩ :
        Sheaf (AffineEtale.topology B S hS F) RingCat.{u}))
    (U : AffineEtale B S hS F) (hM : (M.over U).HasGlobalPresentation)
    {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y) :
    IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)}
      (R := (Over.forget U).op ⋙ affineEtaleChartRings B S hS F) (M.over U).val f) := by
  apply isIso_restrictionBaseChange_of_hasGlobalPresentation.{u + 1, u, u, m}
    ((Over.forget U).op ⋙ affineEtaleChartRings B S hS F)
    (Sheaf.over (⟨affineEtaleChartRings B S hS F ⋙ forget₂ CommRingCat RingCat, hRing⟩ :
      Sheaf (AffineEtale.topology B S hS F) RingCat.{u}) U).property
    (fun N hN ↦ isSheaf_of_cartesian_affineEtaleChart_over B S hS F U N hN)
    (M.over U) hM f

/-- The base change of a covering family along `f` is a covering family. -/
private theorem sieveOfArrows_pullback_fst_mem {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
    (J : GrothendieckTopology C) {U V : C} (f : U ⟶ V) {I : Type t} {W : I → C}
    (g : ∀ i, W i ⟶ V) (h : Sieve.ofArrows W g ∈ J V) :
    Sieve.ofArrows (fun i ↦ pullback f (g i)) (fun i ↦ pullback.fst f (g i)) ∈ J U := by
  refine J.superset_covering ?_ (J.pullback_stable f h)
  rintro Z k ⟨Y, a, b, ⟨i⟩, hk⟩
  have hm := Sieve.downward_closed _
    (Sieve.ofArrows_mk (fun i ↦ pullback f (g i)) (fun i ↦ pullback.fst f (g i)) i)
    (pullback.lift k a hk.symm)
  rwa [pullback.lift_fst] at hm

/-- A sheaf of modules on the affine étale site of `F` which is cartesian over each member of a
finite covering of `V` is cartesian along every morphism to `V`. -/
theorem isIso_restrictionBaseChange_affineEtaleChart_of_cover
    (M : PresheafOfModules.{max m (u + 1)}
      (affineEtaleChartRings B S hS F ⋙ forget₂ CommRingCat RingCat))
    (hs : Presheaf.IsSheaf (AffineEtale.topology B S hS F) M.presheaf)
    {V : AffineEtale B S hS F} {I : Type (u + 1)} [Finite I]
    (W : I → AffineEtale B S hS F) (gw : ∀ i, W i ⟶ V)
    (hcover : Sieve.ofArrows W gw ∈ AffineEtale.topology B S hS F V)
    (hcart : ∀ (i : I) {X Y : AffineEtale B S hS F} (x : X ⟶ W i) (y : Y ⟶ W i)
      (a : X ⟶ Y), a ≫ y = x →
      IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)} M a.op))
    {U : AffineEtale B S hS F} (f : U ⟶ V) :
    IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)} M f.op) := by
  classical
  have hsT : Presieve.IsSheaf (AffineEtale.topology B S hS F)
      (M.presheaf ⋙ forget AddCommGrpCat) := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact (Presheaf.isSheaf_iff_isSheaf_comp (AffineEtale.topology B S hS F)
      M.presheaf (forget AddCommGrpCat)).mp hs
  have hsfV : Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat)
      (Presieve.ofArrows W gw) :=
    (Presieve.isSheafFor_iff_generate _).mpr (hsT _ hcover)
  have hsfU : Presieve.IsSheafFor (M.presheaf ⋙ forget AddCommGrpCat)
      (Presieve.ofArrows (fun i ↦ pullback f (gw i)) (fun i ↦ pullback.fst f (gw i))) :=
    (Presieve.isSheafFor_iff_generate _).mpr (hsT _ (sieveOfArrows_pullback_fst_mem _ f gw hcover))
  exact isIso_restrictionBaseChange_of_cover M f W gw
    (flat_affineEtaleChartRings_map B S hS F f) hsfV hsfU
    (fun i ↦ isPushout_affineEtaleChartRings B S hS F
      (IsPullback.of_hasPullback f (gw i)))
    (fun c ↦ isPushout_affineEtaleChartRings B S hS F
      (IsPullback.of_hasPullback f _))
    (fun i ↦ hcart i (pullback.snd f (gw i)) (𝟙 _) (pullback.snd f (gw i)) (by simp))
    (fun c ↦ hcart c.1 (pullback.snd f (pullback.fst (gw c.1) (gw c.2) ≫ gw c.1) ≫
      pullback.fst (gw c.1) (gw c.2)) (pullback.fst (gw c.1) (gw c.2))
      (pullback.snd f (pullback.fst (gw c.1) (gw c.2) ≫ gw c.1)) rfl)

/-- A quasi-coherent sheaf of modules on the affine étale site of `F` is cartesian. -/
theorem isIso_restrictionBaseChange_affineEtaleChart_of_isQuasicoherentOnSite
    (hRing : Presheaf.IsSheaf (AffineEtale.topology B S hS F)
      (affineEtaleChartRings B S hS F ⋙ forget₂ CommRingCat RingCat))
    (M : SheafOfModules.{max m (u + 1)}
      (⟨affineEtaleChartRings B S hS F ⋙ forget₂ CommRingCat RingCat, hRing⟩ :
        Sheaf (AffineEtale.topology B S hS F) RingCat.{u}))
    (hM : M.IsQuasicoherentOnSite)
    {U V : AffineEtale B S hS F} (f : U ⟶ V) :
    IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)} M.val f.op) := by
  classical
  obtain ⟨I, hI, W, g, hcover, hpres⟩ :=
    DCAG.SheafOfModules.exists_finite_globalPresentation_cover.{u + 1, u, u, m}
      (AffineEtale.precoverage B S hS F)
      (fun P hP ↦ (finite_and_mem_flatPrecoverage_of_mem_affineEtalePrecoverage B S hS F P hP).1) M
      hM V
  have hcart (i : I) {X Y : (Over (W i))ᵒᵖ} (a : X ⟶ Y) :=
    isIso_restrictionBaseChange_chart_over_of_hasGlobalPresentation B S hS F hRing M (W i)
      (hpres i) a
  have hcart' : ∀ (i : I) {X Y : AffineEtale B S hS F} (x : X ⟶ W i) (y : Y ⟶ W i)
      (a : X ⟶ Y), a ≫ y = x →
      IsIso (restrictionBaseChange.{u + 1, u, u, max m (u + 1)} M.val a.op) := by
    intro i X Y x y a ha
    exact hcart i (Quiver.Hom.op (Over.homMk (U := Over.mk x) (V := Over.mk y) a ha))
  exact isIso_restrictionBaseChange_affineEtaleChart_of_cover B S hS F M.val M.isSheaf W g
    hcover hcart' f

/-- The base change comparison of an `𝒪_F`-module along a morphism of étale charts is bijective if
and only if that of its lift to a larger universe is. -/
theorem bijective_sectionsBaseChange_uliftForPresentation_iff (G : Modules.{u, m} B S hS F hF)
    {U V : SmallEtale B S hS F} (f : V ⟶ U) :
    Function.Bijective
        (sectionsBaseChange (_root_.SheafOfModules.uliftForPresentation.{u + 1, u, u, m, t} G) f) ↔
      Function.Bijective (sectionsBaseChange G f) := by
  let _ := chartAlgebra (hF := hF) f
  let d : ULift.{t} (G.val.obj (op V)) ≃ₗ[chartRing B S hS F hF V] (G.val.obj (op V)) :=
    ULift.moduleEquiv
  let e : TensorProduct (chartRing B S hS F hF U) (chartRing B S hS F hF V)
        (ULift.{t} (G.val.obj (op U))) ≃ₗ[chartRing B S hS F hF V]
      TensorProduct (chartRing B S hS F hF U) (chartRing B S hS F hF V) (G.val.obj (op U)) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) ULift.moduleEquiv
  have key : d.toLinearMap ∘ₗ sectionsBaseChange
      (_root_.SheafOfModules.uliftForPresentation.{u + 1, u, u, m, t} G) f =
        sectionsBaseChange G f ∘ₗ e.toLinearMap := by
    let _ := chartSectionsModule G f
    have : IsScalarTower (chartRing B S hS F hF U) (chartRing B S hS F hF V)
        (G.val.obj (op V)) := chartSections_isScalarTower G f
    refine TensorProduct.AlgebraTensorModule.ext fun b x ↦ ?_
    refine (congrArg d (sectionsBaseChange_tmul _ f b x)).trans ?_
    refine (map_smul d b _).trans ?_
    exact (sectionsBaseChange_tmul G f b (ULift.down x)).symm
  exact bijective_iff_of_comp_eq e.bijective d.bijective (congrArg (⇑) key)

/-- The two forms of the base change comparison of an `𝒪_F`-module along a morphism of étale charts
agree: each sends `b ⊗ x` to `b` times the restriction of `x`. -/
theorem sectionsBaseChange_apply_eq_restrictionBaseChange (G : Modules.{u, max u m} B S hS F hF)
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (z : letI := chartAlgebra (hF := hF) f
      TensorProduct (chartRing B S hS F hF U) (chartRing B S hS F hF V) (G.val.obj (op U))) :
    sectionsBaseChange G f z =
      restrictionBaseChange.{u + 1, u, u, m} (R := structurePresheaf B S hS F) G.val f.op z := by
  let _ := chartAlgebra (hF := hF) f
  let _ := chartSectionsModule G f
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact ((map_add _ x y).trans (congrArg₂ (· + ·) hx hy)).trans (map_add _ x y).symm
  | tmul b x =>
    refine (sectionsBaseChange_tmul G f b x).trans ?_
    exact (restrictionBaseChange_tmul.{u + 1, u, u, m} G.val f.op b x).symm

/-- The base change comparison of an `𝒪_F`-module along a morphism of étale charts is bijective if
and only if its other form is an isomorphism. -/
theorem bijective_sectionsBaseChange_iff_isIso_restrictionBaseChange
    (G : Modules.{u, max u m} B S hS F hF) {U V : SmallEtale B S hS F} (f : V ⟶ U) :
    Function.Bijective (sectionsBaseChange G f) ↔
      IsIso (restrictionBaseChange.{u + 1, u, u, m} (R := structurePresheaf B S hS F)
        G.val f.op) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact Iff.of_eq (congrArg Function.Bijective
    (funext (sectionsBaseChange_apply_eq_restrictionBaseChange B S hS F hF G f)))

/-- The base change comparison of a quasi-coherent `𝒪_F`-module, with sections in a universe above
that of the small étale site, along a morphism of affine étale charts is bijective. -/
private theorem bijective_sectionsBaseChange_of_isQuasicoherentOnSite_aux
    (G : Modules.{u, max (u + 1) m} B S hS F hF) (hG : G.IsQuasicoherentOnSite)
    {U V : AffineEtale B S hS F}
    (f : (AffineEtale.inclusion B S hS F).obj V ⟶ (AffineEtale.inclusion B S hS F).obj U) :
    Function.Bijective (sectionsBaseChange G f) := by
  have hds : (AffineEtale.inclusion B S hS F).IsDenseSubsite
      (AffineEtale.topology B S hS F) (SmallEtale.topology B S hS F) :=
    (AffineEtale.inclusion_isSpecialCocontinuous B S hS F hF).2
  have hcc : (AffineEtale.inclusion B S hS F).IsCocontinuous
      (AffineEtale.topology B S hS F) (SmallEtale.topology B S hS F) :=
    (AffineEtale.inclusion_isSpecialCocontinuous B S hS F hF).1
  have hover (X : AffineEtale B S hS F) :
      (Over.post (X := X) (AffineEtale.inclusion B S hS F)).IsContinuous
        ((AffineEtale.topology B S hS F).over X)
        ((SmallEtale.topology B S hS F).over ((AffineEtale.inclusion B S hS F).obj X)) :=
    have := DCAG.Sites.overPost_isDenseSubsite (J := AffineEtale.topology B S hS F)
      (K := SmallEtale.topology B S hS F) (AffineEtale.inclusion B S hS F) X
    inferInstance
  have h₁ := DCAG.SheafOfModules.isQuasicoherentOnSite_restriction
    (J := SmallEtale.topology B S hS F) (K := AffineEtale.topology B S hS F)
    (AffineEtale.inclusion B S hS F)
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O) G hG
  have h₂ := isIso_restrictionBaseChange_affineEtaleChart_of_isQuasicoherentOnSite.{u, m}
    B S hS F _ _ (_root_.SheafOfModules.isQuasicoherentOnSite_uliftForPresentation h₁)
    ((AffineEtale.inclusion B S hS F).preimage f)
  have h₃ := bijective_restrictionBaseChange_of_restriction
    (J := SmallEtale.topology B S hS F) (K := AffineEtale.topology B S hS F)
    (AffineEtale.inclusion B S hS F) (structurePresheaf B S hS F) _ G _
    (bijective_restrictionBaseChange_of_uliftForPresentation.{u + 1, u, u, max (u + 1) m}
      (affineEtaleChartRings B S hS F) _ _ _ h₂)
  rw [(AffineEtale.inclusion B S hS F).map_preimage] at h₃
  exact (bijective_sectionsBaseChange_iff_isIso_restrictionBaseChange.{u, max (u + 1) m}
    B S hS F hF G f).2 ((ConcreteCategory.isIso_iff_bijective _).2 h₃)

/-- The base change comparison of a quasi-coherent `𝒪_F`-module along a morphism of affine étale
charts is bijective. -/
theorem bijective_sectionsBaseChange_of_isQuasicoherentOnSite
    (G : Modules.{u, m} B S hS F hF) (hG : G.IsQuasicoherentOnSite)
    {U V : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (f : V ⟶ U) :
    Function.Bijective (sectionsBaseChange G f) :=
  (bijective_sectionsBaseChange_uliftForPresentation_iff.{u, m, u + 1} B S hS F hF G f).1
    (bijective_sectionsBaseChange_of_isQuasicoherentOnSite_aux.{u, m} B S hS F hF _
      (_root_.SheafOfModules.isQuasicoherentOnSite_uliftForPresentation hG)
      (U := ⟨U, hU⟩) (V := ⟨V, hV⟩) f)

/-- A quasi-coherent `𝒪_F`-module is cartesian on affine charts. -/
theorem isCartesianOnAffineCharts_of_isQuasicoherentOnSite
    (G : Modules.{u, m} B S hS F hF) (hG : G.IsQuasicoherentOnSite) :
    IsCartesianOnAffineCharts G := fun _ _ hU hV f ↦
  bijective_sectionsBaseChange_of_isQuasicoherentOnSite B S hS F hF G hG hU hV f

/-- An `𝒪_F`-module is quasi-coherent if and only if it is cartesian on affine charts. -/
@[stacks 0H04 "(1) iff (3), for a module on the space"]
theorem isQuasicoherentOnSite_iff_isCartesianOnAffineCharts (G : Modules.{u, m} B S hS F hF) :
    G.IsQuasicoherentOnSite ↔ IsCartesianOnAffineCharts G :=
  ⟨isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF G,
    isQuasicoherentOnSite_of_isCartesianOnAffineCharts G⟩

end AlgebraicGeometry.Space

end
