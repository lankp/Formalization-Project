/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FreeModuleCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections

/-!
# Free modules are cartesian on affine charts

Let $F$ be an algebraic space. For a morphism $V → U$ of affine étale charts and a free $𝒪_F$-module
$G$, the map $𝒪_F(V) ⊗_{𝒪_F(U)} G(U) → G(V)$ is bijective.

## Main results

* `AlgebraicGeometry.Space.bijective_sectionsBaseChange_of_finsuppEquiv`: a criterion for the
  bijectivity of the base change map.
* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_free`: free $𝒪_F$-modules are cartesian on
  affine charts.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 0935](https://stacks.math.columbia.edu/tag/0935)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite SheafOfModules

universe u m

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### Restriction of sections of a free module -/

/-- The restriction of a section of a free $𝒪_F$-module given by a finitely supported family of
functions is given by the restrictions of these functions. -/
theorem freeSectionsMap_restrict (I : Type u) {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (x : I →₀ chartRing B S hS F hF U) :
    (SheafOfModules.free
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
          I).val.map f.op
        ((DCAG.Sites.freeSectionsMap
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
          I (op U)).hom x) =
      (DCAG.Sites.freeSectionsMap
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
          I (op V)).hom
        (Finsupp.mapRange (chartRestrict (hF := hF) f) (map_zero _) x) := by
  have h : ((SheafOfModules.free
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
          I).val.map f.op).hom.toAddMonoidHom.comp
        (DCAG.Sites.freeSectionsMap
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
          I (op U)).hom.toAddMonoidHom =
      (DCAG.Sites.freeSectionsMap
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
          I (op V)).hom.toAddMonoidHom.comp
        (Finsupp.mapRange.addMonoidHom (chartRestrict (hF := hF) f).toAddMonoidHom) := by
    refine Finsupp.addHom_ext ?_
    intro i r
    change (SheafOfModules.free
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
          I).val.map f.op
        ((DCAG.Sites.freeSectionsMap
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
          I (op U)).hom
          (Finsupp.single i r)) =
      (DCAG.Sites.freeSectionsMap
          (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
          I (op V)).hom
        (Finsupp.mapRange (chartRestrict (hF := hF) f) (map_zero _) (Finsupp.single i r))
    rw [DCAG.Sites.freeSectionsMap_single, Finsupp.mapRange_single,
      DCAG.Sites.freeSectionsMap_single]
    exact (PresheafOfModules.naturality_apply
      (ιFree (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
        i).val f.op r).symm
  exact DFunLike.congr_fun h x

/-- For a ring map `φ : R →+* A`, the isomorphism $A ⊗_R R^{(I)} ≅ A^{(I)}$ sends $b ⊗ p$ to the
product of `b` with the image of `p`. -/
theorem smul_mapRange_eq_finsuppScalarRight {R A : Type u} [CommRing R] [CommRing A]
    (φ : R →+* A) (I : Type*) [DecidableEq I] (b : A) (p : I →₀ R) :
    letI := φ.toAlgebra
    b • Finsupp.mapRange φ (map_zero φ) p =
      TensorProduct.finsuppScalarRight R A A I (TensorProduct.tmul R b p) := by
  let _ := φ.toAlgebra
  refine Finsupp.ext fun i ↦ ?_
  rw [TensorProduct.finsuppScalarRight_apply_tmul_apply]
  change b * φ (p i) = p i • b
  exact mul_comm b (φ (p i))

/-! ### Base change of free modules -/

/-- If the sections of `M` over the étale charts `U` and `V` are free with a common index set,
compatibly with restriction along `f : V ⟶ U`, then the base change map of `M` along `f` is
bijective. -/
theorem bijective_sectionsBaseChange_of_finsuppEquiv {M : Modules.{u, m} B S hS F hF}
    {I : Type*} {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (θU : (M.val.obj (op U)) ≃ₗ[chartRing B S hS F hF U] (I →₀ chartRing B S hS F hF U))
    (θV : (M.val.obj (op V)) ≃ₗ[chartRing B S hS F hF V] (I →₀ chartRing B S hS F hF V))
    (hnat : ∀ (x : M.val.obj (op U)) (i : I),
      θV (chartRestrictLinear M f x) i = chartRestrict (hF := hF) f (θU x i)) :
    Function.Bijective (sectionsBaseChange M f) := by
  classical
  let _ := chartAlgebra (hF := hF) f
  let _ := chartSectionsModule M f
  have _ := chartSections_isScalarTower M f
  have key : ∀ z, θV (sectionsBaseChange M f z) =
      TensorProduct.finsuppScalarRight (chartRing B S hS F hF U) (chartRing B S hS F hF V)
        (chartRing B S hS F hF V) I
        (LinearMap.lTensor (chartRing B S hS F hF V) θU.toLinearMap z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b y =>
      have hy : θV (chartRestrictLinear M f y) =
          Finsupp.mapRange (chartRestrict (hF := hF) f) (map_zero _) (θU y) :=
        Finsupp.ext fun i ↦ (hnat y i).trans (Finsupp.mapRange_apply ..).symm
      rw [sectionsBaseChange_tmul M f b y, map_smul, hy]
      exact smul_mapRange_eq_finsuppScalarRight (chartRestrict (hF := hF) f) I b (θU y)
    | add z w hz hw => simp only [map_add, hz, hw]
  refine (Function.Bijective.of_comp_iff' θV.bijective _).1 ?_
  rw [show ⇑θV ∘ ⇑(sectionsBaseChange M f) = _ from funext key]
  exact (TensorProduct.finsuppScalarRight (chartRing B S hS F hF U) (chartRing B S hS F hF V)
    (chartRing B S hS F hF V) I).bijective.comp
      (LinearEquiv.lTensor (chartRing B S hS F hF V) θU).bijective

/-- The base change map of the sections of a free $𝒪_F$-module along a morphism of affine étale
charts is bijective. -/
theorem bijective_sectionsBaseChange_free (I : Type u) {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    Function.Bijective (sectionsBaseChange (SheafOfModules.free
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
      I) f) := by
  classical
  set eU := LinearEquiv.ofBijective (DCAG.Sites.freeSectionsMap
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
      I (op U)).hom
    (bijective_freeSectionsMap_of_isAffine B S hS F hF I U hU)
  set eV := LinearEquiv.ofBijective (DCAG.Sites.freeSectionsMap
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
      I (op V)).hom
    (bijective_freeSectionsMap_of_isAffine B S hS F hF I V hV)
  refine bijective_sectionsBaseChange_of_finsuppEquiv f eU.symm eV.symm (fun x i ↦ ?_)
  obtain ⟨p, rfl⟩ : ∃ p, x = eU p := ⟨eU.symm x, (eU.apply_symm_apply x).symm⟩
  have hy : eV.symm (chartRestrictLinear (SheafOfModules.free
        (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))
        I) f (eU p))
      = Finsupp.mapRange (chartRestrict (hF := hF) f) (map_zero _) p := by
    refine (eV.symm_apply_eq).2 ?_
    rw [chartRestrictLinear_apply]
    exact freeSectionsMap_restrict (hF := hF) I f p
  rw [eU.symm_apply_apply]
  exact (congrArg (fun q : I →₀ chartRing B S hS F hF V ↦ q i) hy).trans Finsupp.mapRange_apply

/-- A free $𝒪_F$-module is cartesian on affine charts. -/
theorem isCartesianOnAffineCharts_free (I : Type u) :
    IsCartesianOnAffineCharts (SheafOfModules.free
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)) I) :=
  fun _ _ hU hV f ↦ bijective_sectionsBaseChange_free I f hU hV

end AlgebraicGeometry.Space

end
