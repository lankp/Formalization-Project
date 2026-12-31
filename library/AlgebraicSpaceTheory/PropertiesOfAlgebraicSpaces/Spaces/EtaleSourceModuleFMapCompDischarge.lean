/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSourceModuleFMapCompDischarge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModulePullbackCompCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFMapCompChartFormula
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCompIsoSheafTransfer

/-!
# The sections of the pullback of a quasi-coherent module over affine charts

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `M` an `𝒪_Y`-module.

## Main definitions

* `AlgebraicGeometry.Space.moduleFMapCompCounit`: for `pU : X' ⟶ X`, the composition with the counit
  of the direct image along `pU`, from morphisms from `M` to `pU_* N` along `f` to morphisms from
  `M` to `N` along `pU ≫ f`.

## Main results

* `AlgebraicGeometry.Space.bijective_moduleFMapCompCounit`: it is a bijection.
* `AlgebraicGeometry.Space.isIso_modulePullbackEtaleSourceComparison`: for `pU` étale, the
  comparison `(pU ≫ f)^* M ⟶ (f^* M)|_{X'}` is an isomorphism.
* `AlgebraicGeometry.Space.bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite`: for
  `M` quasi-coherent and an affine étale chart `U` of `X` above an affine étale chart `V` of `Y`,
  the map `𝒪_X(U) ⊗ M(V) ⟶ (f^* M)(U)` is bijective.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- A morphism of modules along `f` is determined by the morphism `G ⟶ f_* F` that it defines. -/
theorem moduleFMapHom_injective (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) :
    Function.Injective (moduleFMapHom B S hS f F G) :=
  Function.LeftInverse.injective (modulePushforwardHomFMap_moduleFMapHom B S hS f F G)

section Source

variable {X' : AlgebraicSpaces B S hS} (pU : X' ⟶ X) (f : X ⟶ Y)
    (hU : IsEtale B S hS pU.hom) (N : Modules.{u, u} B S hS X'.1 X'.2)
    (M : Modules.{u, u} B S hS Y.1 Y.2)
    (ι : modulePushforward B S hS pU ⋙ modulePushforward B S hS f ≅
      modulePushforward B S hS (pU ≫ f))

/-- The composition of a morphism from `M` to `pU_* N` along `f` with the counit of the direct image
along `pU`, a morphism from `M` to `N` along `pU ≫ f`. -/
noncomputable def moduleFMapCompCounit
    (ξ : ModuleFMap B S hS f ((modulePushforward B S hS pU).obj N) M) :
    ModuleFMap B S hS (pU ≫ f) N M :=
  ModuleFMap.compOfIso B S hS pU f N ((modulePushforward B S hS pU).obj N) M ξ
    (modulePushforwardCounit B S hS pU N) ι

/-- On the morphisms to direct images, composition with the counit is composition with the
isomorphism of `pU_*` followed by `f_*` with `(pU ≫ f)_*`. -/
private theorem moduleFMapCompHom_modulePushforwardCounit
    (ξ : ModuleFMap B S hS f ((modulePushforward B S hS pU).obj N) M) :
    moduleFMapCompHom B S hS pU f N ((modulePushforward B S hS pU).obj N) M ξ
        (modulePushforwardCounit B S hS pU N) ι =
      moduleFMapHom B S hS f ((modulePushforward B S hS pU).obj N) M ξ ≫ ι.hom.app N := by
  rw [moduleFMapCompHom_eq, moduleFMapHom_modulePushforwardCounit,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The morphism `M ⟶ (pU ≫ f)_* N` of the composite with the counit is that of the given morphism
followed by the isomorphism of direct images. -/
theorem moduleFMapHom_moduleFMapCompCounit
    (ξ : ModuleFMap B S hS f ((modulePushforward B S hS pU).obj N) M) :
    moduleFMapHom B S hS (pU ≫ f) N M (moduleFMapCompCounit B S hS pU f N M ι ξ) =
      moduleFMapHom B S hS f ((modulePushforward B S hS pU).obj N) M ξ ≫ ι.hom.app N :=
  (moduleFMapHom_modulePushforwardHomFMap B S hS (pU ≫ f) N M
      (moduleFMapCompHom B S hS pU f N ((modulePushforward B S hS pU).obj N) M ξ
        (modulePushforwardCounit B S hS pU N) ι)).trans
    (moduleFMapCompHom_modulePushforwardCounit B S hS pU f N M ι ξ)

/-- Composition with the counit of the direct image along `pU` is a bijection from morphisms along
`f` to morphisms along `pU ≫ f`. -/
theorem bijective_moduleFMapCompCounit :
    Function.Bijective (moduleFMapCompCounit B S hS pU f N M ι) := by
  have hhom := moduleFMapHom_moduleFMapCompCounit B S hS pU f N M ι
  refine ⟨Function.Injective.of_comp (f := moduleFMapHom B S hS (pU ≫ f) N M) ?_, fun ζ ↦ ?_⟩
  · rw [show moduleFMapHom B S hS (pU ≫ f) N M ∘ moduleFMapCompCounit B S hS pU f N M ι = _ from
      funext hhom]
    exact fun ξ ζ h ↦ moduleFMapHom_injective B S hS f ((modulePushforward B S hS pU).obj N) M
      ((Iso.cancel_iso_hom_right _ _ (ι.app N)).mp h)
  · refine ⟨modulePushforwardHomFMap B S hS f ((modulePushforward B S hS pU).obj N) M
      (moduleFMapHom B S hS (pU ≫ f) N M ζ ≫ ι.inv.app N), ?_⟩
    refine moduleFMapHom_injective B S hS (pU ≫ f) N M ?_
    refine (hhom _).trans ?_
    refine Eq.trans (congrArg (fun a ↦ a ≫ ι.hom.app N)
      (moduleFMapHom_modulePushforwardHomFMap B S hS f
        ((modulePushforward B S hS pU).obj N) M _)) ?_
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

variable (e : ChartDiagram B S hS X'.1 Y.1 (pU ≫ f).hom)

/-- For `pU` étale, a chart diagram `e` over `pU ≫ f` is the composite of the diagram of the
identity of `e.U` and the diagram `ChartDiagram.postcompSource` over `f`. -/
private theorem chartDiagram_comp_etaleUnit_postcompSource :
    ChartDiagram.comp B S hS pU f (ChartDiagram.etaleUnit B S hS pU hU e.U).g
        (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e).g
        (ChartDiagram.etaleUnit B S hS pU hU e.U).comm
        (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e).comm = e :=
  ChartDiagram.ext B S hS _ _ rfl rfl (heq_of_eq (Category.id_comp e.g))

/-- The value of the composite with the counit at a chart diagram `e` over `pU ≫ f` is the counit
applied to the value of the given morphism at the diagram `ChartDiagram.postcompSource`. -/
theorem moduleFMapCompCounit_app
    (hι : (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map (ι.hom.app N) =
      (smallToposMorphismTypeUComp B S hS pU f).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X')).obj N))
    (ξ : ModuleFMap B S hS f ((modulePushforward B S hS pU).obj N) M)
    (s : M.val.obj (op e.V)) :
    (moduleFMapCompCounit B S hS pU f N M ι ξ).app e s =
      (modulePushforwardCounit B S hS pU N).app (ChartDiagram.etaleUnit B S hS pU hU e.U)
        (ξ.app (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e) s) := by
  refine Eq.trans (eq_of_heq (FMap.app_heq B S hS
    (ModuleFMap.toFMap B S hS (moduleFMapCompCounit B S hS pU f N M ι ξ))
    (chartDiagram_comp_etaleUnit_postcompSource B S hS pU f hU e) (HEq.refl s))).symm ?_
  exact ModuleFMap.compOfIso_app B S hS pU f
    (ChartDiagram.etaleUnit B S hS pU hU e.U).g
    (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e).g
    (ChartDiagram.etaleUnit B S hS pU hU e.U).comm
    (ChartDiagram.postcompSource B S hS pU f hU (pU ≫ f) rfl e).comm
    N ((modulePushforward B S hS pU).obj N) M ξ (modulePushforwardCounit B S hS pU N) ι hι s

/-- For `pU` étale, composition with the comparison `(pU ≫ f)^* M ⟶ (f^* M)|_{X'}` is a bijection on
morphisms to every module. -/
theorem bijective_comp_modulePullbackEtaleSourceComparison :
    Function.Bijective
      (fun u : (etaleModulePullback B S hS pU hU).obj ((modulePullback B S hS f).obj M) ⟶ N ↦
        modulePullbackEtaleSourceComparison B S hS pU f hU (pU ≫ f) rfl M ≫ u) := by
  let ι := modulePushforwardCompIso B S hS pU f
  have key := modulePullbackFMapEquiv_comp_modulePullbackEtaleSourceComparison
    B S hS pU f hU M N (moduleFMapCompCounit B S hS pU f N M ι)
      fun ξ e s ↦ moduleFMapCompCounit_app B S hS pU f hU N M ι e
        (moduleSheafFunctor_map_modulePushforwardCompIso_hom_app B S hS pU f N) ξ s
  refine ((modulePullbackFMapEquiv B S hS (pU ≫ f) N M).comp_bijective _).1 ?_
  rw [show _ ∘ _ = _ from funext key]
  exact (bijective_moduleFMapCompCounit B S hS pU f N M ι).comp
    (bijective_moduleFMapOfEtaleSourceHom B S hS pU f hU M N)

/-- For `pU` étale and `k = pU ≫ f`, the comparison `k^* M ⟶ (f^* M)|_{X'}` is an isomorphism. -/
theorem isIso_modulePullbackEtaleSourceComparison (k : X' ⟶ Y) (hk : pU ≫ f = k) :
    IsIso (modulePullbackEtaleSourceComparison B S hS pU f hU k hk M) := by
  subst hk
  exact isIso_of_coyoneda_map_bijective _ fun N ↦
    bijective_comp_modulePullbackEtaleSourceComparison B S hS pU f hU N M

/-- For `pU` étale and `k = pU ≫ f`, the comparison `k^* M ⟶ (f^* M)|_{X'}` is bijective on the
sections over every chart. -/
theorem bijective_modulePullbackEtaleSourceComparison_val_app (k : X' ⟶ Y) (hk : pU ≫ f = k)
    (W : SmallEtale B S hS X'.1) :
    Function.Bijective
      ((modulePullbackEtaleSourceComparison B S hS pU f hU k hk M).val.app (op W)) :=
  have := isIso_modulePullbackEtaleSourceComparison B S hS pU f hU M k hk
  SheafOfModules.bijective_iso_hom_val_app
    (asIso (modulePullbackEtaleSourceComparison B S hS pU f hU k hk M)) (op W)

end Source

/-- Let `M` be a quasi-coherent `𝒪_Y`-module and `d` a diagram of affine étale charts over
`f : X ⟶ Y`. The comparison `𝒪_X(d.U) ⊗ M(d.V) ⟶ (f^* M)(d.U)` is bijective. -/
theorem bijective_modulePullbackChartBaseChange_of_isQuasicoherentOnSite (f : X ⟶ Y)
    (M : Modules.{u, u} B S hS Y.1 Y.2) (hM : M.IsQuasicoherentOnSite)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (haU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U))
    (haV : IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V)) :
    letI := chartDiagramAlgebra B S hS f d
    Function.Bijective (modulePullbackChartBaseChange B S hS f M d) :=
  bijective_modulePullbackChartBaseChange_of_bijective_etaleSource B S hS f M hM d haU haV
    (bijective_modulePullbackEtaleSourceComparison_val_app B S hS
      (chartToSpace B S hS X d.U) f (isEtale_chartToSpace B S hS X d.U) M
      (chartSpaceMapOver B S hS d.g ≫ chartToSpace B S hS Y d.V)
      (chartSpaceMapOver_comp_chartToSpace B S hS f d.g d.comm.symm).symm
      (chartSpaceIdChartDiagram B S hS f d).U)

end AlgebraicGeometry.Space
