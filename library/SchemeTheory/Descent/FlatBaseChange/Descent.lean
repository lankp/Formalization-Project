/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChange/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic

/-!
# Modules of finite type and coverings

## Main results

* `DCAG.AlgebraicGeometry.FlatBaseChange.isFiniteType_pullback`: the pullback of a module of finite
  type is of finite type.
* `DCAG.AlgebraicGeometry.FlatBaseChange.isFiniteType_of_openCover`: finite type is local on an open
  cover.
* `DCAG.AlgebraicGeometry.FlatBaseChange.exists_finite_affine_refinement`: an fpqc covering of an
  affine scheme has a finite refinement by affine schemes.

## References

* [Stacks Project, Tag 01B6](https://stacks.math.columbia.edu/tag/01B6)
* [Stacks Project, Tag 05AZ](https://stacks.math.columbia.edu/tag/05AZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

universe u v

namespace DCAG.AlgebraicGeometry.FlatBaseChange

/-! ### Pullback -/

/-- The pullback of a module of finite type along a morphism of schemes is of finite type. -/
theorem isFiniteType_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    [M.IsFiniteType] : ((Scheme.Modules.pullback f).obj M).IsFiniteType :=
  AlgebraicGeometry.SheafOfModules.pullback_isFiniteType f.toLRSHom.toShHom M

/-- If `f^* M` is of finite type, then so is `(g ≫ f)^* M`. -/
private theorem isFiniteType_pullback_comp {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X)
    (M : X.Modules) (h : ((Scheme.Modules.pullback f).obj M).IsFiniteType) :
    ((Scheme.Modules.pullback (g ≫ f)).obj M).IsFiniteType :=
  have _ : ((Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback g).obj M).IsFiniteType :=
    have _ := h
    isFiniteType_pullback g _
  DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    ((Scheme.Modules.pullbackComp g f).app M)

/-! ### Locality on an open cover -/

/-- If the restriction of `M` to the open subscheme `U` is of finite type, then so is `M.over U`. -/
theorem isFiniteType_over {X : Scheme.{u}} (U : X.Opens) (M : X.Modules)
    (hM : (M.restrict U.ι).IsFiniteType) : (M.over U).IsFiniteType := by
  have := hM
  have := DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_overEquiv_inverse U
    (M.restrict U.ι)
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    ((Scheme.Modules.overEquiv U).inverse.mapIso
        ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
      ((Scheme.Modules.overEquiv U).unitIso.app (M.over U)).symm)

/-- If the `U i` cover `X` and every `M.over (U i)` is of finite type, then so is `M`. -/
theorem isFiniteType_of_coversTop_small {X : Scheme.{u}} (M : X.Modules) {I : Type v}
    [Small.{u} I] (U : I → X.Opens) (hU : (Opens.grothendieckTopology X).CoversTop U)
    (h : ∀ i, (M.over (U i)).IsFiniteType) : M.IsFiniteType := by
  let e := equivShrink I
  let U' : Shrink.{u} I → X.Opens := fun j ↦ U (e.symm j)
  have hU' : (Opens.grothendieckTopology X).CoversTop U' := by
    intro Y
    refine (Opens.grothendieckTopology X).superset_covering ?_ (hU Y)
    intro Z g hg
    obtain ⟨i, ⟨g'⟩⟩ := hg
    exact ⟨e i, ⟨by simpa only [U', e.symm_apply_apply] using g'⟩⟩
  exact DCAG.SheafOfModules.LocalKernel.isFiniteType_of_coversTop M U' hU'
    fun j ↦ h (e.symm j)

/-- If the pullbacks of `M` to the members of an open cover are of finite type, then so is `M`. -/
theorem isFiniteType_of_openCover {X : Scheme.{u}} (M : X.Modules) (𝒲 : X.OpenCover.{v})
    [Small.{u} 𝒲.I₀]
    (h : ∀ i, ((Scheme.Modules.pullback (𝒲.f i)).obj M).IsFiniteType) : M.IsFiniteType := by
  let U (i : 𝒲.I₀) : X.Opens := (𝒲.f i).opensRange
  have hU : (Opens.grothendieckTopology X).CoversTop U :=
    (Opens.coversTop_iff (X : Type u) U).2 𝒲.isOpenCover_opensRange
  refine isFiniteType_of_coversTop_small M U hU fun i ↦ ?_
  have hcomp := isFiniteType_pullback_comp (𝒲.f i).isoOpensRange.inv (𝒲.f i) M (h i)
  rw [(𝒲.f i).isoOpensRange_inv_comp] at hcomp
  have hr : (M.restrict (U i).ι).IsFiniteType :=
    have _ := hcomp
    DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      ((Scheme.Modules.restrictFunctorIsoPullback (U i).ι).app M).symm
  exact isFiniteType_over (U i) M hr

/-! ### Coverings of an affine scheme -/

/-- An fpqc covering of an affine scheme is refined through open immersions by a finite covering by
flat morphisms from affine schemes. -/
theorem exists_finite_affine_refinement
    {S : Scheme.{u}} [IsAffine S] (𝒰 : S.Cover.{v} Scheme.fpqcPrecoverage) :
    ∃ (𝒱 : Scheme.AffineCover.{v} @Flat S) (f : 𝒱.cover ⟶ 𝒰.forgetQc),
      Finite 𝒱.I₀ ∧ ∀ j, IsOpenImmersion (f.h₀ j) := by
  let _ : MorphismProperty.RespectsLeft (@Flat) (@IsOpenImmersion) :=
    (inferInstance : MorphismProperty.Respects (@Flat) (@IsOpenImmersion)).toRespectsLeft
  let _ : QuasiCompactCover 𝒰.forgetQc.toPreZeroHypercover :=
    Scheme.presieve₀_mem_qcPrecoverage_iff.mp (𝒰.mem₀ : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage S).1
  have : CompactSpace S := inferInstance
  exact QuasiCompactCover.exists_hom (P := @Flat) (𝒰 := 𝒰.forgetQc)

/-- The morphism from the coproduct of a finite covering of an affine scheme by flat morphisms from
affine schemes is flat, surjective and quasi-compact. -/
theorem affine_sigmaDesc_fpqc {S : Scheme.{u}} [IsAffine S]
    (𝒱 : Scheme.AffineCover.{v} @Flat S) [Finite 𝒱.I₀] [Small.{u} 𝒱.cover.I₀] :
    Flat (Sigma.desc 𝒱.cover.f) ∧ Surjective (Sigma.desc 𝒱.cover.f) ∧
      QuasiCompact (Sigma.desc 𝒱.cover.f) := by
  let _ : Finite 𝒱.cover.I₀ := ‹Finite 𝒱.I₀›
  have (j : 𝒱.cover.I₀) : IsAffine (𝒱.cover.X j) := inferInstanceAs (IsAffine (Spec (𝒱.X j)))
  have : IsAffine (∐ 𝒱.cover.X) := inferInstance
  have (j : 𝒱.cover.I₀) : Flat (𝒱.cover.f j) := 𝒱.map_prop j
  have : Surjective (Sigma.desc 𝒱.cover.f) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := 𝒱.covers x
    refine ⟨Sigma.ι 𝒱.cover.X (𝒱.idx x) y, ?_⟩
    calc (Sigma.desc 𝒱.cover.f) (Sigma.ι 𝒱.cover.X (𝒱.idx x) y)
        = (Sigma.ι 𝒱.cover.X (𝒱.idx x) ≫ Sigma.desc 𝒱.cover.f) y := rfl
      _ = (𝒱.cover.f (𝒱.idx x)) y :=
          congrArg (fun q : 𝒱.cover.X (𝒱.idx x) ⟶ S ↦ q y)
            (Sigma.ι_comp_desc 𝒱.cover.f (𝒱.idx x))
      _ = x := hy
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end DCAG.AlgebraicGeometry.FlatBaseChange
