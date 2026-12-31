/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChange/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.Finiteness.Descent
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.SliceTransport
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic

/-!
# Finite type descends along fpqc coverings

[Stacks, Tag 05AZ]: a quasi-coherent `𝒪_X`-module is of finite type as soon as its pullback to
every member of an fpqc covering is. This file proves it,
`DCAG.AlgebraicGeometry.FlatBaseChange.isFiniteType_of_pullback_fpqcCover`.

The statement is local on the base, so it suffices to treat an affine base. There a
quasi-compact fpqc covering is refined by a finite family of affine schemes flat over the base;
their coproduct is affine, flat and surjective over the base, hence faithfully flat on global
functions; and finite generation of modules descends along a faithfully flat ring map, which is
[Stacks, Tag 03C4] and is Mathlib's
`Module.Finite.of_finite_tensorProduct_of_faithfullyFlat`.

## Main results

* `DCAG.AlgebraicGeometry.FlatBaseChange.isFiniteType_of_openCover`: being of finite type is
  local on an open cover of a scheme.

## Implementation notes

The shape of the argument is that of
`AlgebraicGeometry.isFinitePresentation_of_pullback_fpqcCover`
(`library/SchemeTheory/Descent/Modules/FpqcFinitePresentation.lean`, [Stacks, Tag
05B0]), whose affine pieces are reused here in the finite-type form. The one ingredient the
finite-presentation file does not have an analogue of is the transport of
`SheafOfModules.IsFiniteType` from `M.restrict U.ι` to `M.over U` for an open `U` of a scheme;
it is `isFiniteType_over` here, proved from the generic site statement
`isFiniteType_pushforward` along the equivalence between the slice of the opens site at `U` and
the opens site of `U`. With that, locality is `DCAG.SheafOfModules.LocalKernel`'s
`isFiniteType_of_coversTop` and no finite global generating family is needed, which is why the
finite-presentation file's affine presentation machinery has no counterpart below.

Several invertibility and finite-type hypotheses are passed as *explicit* arguments rather than
as instances (`isFiniteType_pushforward` takes `hφ` and `hM` explicitly, and each use of
`DCAG.SheafOfModules.isFiniteType_of_iso` is preceded by a `have` that restates its source in
the spelling the iso uses). The reason is that instance search compares the objects at
`instances` transparency, where `(F ⋙ G).obj M` and `G.obj (F.obj M)` do not agree; an explicit
argument is checked at default transparency instead.

## References

* [Stacks Project, Tag 05AZ](https://stacks.math.columbia.edu/tag/05AZ)
* [Stacks Project, Tag 03C4](https://stacks.math.columbia.edu/tag/03C4)
* [Stacks Project, Tag 05B0](https://stacks.math.columbia.edu/tag/05B0)
* [Stacks Project, Tag 01B6](https://stacks.math.columbia.edu/tag/01B6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

universe u v

namespace DCAG.AlgebraicGeometry.FlatBaseChange

/-! ### The affine core -/

/-- The pullback of a module of finite type along a morphism of schemes is of finite type —
[Stacks, Tag 01B6] read for schemes. -/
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

/-- An equivalence of sites induces a continuous functor on every slice. -/
alias overPost_isContinuous_of_equivalence :=
  DCAG.AlgebraicGeometry.CoherentTFAE.isContinuous_overPost_of_isEquivalence

/-- If the restriction of `M` to an open subscheme `U` is of finite type, then so is the
localization `M.over U`. -/
theorem isFiniteType_over {X : Scheme.{u}} (U : X.Opens) (M : X.Modules)
    (hM : (M.restrict U.ι).IsFiniteType) : (M.over U).IsFiniteType := by
  have := hM
  have := DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_overEquiv_inverse U
    (M.restrict U.ι)
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    ((Scheme.Modules.overEquiv U).inverse.mapIso
        ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
      ((Scheme.Modules.overEquiv U).unitIso.app (M.over U)).symm)

/-- Being of finite type is local on the base, for a covering family of the final open indexed
by a small type. -/
theorem isFiniteType_of_coversTop_small {X : Scheme.{u}} (M : X.Modules) {I : Type v}
    [Small.{u} I] (U : I → X.Opens) (hU : (Opens.grothendieckTopology X).CoversTop U)
    (h : ∀ i, (M.over (U i)).IsFiniteType) : M.IsFiniteType := by
  let e := equivShrink I
  let U' : Shrink.{u} I → X.Opens := fun j => U (e.symm j)
  have hU' : (Opens.grothendieckTopology X).CoversTop U' := by
    intro Y
    refine (Opens.grothendieckTopology X).superset_covering ?_ (hU Y)
    intro Z g hg
    obtain ⟨i, ⟨g'⟩⟩ := hg
    exact ⟨e i, ⟨by simpa only [U', e.symm_apply_apply] using g'⟩⟩
  exact DCAG.SheafOfModules.LocalKernel.isFiniteType_of_coversTop M U' hU'
    fun j => h (e.symm j)

/-- **Being of finite type is local on an open cover of a scheme.** -/
theorem isFiniteType_of_openCover {X : Scheme.{u}} (M : X.Modules) (𝒲 : X.OpenCover.{v})
    [Small.{u} 𝒲.I₀]
    (h : ∀ i, ((Scheme.Modules.pullback (𝒲.f i)).obj M).IsFiniteType) : M.IsFiniteType := by
  let U (i : 𝒲.I₀) : X.Opens := (𝒲.f i).opensRange
  have hU : (Opens.grothendieckTopology X).CoversTop U :=
    (Opens.coversTop_iff (X : Type u) U).2 𝒲.isOpenCover_opensRange
  refine isFiniteType_of_coversTop_small M U hU fun i => ?_
  have hcomp := isFiniteType_pullback_comp (𝒲.f i).isoOpensRange.inv (𝒲.f i) M (h i)
  rw [(𝒲.f i).isoOpensRange_inv_comp] at hcomp
  have hr : (M.restrict (U i).ι).IsFiniteType :=
    have _ := hcomp
    DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      ((Scheme.Modules.restrictFunctorIsoPullback (U i).ι).app M).symm
  exact isFiniteType_over (U i) M hr

/-! ### Descent along an fpqc covering -/

/-- A quasi-compact fpqc covering of an affine scheme is refined, through open immersions, by a
finite affine covering by flat morphisms. -/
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

/-- The map out of the coproduct of a finite affine flat covering of an affine scheme is flat,
surjective and quasi-compact. -/
theorem affine_sigmaDesc_fpqc {S : Scheme.{u}} [IsAffine S]
    (𝒱 : Scheme.AffineCover.{v} @Flat S) [Finite 𝒱.I₀] [Small.{u} 𝒱.cover.I₀] :
    Flat (Sigma.desc 𝒱.cover.f) ∧ Surjective (Sigma.desc 𝒱.cover.f) ∧
      QuasiCompact (Sigma.desc 𝒱.cover.f) := by
  let _ : Finite 𝒱.cover.I₀ := ‹Finite 𝒱.I₀›
  have (j : 𝒱.cover.I₀) : IsAffine (𝒱.cover.X j) := inferInstanceAs (IsAffine (Spec (𝒱.X j)))
  have : IsAffine (∐ 𝒱.cover.X) := inferInstance
  have (j : 𝒱.cover.I₀) : Flat (𝒱.cover.f j) := 𝒱.map_prop j
  have : Surjective (Sigma.desc 𝒱.cover.f) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y, hy⟩ := 𝒱.covers x
    refine ⟨Sigma.ι 𝒱.cover.X (𝒱.idx x) y, ?_⟩
    calc (Sigma.desc 𝒱.cover.f) (Sigma.ι 𝒱.cover.X (𝒱.idx x) y)
        = (Sigma.ι 𝒱.cover.X (𝒱.idx x) ≫ Sigma.desc 𝒱.cover.f) y := rfl
      _ = (𝒱.cover.f (𝒱.idx x)) y :=
          congrArg (fun q : 𝒱.cover.X (𝒱.idx x) ⟶ S => q y)
            (Sigma.ι_comp_desc 𝒱.cover.f (𝒱.idx x))
      _ = x := hy
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end DCAG.AlgebraicGeometry.FlatBaseChange

end
