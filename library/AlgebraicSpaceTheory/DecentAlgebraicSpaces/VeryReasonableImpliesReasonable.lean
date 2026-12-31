/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/VeryReasonableImpliesReasonable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableEtaleCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact

/-!
# Very reasonable algebraic spaces are reasonable

Let `X` be an algebraic space with a jointly surjective family of étale morphisms `U_i ⟶ X` from
schemes such that the projections `U_i ×_X U_i ⟶ U_i` are quasi-compact. Then every étale morphism
from an affine scheme to `X` has universally bounded fibres.

## Main results

* `AlgebraicGeometry.Space.hasUniversallyBoundedFibers_affineOpen_comp_of_isQuasiCompact`: the
  fibres of `W ⟶ X` are universally bounded for an affine open subscheme `W` of `U_i`
* `AlgebraicGeometry.Space.isReasonableSpace_of_isVeryReasonableSpace`: a very reasonable algebraic
  space is reasonable
* `AlgebraicGeometry.Space.isReasonable_of_isVeryReasonable`: a very reasonable morphism is
  reasonable

## References

* [Stacks Project, Tag 03JO](https://stacks.math.columbia.edu/tag/03JO)
* [Stacks Project, Tag 03JT](https://stacks.math.columbia.edu/tag/03JT)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03M5](https://stacks.math.columbia.edu/tag/03M5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `c : h_A ⟶ X` be an étale morphism from a scheme to an algebraic space such that the
projection `A ×_X A ⟶ A` is quasi-compact. Then the fibres of `O ⟶ X` are universally bounded for
every affine open subscheme `O` of `A`. -/
theorem hasUniversallyBoundedFibers_affineOpen_comp_of_isQuasiCompact
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (A : BigFppfOver B S hS) (c : yoneda.obj A ⟶ X)
    (hcEt : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf c)
    (hcqc : IsQuasiCompact B S hS (pullback.fst c c))
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) (hO : IsAffineOpen O) :
    HasUniversallyBoundedFibers B S hS (openSiteObject B S hS A O)
      (yoneda.map (openSiteObjectHom B S hS A O) ≫ c) := by
  let F := BigFppfOver.toScheme B S hS
  let χ := yoneda.map (openSiteObjectHom B S hS A O) ≫ c
  have hrep : yoneda.relativelyRepresentable c := hX.diagonal_representable.of_diag c
  have hsq : IsPullback (yoneda.map (hrep.snd χ)) (yoneda.map (hrep.fst' χ)) χ c :=
    (hrep.isPullback' χ).flip
  have : _root_.AlgebraicGeometry.Etale (F.map (hrep.fst' χ)) :=
    (etale_comp_of_scheme B S hS (openSiteObjectHom B S hS A O) c
      (inferInstanceAs (_root_.AlgebraicGeometry.Etale O.ι)) hcEt).property c _ _ hsq
  have hqc : IsQuasiCompact B S hS (yoneda.map (hrep.snd χ)) := isQuasiCompact_of_isPullback B S hS
    (IsPullback.of_bot' hsq (IsPullback.of_hasPullback c c)).flip hcqc
  have : _root_.AlgebraicGeometry.QuasiCompact (F.map (hrep.snd χ)) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).1
      (presheaf_quasiCompact_of_isQuasiCompact B S hS
        (Functor.relativelyRepresentable.map yoneda _) hqc)
  have : IsAffine O.toScheme := hO
  have : CompactSpace (F.obj (openSiteObject B S hS A O)) :=
    inferInstanceAs (CompactSpace O.toScheme)
  have : CompactSpace (F.obj (hrep.pullback χ)) :=
    _root_.AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace (F.map (hrep.snd χ))
  refine hasUniversallyBoundedFibers_of_baseChange_of_range_subset B S hS hX c χ ?_ hsq
    (hasUniversallyBoundedFibers_yoneda_map_of_etale B S hS _)
  rw [pointsMap_comp]
  exact Set.range_comp_subset_range _ _

/-- A very reasonable algebraic space is reasonable: `(ε) ⇒ (δ)` in [Stacks, Tag 03JX]. -/
@[stacks 03JX "(epsilon) implies (delta)"]
theorem isReasonableSpace_of_isVeryReasonableSpace
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (h : IsVeryReasonableSpace B S hS X) :
    IsReasonableSpace B S hS X := by
  obtain ⟨I, Ui, φ, hsurj, hφ⟩ := h
  have hcov (i : I) (y : (BigFppfOver.toScheme B S hS).obj (Ui i)) :
      ∃ O : ((BigFppfOver.toScheme B S hS).obj (Ui i)).Opens, IsAffineOpen O ∧ y ∈ O := by
    obtain ⟨O, hO, hyO, -⟩ :=
      _root_.AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
    exact ⟨O, hO, hyO⟩
  choose O hO hyO using hcov
  have hEt i := presheaf_etale_of_isEtale B S hS (hφ i).1
  refine isReasonableSpace_of_boundedEtaleCover B S hS X hX _ _
    (Presheaf.isLocallySurjective_sigmaDesc_refinement (BigFppfOver.topology B S hS)
      Ui φ (fun i y ↦ openSiteObject B S hS (Ui i) (O i y))
      (fun i y ↦ openSiteObjectHom B S hS (Ui i) (O i y)) (fun i ↦
        generate_ofArrows_mem_topology_of_openCover B S hS _ _
          (fun y ↦ inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion (O i y).ι))
          fun y ↦ ⟨y, ⟨y, hyO i y⟩, rfl⟩) hsurj)
    (fun k ↦ etale_comp_of_scheme B S hS (openSiteObjectHom B S hS (Ui k.1) (O k.1 k.2)) (φ k.1)
      (inferInstanceAs (_root_.AlgebraicGeometry.Etale (O k.1 k.2).ι)) (hEt k.1))
    fun k ↦ hasUniversallyBoundedFibers_affineOpen_comp_of_isQuasiCompact B S hS hX (Ui k.1)
      (φ k.1) (hEt k.1) (hφ k.1).2.1 (O k.1 k.2) (hO k.1 k.2)

/-- A very reasonable morphism of algebraic spaces is reasonable. -/
@[stacks 03M5 "very reasonable implies reasonable"]
theorem isReasonable_of_isVeryReasonable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (h : IsVeryReasonable B S hS f) : IsReasonable B S hS f := fun T g ↦
  isReasonableSpace_of_isVeryReasonableSpace B S hS _
    (isAlgebraicSpace_pullback B S hS g f (isAlgebraicSpace_yoneda B S hS T) hX hY) (h T g)

end AlgebraicGeometry.Space

end
