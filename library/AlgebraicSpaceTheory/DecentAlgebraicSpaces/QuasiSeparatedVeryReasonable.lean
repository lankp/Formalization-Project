/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/QuasiSeparatedVeryReasonable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableOpenSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Degree
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# Quasi-separated morphisms of algebraic spaces are very reasonable

## Main results

* `AlgebraicGeometry.Space.isVeryReasonable_of_isQuasiSeparated`: the statement above (Stacks 03M5).

## References

* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03KE](https://stacks.math.columbia.edu/tag/03KE)
* [Stacks Project, Tag 03M5](https://stacks.math.columbia.edu/tag/03M5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The base change of a quasi-separated morphism of algebraic spaces to an affine scheme is a very
reasonable algebraic space. -/
theorem isVeryReasonableSpace_pullback_of_isQuasiSeparated_of_isAffine
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y}
    (hf : IsQuasiSeparated B S hS f) (V : BigFppfOver B S hS)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V)) (g : yoneda.obj V ⟶ Y) :
    IsVeryReasonableSpace B S hS (pullback f g) := by
  have halg : IsAlgebraicSpace B S hS (pullback f g) :=
    isAlgebraicSpace_pullback B S hS f g hX (isAlgebraicSpace_yoneda B S hS V) hY
  exact isVeryReasonableSpace_of_isAbsolutelyZariskiLocallyQuasiSeparated B S hS _ halg
    (isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated B S hS _ halg
      ((isQuasiSeparated_pullbackSnd_iff_isAbsolutelyQuasiSeparated B S hS hX f V hV g).1
        (isQuasiSeparated_pullbackSnd B S hS g hf)))

/-- Let `P ⟶ T` be a morphism from an algebraic space to a scheme.  Every point of `P` comes from
the base change of `P` to an affine open subscheme of `T`. -/
private theorem exists_pointsMap_pullback_fst_eq {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {T : BigFppfOver B S hS} (p : P ⟶ yoneda.obj T)
    {V : ((BigFppfOver.toScheme B S hS).obj T).affineOpens → BigFppfOver B S hS}
    (i : ∀ W, V W ⟶ T)
    (hi : ∀ W, Set.range ((BigFppfOver.toScheme B S hS).map (i W)) = (W.1 : Set _))
    (x : points B S hS P) :
    ∃ W z, pointsMap B S hS _ (pullback.fst p (yoneda.map (i W))) z = x := by
  obtain ⟨_, ⟨W, hW, rfl⟩, ht, -⟩ :=
    ((BigFppfOver.toScheme B S hS).obj T).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (pointsToScheme B S hS T (pointsMap B S hS _ p x))) isOpen_univ
  obtain ⟨y, hy⟩ := exists_pointsMap_yonedaMap_eq_of_mem_range B S hS (i ⟨W, hW⟩) _
    ((hi ⟨W, hW⟩).symm ▸ ht)
  obtain ⟨z, hz, -⟩ := exists_points_of_isPullback B S hS
    (IsPullback.of_hasPullback p (yoneda.map (i ⟨W, hW⟩))) x y hy.symm
  exact ⟨_, z, hz⟩

/-- **Stacks 03M5**.  A quasi-separated morphism of algebraic spaces is very reasonable. -/
@[stacks 03M5 "quasi-separated implies very reasonable"]
theorem isVeryReasonable_of_isQuasiSeparated (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {f : X ⟶ Y} (hf : IsQuasiSeparated B S hS f) :
    IsVeryReasonable B S hS f := by
  intro T g
  suffices h : IsVeryReasonableSpace B S hS (pullback f g) from
    isVeryReasonableSpace_of_relativelyRepresentable B S hS (pullbackSymmetry g f).hom
      (.of_isIso yoneda _) h
  have hP := isAlgebraicSpace_pullback B S hS f g hX (isAlgebraicSpace_yoneda B S hS T) hY
  choose V i hi hr hV using BigFppfOver.exists_affineOpen_restrict B S hS T
  let m W := pullback.fst (pullback.snd f g) (yoneda.map (i W))
  have hm W : IsOpenImmersion B S hS (m W) :=
    have := MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} :
        MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) (F := yoneda)
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
      ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ (i W)).2 (hi W))
  have hmono (W) : Mono (m W) := mono_of_isOpenImmersion B S hS _ (hm W)
  have hopen W : IsOpenSubspace B S hS (Subfunctor.range (m W)) :=
    isOpenSubspace_subfunctorRange B S hS
      (isAlgebraicSpace_pullback B S hS _ _ hP (isAlgebraicSpace_yoneda B S hS _)
        (isAlgebraicSpace_yoneda B S hS T)) (hm W)
  refine isVeryReasonableSpace_of_isZariskiCover B S hS _ _ (fun W ↦ Subfunctor.range (m W))
    ((isZariskiCover_iff_iUnion_points B S hS _ hP _ _ hopen).2 <|
      Set.eq_univ_of_forall fun x ↦ ?_) fun W ↦
    isVeryReasonableSpace_of_relativelyRepresentable B S hS
      (inv (Subfunctor.toRange (m W)) ≫ (pullbackLeftPullbackSndIso f g _).hom)
      (.of_isIso yoneda _)
      (isVeryReasonableSpace_pullback_of_isQuasiSeparated_of_isAffine B S hS hX hY hf (V W)
        (hV W) _)
  obtain ⟨W, z, hz⟩ := exists_pointsMap_pullback_fst_eq B S hS (pullback.snd f g) i hr x
  refine Set.mem_iUnion.2 ⟨W, pointsMap B S hS _ (Subfunctor.toRange (m W)) z, ?_⟩
  rw [← pointsMap_comp_apply, Subfunctor.toRange_ι, hz]

end AlgebraicGeometry.Space

end
