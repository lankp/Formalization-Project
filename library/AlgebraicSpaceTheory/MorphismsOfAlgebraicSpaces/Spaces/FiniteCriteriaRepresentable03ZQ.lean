/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteCriteriaRepresentable03ZQ.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteGluingBySize
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresOpenCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite morphisms of algebraic spaces are representable

A finite morphism of algebraic spaces is representable. The base change along a scheme `U` is glued
from the base changes along the affine open subsets of `U`.

## References

* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 02WR](https://stacks.math.columbia.edu/tag/02WR)
* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Open immersions -/

/-- The open immersions of the big fppf site are stable under base change. -/
@[ega "IV 2.7.1" "(x)"]
theorem isStableUnderBaseChange_openImmersions :
    (openImmersionOver B S hS).IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ _ _ _ g'} sq hg := by
    have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
    change _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map g')
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (sq.map (BigFppfOver.toScheme B S hS)) hg

/-- An open immersion of the big fppf site is an open immersion of presheaves. -/
theorem presheaf_openImmersions_yoneda_map {A U : BigFppfOver B S hS} (m : A ⟶ U)
    (hm : openImmersionOver B S hS m) :
    (openImmersionOver B S hS).presheaf (yoneda.map m) := by
  have _ := B.hasPullbacks_schemes
  have _ : HasPullbacks (BigFppfOver B S hS) := inferInstance
  have _ := isStableUnderBaseChange_openImmersions B S hS
  exact MorphismProperty.relative_map hm

/-! ### The covering by affine open subsets -/

/-- The inclusion of an affine open subset is an open immersion. -/
private theorem isOpenImmersion_map_openIncl (U : BigFppfOver B S hS)
    (V : ((BigFppfOver.toScheme B S hS).obj U).affineOpens) :
    _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (openSiteObjectHom B S hS U V.1)) := by
  have hoi : _root_.AlgebraicGeometry.IsOpenImmersion (V.1).ι := inferInstance
  rw [map_openSiteObjectHom]
  exact hoi

/-- The affine open subsets of a scheme cover it. -/
theorem sieve_ofArrows_openIncl_mem_topology (U : BigFppfOver B S hS) :
    Sieve.ofArrows (fun V : ((BigFppfOver.toScheme B S hS).obj U).affineOpens ↦
        openSiteObject B S hS U V.1) (fun V ↦ openSiteObjectHom B S hS U V.1) ∈
      BigFppfOver.topology B S hS U := by
  refine BigFppfOver.ofArrows_mem_topology_of_isOpenImmersion B S hS _
    (fun V ↦ ?_) (fun y ↦ ?_)
  · exact isOpenImmersion_map_openIncl B S hS U V
  · obtain ⟨V, hV⟩ : ∃ V : ((BigFppfOver.toScheme B S hS).obj U).affineOpens, y ∈ V.1 :=
      TopologicalSpace.Opens.mem_iSup.mp
        (by rw [iSup_affineOpens_eq_top ((BigFppfOver.toScheme B S hS).obj U)]; trivial)
    have hr : y ∈ Set.range (V.1).ι.base := by
      rw [show Set.range (V.1).ι.base = (V.1 : Set _) from (V.1).range_ι]
      exact hV
    refine ⟨V, ?_⟩
    rw [map_openSiteObjectHom]
    exact hr

/-- The affine open subsets of `U` cover the presheaf that `U` represents. -/
theorem sheafify_iSup_range_yoneda_map_openIncl (U : BigFppfOver B S hS) :
    (⨆ V : ((BigFppfOver.toScheme B S hS).obj U).affineOpens,
        Subfunctor.range (yoneda.map (openSiteObjectHom B S hS U V.1))).sheafify
      (BigFppfOver.topology B S hS) = ⊤ := by
  rw [eq_top_iff]
  intro W t _
  change (⨆ V : ((BigFppfOver.toScheme B S hS).obj U).affineOpens,
      Subfunctor.range (yoneda.map (openSiteObjectHom B S hS U V.1))).sieveOfSection t ∈
    BigFppfOver.topology B S hS (unop W)
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    ((BigFppfOver.topology B S hS).pullback_stable t
      (sieve_ofArrows_openIncl_mem_topology B S hS U))
  rintro Z g ⟨_, a, _, ⟨V⟩, hfac⟩
  change (yoneda.obj U).map g.op t ∈ _
  rw [Subfunctor.iSup_obj]
  exact Set.mem_iUnion.2 ⟨V, a, hfac⟩

/-! ### Representability of a finite morphism -/

/-- Let `f` be a finite morphism and `H` its base change along a scheme `U`. The restriction of `H`
to an affine open subset of `U` is a scheme of bounded size. -/
private theorem exists_isPullback_openIncl_of_isFinite
    {X Y H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} (hfin : IsFinite B S hS f)
    {U : BigFppfOver B S hS} {ξ : yoneda.obj U ⟶ Y} {fst : H ⟶ yoneda.obj U} {snd : H ⟶ X}
    (hH : IsPullback fst snd ξ f) (V : ((BigFppfOver.toScheme B S hS).obj U).affineOpens) :
    ∃ (Z : BigFppfOver B S hS) (p : yoneda.obj Z ⟶ H)
      (q : yoneda.obj Z ⟶ yoneda.obj (openSiteObject B S hS U V.1)),
      IsPullback p q fst (yoneda.map (openSiteObjectHom B S hS U V.1)) ∧
        ((BigFppfOver.toScheme B S hS).obj Z).size ≤
          ((BigFppfOver.toScheme B S hS).obj U).size ^ ℵ₀ := by
  obtain ⟨Z, p, _, _, hfZ, hpb⟩ := hfin (openSiteObject B S hS U V.1) V.2
    (yoneda.map (openSiteObjectHom B S hS U V.1) ≫ ξ)
  refine ⟨Z, _, _, hpb.of_right' hH.flip, ?_⟩
  have _ := hfZ
  have _ : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map p) := inferInstance
  have _ : QuasiCompact ((BigFppfOver.toScheme B S hS).map p) := inferInstance
  exact ((Scheme.size_le_of_locallyOfFiniteType_of_quasiCompact
        ((BigFppfOver.toScheme B S hS).map p)).trans
      (Scheme.size_coe_opens_le ((BigFppfOver.toScheme B S hS).obj U) V.1)).trans
    (Cardinal.self_le_power _ one_le_aleph0)

/-- A finite morphism of sheaves on the big fppf site is representable. -/
theorem relativelyRepresentable_of_isFinite
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hXs : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hYs : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    (hfin : IsFinite B S hS f) :
    yoneda.relativelyRepresentable f := by
  have _ : (BigFppfOver.topology B S hS).Subcanonical := BigFppfOver.subcanonical_topology B S hS
  have _ := B.hasPullbacks_schemes
  have _ : HasPullbacks (BigFppfOver B S hS) := inferInstance
  rw [yoneda_relativelyRepresentable_iff_pullback_representable]
  intro U ξ₀
  set ξ : yoneda.obj U ⟶ Y := yonedaEquiv.symm ξ₀ with hξ
  let fs : (⟨X, hXs⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ ⟨Y, hYs⟩ := ⟨f⟩
  let ξs : (BigFppfOver.topology B S hS).yoneda.obj U ⟶ ⟨Y, hYs⟩ := ⟨ξ⟩
  let H := pullback ξs fs
  have hH : IsPullback (pullback.fst ξs fs).hom (pullback.snd ξs fs).hom ξ f :=
    (IsPullback.of_hasPullback ξs fs).map
      (sheafToPresheaf (BigFppfOver.topology B S hS) (Type u))
  choose W p q hp hsize using exists_isPullback_openIncl_of_isFinite B S hS hfin hH
  have hrep : H.obj.IsRepresentable :=
    isRepresentable_of_locally_covering_of_le_power B S hS
      (K := yoneda.obj U)
      (I := ((BigFppfOver.toScheme B S hS).obj U).affineOpens)
      (Ci := fun V ↦ yoneda.obj (openSiteObject B S hS U V.1))
      (fun V ↦ yoneda.map (openSiteObjectHom B S hS U V.1))
      (sheafify_iSup_range_yoneda_map_openIncl B S hS U)
      (fun V ↦ presheaf_openImmersions_yoneda_map B S hS _
        (isOpenImmersion_map_openIncl B S hS U V))
      H (pullback.fst ξs fs).hom (X := W) p q hp
      (T := (BigFppfOver.toScheme B S hS).obj U) U.left.property
      ((Scheme.mk_affineOpens_le_size _).trans (Cardinal.self_le_power _ one_le_aleph0)) hsize
  exact isRepresentable_of_natIso H.obj hH.isoPullback

end AlgebraicGeometry.Space

end
