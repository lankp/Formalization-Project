/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.DerivedCategories.ComponentIso
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenSubobjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchemePointsUnit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedAffinePushforwardPerfect
public import SchemeTheory.MoreOnMorphisms.Topologies.Etale.FiniteFreeDominationAffine

/-!
# Étale coverings and finite locally free coverings, on the big fppf site

An étale covering `V ⟶ U` of affine schemes is refined by a finite locally free covering `T ⟶ U`
followed by a finite open covering of `T` ([Stacks, Tag 02LH]); here for objects of a big fppf
site.

## Main results

* `AlgebraicGeometry.Space.exists_finiteLocallyFree_openCover_lift`

## References

* [Stacks Project, Tag 02LH](https://stacks.math.columbia.edu/tag/02LH)

## Tags

étale covering, finite locally free, Zariski covering
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `p : T ⟶ U` be a finite locally free surjective morphism onto an affine scheme.  Then `T` is
affine, and `Γ(T)` is a faithfully flat and finitely presented module over `Γ(U)`. -/
theorem faithfullyFlat_and_finitePresentation_of_isFiniteLocallyFree {T U : Scheme.{u}} [IsAffine U]
    (p : T ⟶ U) (hp : DCAG.Morphisms.IsFiniteLocallyFree p) [Surjective p] :
    IsAffine T ∧
      (letI := p.appTop.hom.toAlgebra; Module.FaithfullyFlat Γ(U, ⊤) Γ(T, ⊤)) ∧
      (letI := p.appTop.hom.toAlgebra; Module.FinitePresentation Γ(U, ⊤) Γ(T, ⊤)) := by
  obtain ⟨_, _, _⟩ :=
    (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).1 hp
  have hT : IsAffine T := isAffine_of_isAffineHom p
  let _ : Algebra Γ(U, ⊤) Γ(T, ⊤) := p.appTop.hom.toAlgebra
  have : Module.Finite Γ(U, ⊤) Γ(T, ⊤) := p.finite_appTop
  have : Algebra.FinitePresentation Γ(U, ⊤) Γ(T, ⊤) :=
    HasRingHomProperty.iff_of_isAffine.mp ‹LocallyOfFinitePresentation p›
  exact ⟨hT, (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine p).1 ⟨‹_›, ‹_›⟩,
    Module.FinitePresentation.of_finite_of_finitePresentation _ _⟩

/-- Let `p : T ⟶ U` and `f : V ⟶ U` be morphisms of the big fppf site and `O` an open subset of `T`.
A morphism of schemes `h : O ⟶ V` over `U` is the image of a morphism of the site. -/
theorem exists_siteOpenObject_hom_comp_eq {T U V : BigFppfOver B S hS} (p : T ⟶ U) (f : V ⟶ U)
    (O : ((BigFppfOver.toScheme B S hS).obj T).Opens)
    (h : O.toScheme ⟶ (BigFppfOver.toScheme B S hS).obj V)
    (hh : h ≫ (BigFppfOver.toScheme B S hS).map f = O.ι ≫ (BigFppfOver.toScheme B S hS).map p) :
    ∃ g : openSiteObject B S hS T O ⟶ V, g ≫ f = openSiteObjectHom B S hS T O ≫ p := by
  let j := openSiteObjectHom B S hS T O
  let k : (BigFppfOver.toScheme B S hS).obj (openSiteObject B S hS T O) ⟶
      (BigFppfOver.toScheme B S hS).obj V := h
  have hk : k ≫ (BigFppfOver.toScheme B S hS).map f = (BigFppfOver.toScheme B S hS).map (j ≫ p) :=
    hh.trans ((congrArg (· ≫ (BigFppfOver.toScheme B S hS).map p)
      (map_openSiteObjectHom B S hS T O).symm).trans (Functor.map_comp _ _ _).symm)
  have hw : k ≫ B.inclusion.map V.hom = B.inclusion.map (openSiteObject B S hS T O).hom := by
    have h₁ : B.inclusion.map V.hom =
        (BigFppfOver.toScheme B S hS).map f ≫ B.inclusion.map U.hom :=
      (congrArg B.inclusion.map (Over.w f).symm).trans (Functor.map_comp _ _ _)
    have h₂ : B.inclusion.map (openSiteObject B S hS T O).hom =
        (BigFppfOver.toScheme B S hS).map (j ≫ p) ≫ B.inclusion.map U.hom :=
      (congrArg B.inclusion.map (Over.w (j ≫ p)).symm).trans (Functor.map_comp _ _ _)
    rw [h₁, h₂, ← Category.assoc, hk]
  refine ⟨BigFppfOver.homOfCompEq B S hS k hw, (BigFppfOver.toScheme B S hS).map_injective ?_⟩
  rw [Functor.map_comp, BigFppfOver.toScheme_map_homOfCompEq, hk]

/-- Let `T` have an open covering over which `p : T ⟶ X` lifts along `f : V ⟶ X`.  If `T` is
quasi-compact, it has a finite covering, indexed by a nonempty set, by quasi-compact opens over
which `p` lifts along `f`. -/
theorem exists_finite_opens_lift {T X V : Scheme.{u}} [CompactSpace T] (p : T ⟶ X) (f : V ⟶ X)
    (𝒯 : T.OpenCover.{u}) (g : ∀ i, 𝒯.X i ⟶ V) (hg : ∀ i, 𝒯.f i ≫ p = g i ≫ f) :
    ∃ (I : Type u) (_ : Finite I) (_ : Nonempty I) (O : I → T.Opens), (⨆ i, O i) = ⊤ ∧
      (∀ i, CompactSpace (O i).toScheme) ∧ ∀ i, ∃ h : (O i).toScheme ⟶ V, h ≫ f = (O i).ι ≫ p := by
  have key (t : T) : ∃ W : T.Opens, t ∈ W ∧ IsAffineOpen W ∧
      ∃ h : W.toScheme ⟶ V, h ≫ f = W.ι ≫ p := by
    obtain ⟨W, hW, ht, hle⟩ := exists_isAffineOpen_mem_and_subset (𝒯.covers t)
      (U := (𝒯.f (𝒯.idx t)).opensRange)
    refine ⟨W, ht, hW, IsOpenImmersion.lift (𝒯.f (𝒯.idx t)) W.ι (by simpa using hle) ≫ g _, ?_⟩
    rw [Category.assoc, ← hg, IsOpenImmersion.lift_fac_assoc]
  choose W hW hWa hWl using key
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun t ↦ (W t : Set T))
    (fun t ↦ (W t).isOpen) fun t _ ↦ Set.mem_iUnion.2 ⟨t, hW t⟩
  refine ⟨Option s, inferInstance, inferInstance, fun i ↦ i.elim ⊥ fun t ↦ W t, ?_, ?_, ?_⟩
  · refine top_le_iff.1 fun t _ ↦ ?_
    obtain ⟨t', ht', h⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ t))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨some ⟨t', ht'⟩, h⟩
  · rintro (_ | t)
    · have : IsEmpty (⊥ : T.Opens).toScheme := ⟨fun x ↦ x.2⟩
      exact (inferInstance : CompactSpace (⊥ : T.Opens).toScheme)
    · exact isCompact_iff_compactSpace.1 (hWa t).isCompact
  · rintro (_ | t)
    · have : IsEmpty (⊥ : T.Opens).toScheme := ⟨fun x ↦ x.2⟩
      exact ⟨(isInitialOfIsEmpty (X := (⊥ : T.Opens).toScheme)).to V,
        (isInitialOfIsEmpty (X := (⊥ : T.Opens).toScheme)).hom_ext _ _⟩
    · exact hWl t

/-- **Étale coverings are refined by finite locally free coverings followed by open ones**
([Stacks, Tag 02LH]), on the big fppf site: let `f : V ⟶ U` be étale and surjective between affine
schemes.  There are `p : T ⟶ U` with `T` affine and `Γ(T)` faithfully flat and finitely presented as
a module over `Γ(U)`, and a finite covering of `T` by quasi-compact opens `O i` such that each
`O i ⟶ T ⟶ U` factors through `f`. -/
theorem exists_finiteLocallyFree_openCover_lift {V U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] (f : V ⟶ U)
    [Etale ((BigFppfOver.toScheme B S hS).map f)]
    [Surjective ((BigFppfOver.toScheme B S hS).map f)] :
    ∃ (T : BigFppfOver B S hS) (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj T)) (p : T ⟶ U)
      (I : Type u) (_ : Finite I) (_ : Nonempty I)
      (O : I → ((BigFppfOver.toScheme B S hS).obj T).Opens),
      (letI := (representedAffineRingHom B S hS p).toAlgebra;
        Module.FaithfullyFlat Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) ∧
      (letI := (representedAffineRingHom B S hS p).toAlgebra;
        Module.FinitePresentation Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)
          Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) ∧
      (⨆ i, O i) = ⊤ ∧ (∀ i, CompactSpace (O i).toScheme) ∧
      ∀ i, ∃ g : openSiteObject B S hS T (O i) ⟶ V,
        g ≫ f = openSiteObjectHom B S hS T (O i) ≫ p := by
  obtain ⟨T₀, p₀, hp₀, _, 𝒯, _, g, hg⟩ :=
    DCAG.Topologies.Etale.exists_isFiniteLocallyFree_surjective_finite_openCover_lift
      ((BigFppfOver.toScheme B S hS).map f)
  have hT := (faithfullyFlat_and_finitePresentation_of_isFiniteLocallyFree p₀ hp₀).1
  obtain ⟨I, hI, hI', O, hO, hOc, hOl⟩ := exists_finite_opens_lift p₀ _ 𝒯 g hg
  have : LocallyOfFiniteType p₀ :=
    have := ((DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      p₀).1 hp₀).2.2
    inferInstance
  let T₁ : B.Schemes := ⟨T₀, (Scheme.size_le_of_locallyOfFiniteType p₀).trans_lt U.left.2⟩
  let p₁ : T₁ ⟶ U.left := B.inclusion.preimage p₀
  let T : BigFppfOver B S hS := Over.mk (p₁ ≫ U.hom)
  let p : T ⟶ U := Over.homMk p₁
  have hp : (BigFppfOver.toScheme B S hS).map p = p₀ := B.inclusion.map_preimage _
  have : Surjective ((BigFppfOver.toScheme B S hS).map p) := by rwa [hp]
  obtain ⟨-, hflat, hfp⟩ := faithfullyFlat_and_finitePresentation_of_isFiniteLocallyFree
    ((BigFppfOver.toScheme B S hS).map p) (by rwa [hp])
  refine ⟨T, hT, p, I, hI, hI', O, hflat, hfp, hO, hOc, fun i ↦ ?_⟩
  obtain ⟨h, hh⟩ := hOl i
  exact exists_siteOpenObject_hom_comp_eq p f (O i) h (by rw [hp, hh])

end AlgebraicGeometry.Space
