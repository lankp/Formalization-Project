/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SiteCoproductLargeValued.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Preliminaries.SitesAndSheaves.CoproductUniversality
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import Preliminaries.SitesAndSheaves.UliftYonedaCoproduct

/-!
# Coproducts in the big fppf site

Let `X` be a family of objects of the big fppf site of `S`, whose index set and members are bounded
by one cardinal below the cutoff of the site. Then the coproduct of `X` is in the site, and its
representable sheaf, with values in `Type (u + 1)`, is the coproduct of the representable sheaves of
the members.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.isColimitUliftYonedaCofan`: the sheaf of a coproduct is the
  coproduct of the sheaves.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_sigma_of_size_le`: the site contains the coproduct.
* `AlgebraicGeometry.BigFppfOver.exists_isColimitUliftYoneda_of_size_le`: the coproduct in the site.
* `AlgebraicGeometry.BigFppfOver.exists_surjective_etale_sigma_of_etaleCover`: an étale covering is
  refined by one surjective étale morphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal

universe v u

namespace AlgebraicGeometry

/-- A big fppf site contains the coproduct of a family of schemes if the index set and the schemes
have size at most one cardinal below the cutoff. -/
theorem BigFppfSite.contains_sigma_of_size_le (B : BigFppfSite.{u}) {ι : Type u}
    (Y : ι → Scheme.{u}) {μ : Cardinal.{u}} (hμ : μ < B.cutoff) (hι : #ι ≤ μ)
    (hY : ∀ i, (Y i).size ≤ μ) : B.Contains (∐ Y) :=
  (schemeSize_coproduct_le Y (max μ ℵ₀) (le_max_right _ _) (hι.trans (le_max_left _ _))
    fun i ↦ (hY i).trans (le_max_left _ _)).trans_lt (max_lt hμ B.aleph0_lt_cutoff)

namespace BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Cofan

variable {ι : Type v} [Small.{u} ι] (X : ι → BigFppfOver B S hS)
  {V : BigFppfOver B S hS} (j : ∀ i, X i ⟶ V)
  (hj : IsColimit (Cofan.mk ((toScheme B S hS).obj V)
    fun i ↦ (toScheme B S hS).map (j i)))

include hj

/-- The injections of a coproduct of schemes in the site are open immersions. -/
theorem isOpenImmersion_toScheme_map_of_isColimit (i : ι) :
    IsOpenImmersion ((toScheme B S hS).map (j i)) := by
  set Y : ι → Scheme.{u} := fun k ↦ (toScheme B S hS).obj (X k)
  have hfac : Sigma.ι Y i ≫ ((coproductIsCoproduct Y).coconePointUniqueUpToIso hj).hom =
      (toScheme B S hS).map (j i) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct Y) hj (Discrete.mk i)
  rw [← hfac]
  infer_instance

/-- The injections of a coproduct of schemes in the site are jointly surjective. -/
theorem exists_mem_range_toScheme_map_of_isColimit (x : (toScheme B S hS).obj V) :
    ∃ i, x ∈ Set.range ((toScheme B S hS).map (j i)) := by
  set Y : ι → Scheme.{u} := fun k ↦ (toScheme B S hS).obj (X k)
  set e : (∐ Y) ≅ (toScheme B S hS).obj V :=
    (coproductIsCoproduct Y).coconePointUniqueUpToIso hj
  have hfac : ∀ i, Sigma.ι Y i ≫ e.hom = (toScheme B S hS).map (j i) := fun i ↦
    IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct Y) hj (Discrete.mk i)
  obtain ⟨i, y, hy⟩ := (sigmaOpenCover Y).exists_eq (e.inv.base x)
  have hy' : (Sigma.ι Y (i : ι)) y = e.inv x := hy
  refine ⟨i, y, ?_⟩
  calc ((toScheme B S hS).map (j (i : ι))) y
      = (Sigma.ι Y (i : ι) ≫ e.hom) y := by rw [hfac i]
    _ = e.hom ((Sigma.ι Y (i : ι)) y) := rfl
    _ = e.hom (e.inv x) := by rw [hy']
    _ = x := by simp

/-- Let `V` be an object of the site whose scheme is the coproduct of the schemes of a family `X`.
Then the representable sheaf of `V`, with values in `Type (u + 1)`, is the coproduct of those of the
`X i`. -/
def isColimitUliftYonedaCofan :
    IsColimit (Cofan.mk ((BigFppfOver.topology B S hS).uliftYoneda.{u + 1}.obj V)
      fun i ↦ (BigFppfOver.topology B S hS).uliftYoneda.{u + 1}.map (j i)) := by
  set Y : ι → Scheme.{u} := fun k ↦ (toScheme B S hS).obj (X k) with hYdef
  set e : (∐ Y) ≅ (toScheme B S hS).obj V :=
    (coproductIsCoproduct Y).coconePointUniqueUpToIso hj with hedef
  have hfac : ∀ i, Sigma.ι Y i ≫ e.hom = (toScheme B S hS).map (j i) := fun i ↦
    IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct Y) hj (Discrete.mk i)
  have hmono : ∀ i, Mono (j i) := by
    intro i
    apply (Over.forget (B.obj hS)).mono_of_mono_map
    apply B.inclusion.mono_of_mono_map
    change Mono ((toScheme B S hS).map (j i))
    rw [← hfac i]
    infer_instance
  let : ∀ i, Mono ((Cofan.mk V j).inj i) := hmono
  refine (BigFppfOver.topology B S hS).isColimitCofanMkUliftYoneda (c := Cofan.mk V j) X
    (ofArrows_mem_topology_of_isOpenImmersion B S hS j
      (isOpenImmersion_toScheme_map_of_isColimit B S hS X j hj)
      (exists_mem_range_toScheme_map_of_isColimit B S hS X j hj))
    (bot_mem_topology_of_isInitial B S hS) ?_
  intro i i' hii' Z a b hab
  have hab' : (toScheme B S hS).map a ≫ Sigma.ι Y i =
      (toScheme B S hS).map b ≫ Sigma.ι Y i' := by
    have h : (toScheme B S hS).map a ≫ (toScheme B S hS).map (j i) =
        (toScheme B S hS).map b ≫ (toScheme B S hS).map (j i') := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (toScheme B S hS).map hab
    rw [← hfac i, ← hfac i', ← Category.assoc, ← Category.assoc] at h
    exact (cancel_mono e.hom).mp h
  have hZ : IsEmpty ((toScheme B S hS).obj Z) := isEmpty_of_commSq_sigmaι_of_ne ⟨hab'⟩ hii'
  exact ⟨Over.isInitialOfIsInitialLeft (Y := Z)
    (BigFppfSite.isInitialOfInclusion B (isInitial_iff_isEmpty.mpr hZ).some)⟩

/-- A cofan in the big fppf site of `S` is a coproduct if the cofan of schemes is. -/
def isColimitCofanOfIsColimitToScheme : IsColimit (Cofan.mk V j) := by
  have hleft : IsColimit (Cofan.mk V.left fun i ↦ (j i).left) := by
    apply isColimitOfReflects B.inclusion
    exact (Cofan.isColimitMapCoconeEquiv B.inclusion (fun i ↦ (X i).left)
      (Cofan.mk V.left fun i ↦ (j i).left)).2 hj
  exact isColimitOfReflects (Over.forget (B.obj hS))
    ((Cofan.isColimitMapCoconeEquiv (Over.forget (B.obj hS)) X (Cofan.mk V j)).symm hleft)

end Cofan

/-- Let `X` be a family of objects of the big fppf site of `S` such that the index set and the
schemes have size at most one cardinal below the cutoff. Then `X` has a coproduct `V` in the site.
It is the coproduct of the schemes, with jointly surjective open immersions as injections, and its
representable sheaf, with values in `Type (u + 1)`, is the coproduct of those of the `X i`. -/
theorem exists_isColimitUliftYoneda_of_size_le {ι : Type u} (X : ι → BigFppfOver B S hS)
    {μ : Cardinal.{u}} (hμ : μ < B.cutoff) (hι : #ι ≤ μ)
    (hX : ∀ i, ((toScheme B S hS).obj (X i)).size ≤ μ) :
    ∃ (V : BigFppfOver B S hS) (j : ∀ i, X i ⟶ V),
      (∀ i, IsOpenImmersion ((toScheme B S hS).map (j i))) ∧
      (∀ x : (toScheme B S hS).obj V, ∃ i, x ∈ Set.range ((toScheme B S hS).map (j i))) ∧
      Nonempty (IsColimit (Cofan.mk ((toScheme B S hS).obj V)
        fun i ↦ (toScheme B S hS).map (j i))) ∧
      Nonempty (IsColimit (Cofan.mk V j)) ∧
      Nonempty (IsColimit (Cofan.mk ((BigFppfOver.topology B S hS).uliftYoneda.{u + 1}.obj V)
        fun i ↦ (BigFppfOver.topology B S hS).uliftYoneda.{u + 1}.map (j i))) := by
  set Y : ι → Scheme.{u} := fun i ↦ (toScheme B S hS).obj (X i)
  have hcon : B.Contains (∐ Y) := B.contains_sigma_of_size_le Y hμ hι hX
  let V : BigFppfOver B S hS :=
    Over.mk (B.inclusion.preimage (X := B.obj hcon) (Y := B.obj hS)
      (Sigma.desc fun i ↦ B.inclusion.map (X i).hom))
  let j : ∀ i, X i ⟶ V := fun i ↦
    Over.homMk (B.inclusion.preimage (X := (X i).left) (Y := B.obj hcon) (Sigma.ι Y i)) (by
      apply B.inclusion.map_injective
      change B.inclusion.map (B.inclusion.preimage (X := (X i).left) (Y := B.obj hcon)
          (Sigma.ι Y i) ≫ B.inclusion.preimage (X := B.obj hcon) (Y := B.obj hS)
          (Sigma.desc fun k ↦ B.inclusion.map (X k).hom)) = _
      rw [Functor.map_comp, B.inclusion.map_preimage, B.inclusion.map_preimage]
      exact Sigma.ι_comp_desc _ i)
  have hmap : ∀ i, (toScheme B S hS).map (j i) = Sigma.ι Y i := fun i ↦
    B.inclusion.map_preimage _
  have hj : IsColimit (Cofan.mk ((toScheme B S hS).obj V)
      fun i ↦ (toScheme B S hS).map (j i)) := by
    refine IsColimit.ofIsoColimit (coproductIsCoproduct Y) (Cofan.ext (Iso.refl _) fun i ↦ ?_)
    simp only [Iso.refl_hom, Category.comp_id]
    exact (hmap i).symm
  exact ⟨V, j, isOpenImmersion_toScheme_map_of_isColimit B S hS X j hj,
    exists_mem_range_toScheme_map_of_isColimit B S hS X j hj, ⟨hj⟩,
    ⟨isColimitCofanOfIsColimitToScheme B S hS X j hj⟩,
    ⟨isColimitUliftYonedaCofan B S hS X j hj⟩⟩

/-- Let `g i : X i ⟶ T` be a jointly surjective family of étale morphisms in the big fppf site of
`S` such that the index set and the schemes have size at most one cardinal below the cutoff. Then
the coproduct `V` of the `X i` is in the site, and the induced morphism `V ⟶ T` is surjective and
étale. -/
theorem exists_surjective_etale_sigma_of_etaleCover {ι : Type u} (X : ι → BigFppfOver B S hS)
    (T : BigFppfOver B S hS) (g : ∀ i, X i ⟶ T)
    (hg : ∀ i, Etale ((toScheme B S hS).map (g i)))
    (hcov : ∀ x : (toScheme B S hS).obj T, ∃ i, x ∈ Set.range ((toScheme B S hS).map (g i)))
    {μ : Cardinal.{u}} (hμ : μ < B.cutoff) (hι : #ι ≤ μ)
    (hX : ∀ i, ((toScheme B S hS).obj (X i)).size ≤ μ) :
    ∃ (V : BigFppfOver B S hS) (j : ∀ i, X i ⟶ V) (q : V ⟶ T),
      (∀ i, j i ≫ q = g i) ∧
      (∀ i, IsOpenImmersion ((toScheme B S hS).map (j i))) ∧
      (∀ x : (toScheme B S hS).obj V, ∃ i, x ∈ Set.range ((toScheme B S hS).map (j i))) ∧
      Surjective ((toScheme B S hS).map q) ∧
      Etale ((toScheme B S hS).map q) ∧
      Nonempty (IsColimit (Cofan.mk V j)) ∧
      Nonempty (IsColimit (Cofan.mk ((BigFppfOver.topology B S hS).uliftYoneda.{u + 1}.obj V)
        fun i ↦ (BigFppfOver.topology B S hS).uliftYoneda.{u + 1}.map (j i))) := by
  obtain ⟨V, j, hjopen, hjcov, -, ⟨hjsite⟩, hjsheaf⟩ :=
    exists_isColimitUliftYoneda_of_size_le B S hS X hμ hι hX
  have hfac (i : ι) : (toScheme B S hS).map (j i) ≫
      (toScheme B S hS).map (Cofan.IsColimit.desc hjsite g) = (toScheme B S hS).map (g i) := by
    rw [← Functor.map_comp]
    exact congrArg (toScheme B S hS).map (Cofan.IsColimit.fac hjsite g i)
  refine ⟨V, j, Cofan.IsColimit.desc hjsite g, fun i ↦ Cofan.IsColimit.fac hjsite g i,
    hjopen, hjcov, ?_, ?_, ⟨hjsite⟩, hjsheaf⟩
  · rw [surjective_iff]
    intro t
    obtain ⟨i, y, hy⟩ := hcov t
    refine ⟨((toScheme B S hS).map (j i)) y, ?_⟩
    calc ((toScheme B S hS).map (Cofan.IsColimit.desc hjsite g)) (((toScheme B S hS).map (j i)) y)
        = ((toScheme B S hS).map (j i) ≫
            (toScheme B S hS).map (Cofan.IsColimit.desc hjsite g)) y := rfl
      _ = ((toScheme B S hS).map (g i)) y := by rw [hfac i]
      _ = t := hy
  · let 𝒰 : ((toScheme B S hS).obj V).OpenCover.{u} :=
      { I₀ := ι
        X := fun i ↦ (toScheme B S hS).obj (X i)
        f := fun i ↦ (toScheme B S hS).map (j i)
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          exact ⟨hjcov, hjopen⟩ }
    have : IsZariskiLocalAtSource (@Etale.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u}) (Q := RingHom.Etale)
    refine IsZariskiLocalAtSource.of_openCover 𝒰 fun i ↦ ?_
    change Etale ((toScheme B S hS).map (j i) ≫ _)
    rw [hfac i]
    exact hg i

end BigFppfOver

end AlgebraicGeometry

end
