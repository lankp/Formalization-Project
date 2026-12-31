/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiGluingCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingInSite

/-!
# Representing a sheaf by glueing, with the covering

## Main results

* `AlgebraicGeometry.exists_representing_cover_of_openCharts`: a sheaf with a jointly locally
  surjective family of open immersions from objects of the big fppf site over `S`, whose glued
  scheme lies in the site, is represented by an object covered by them.
* `AlgebraicGeometry.exists_representing_cover_of_openCharts_of_size_le`: this holds if the index
  type and the sizes of the objects are bounded below the cutoff.
* `AlgebraicGeometry.exists_scheme_of_zariskiCover`: glueing in the big fppf site over `S`, without
  a condition on cardinals.
* `AlgebraicGeometry.isRepresentable_of_zariskiCover_of_lt_cof`: a sheaf with a Zariski covering by
  representable open subfunctors, indexed by a type smaller than the cofinality of the cutoff, is
  representable.

## References

* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 000Q](https://stacks.math.columbia.edu/tag/000Q)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

section GlueData

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} {X : I → BigFppfOver B S hS}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, yoneda.obj (X i) ⟶ F}

/-- Let `F` be a sheaf on the big fppf site over `S` with a jointly locally surjective family of
open immersions `f i : yoneda.obj (X i) ⟶ F` whose glued scheme lies in the site.  Then `F` is
represented by an object `Y` of the site.  The `f i` correspond to jointly surjective open
immersions `g i : X i ⟶ Y`, and the scheme of `Y` is isomorphic to the glued scheme, compatibly with
the `g i`. -/
theorem exists_representing_cover_of_openCharts
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc f))
    (hglued : B.Contains (openChartSchemeGlueData hf).glued) :
    ∃ (Y : BigFppfOver B S hS) (e : F ≅ yoneda.obj Y) (g : ∀ i, X i ⟶ Y)
      (ε : (BigFppfOver.toScheme B S hS).obj Y ≅ (openChartSchemeGlueData hf).glued),
      (∀ i, f i ≫ e.hom = yoneda.map (g i)) ∧
      (∀ i, (BigFppfOver.toScheme B S hS).map (g i) ≫ ε.hom =
        (openChartSchemeGlueData hf).ι i) ∧
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (g i))) ∧
      ∀ y : (BigFppfOver.toScheme B S hS).obj Y,
        ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (g i)) := by
  have := hasMulticoequalizer_openChartGlueData_of_contains hf hglued
  obtain ⟨e, he⟩ := exists_iso_openChartGlueData hF hf hsurj hglued
  obtain ⟨ε, hε⟩ := exists_iso_glued_of_contains hf hglued
  exact ⟨_, e.symm, (openChartGlueData hf).ι, ε, fun i ↦ (Iso.comp_inv_eq e).mpr (he i).symm, hε,
    isOpenImmersion_of_comp_eq_ι hf ε hε, exists_mem_range_of_comp_eq_ι hf ε hε⟩

/-- A sheaf `F` on the big fppf site over `S` with a jointly locally surjective family of open
immersions `f i : yoneda.obj (X i) ⟶ F` is represented by an object `Y` covered by the `X i`, if the
index type has cardinality below the cutoff and the sizes of the `X i` have a common bound below the
cutoff. -/
theorem exists_representing_cover_of_openCharts_of_size_le
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hf : ∀ i, (openImmersionOver B S hS).presheaf (f i))
    (hsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc f))
    (hI : #I < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hcharts : ∀ i, ((BigFppfOver.toScheme B S hS).obj (X i)).size ≤ μ) :
    ∃ (Y : BigFppfOver B S hS) (e : F ≅ yoneda.obj Y) (g : ∀ i, X i ⟶ Y),
      (∀ i, f i ≫ e.hom = yoneda.map (g i)) ∧
      (∀ i, IsOpenImmersion ((BigFppfOver.toScheme B S hS).map (g i))) ∧
      ∀ y : (BigFppfOver.toScheme B S hS).obj Y,
        ∃ i, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (g i)) := by
  obtain ⟨Y, e, g, -, hfg, -, hgopen, hgcov⟩ := exists_representing_cover_of_openCharts hF hf hsurj
    (openChartSchemeGlueData_size_lt_cutoff hf hI hμ hcharts)
  exact ⟨Y, e, g, hfg, hgopen, hgcov⟩

end GlueData

section Gluing

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of the big fppf site over `S` commutes with the structure morphisms to `S`. -/
theorem toScheme_map_comp_inclusion_hom {V W : BigFppfOver B S hS} (φ : V ⟶ W) :
    (BigFppfOver.toScheme B S hS).map φ ≫ B.inclusion.map W.hom = B.inclusion.map V.hom := by
  have h : (BigFppfOver.toScheme B S hS).map φ = B.inclusion.map φ.left := rfl
  rw [h, ← Functor.map_comp, Over.w]

/-- The structure morphisms to `S` of the objects of glue data in the big fppf site over `S` are
compatible with the glueing. -/
theorem mapGlueData_toScheme_desc_condition
    (D : CategoryTheory.GlueData (BigFppfOver B S hS)) (a : D.J × D.J) :
    (D.mapGlueData (BigFppfOver.toScheme B S hS)).diagram.fst a ≫
        B.inclusion.map (D.U a.1).hom =
      (D.mapGlueData (BigFppfOver.toScheme B S hS)).diagram.snd a ≫
        B.inclusion.map (D.U a.2).hom := by
  obtain ⟨i, j⟩ := a
  change (BigFppfOver.toScheme B S hS).map (D.f i j) ≫ B.inclusion.map (D.U i).hom =
    (BigFppfOver.toScheme B S hS).map (D.t i j) ≫
      (BigFppfOver.toScheme B S hS).map (D.f j i) ≫ B.inclusion.map (D.U j).hom
  rw [toScheme_map_comp_inclusion_hom, toScheme_map_comp_inclusion_hom,
    toScheme_map_comp_inclusion_hom]

/-- Every sheaf `F` on the big fppf site of `S` with open immersions `f i : h_{X i} ⟶ F` that are
jointly locally surjective is glued from the `X i`: there are a scheme `Y` over `S` and a jointly
surjective family of open immersions `X i ⟶ Y` over `S` such that `F` is isomorphic to `h_Y` if `Y`
lies in the site.  There is no condition on cardinals. -/
theorem exists_scheme_of_zariskiCover {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {I : Type u} (X : I → BigFppfOver B S hS) (f : ∀ i, yoneda.obj (X i) ⟶ F)
    (hf : ∀ i, Space.IsOpenImmersion B S hS (f i))
    (hsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc f)) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ S) (g : ∀ i, (BigFppfOver.toScheme B S hS).obj (X i) ⟶ Y),
      (∀ i, IsOpenImmersion (g i)) ∧
      (∀ i, g i ≫ p = B.inclusion.map (X i).hom) ∧
      (∀ y : Y, ∃ i, y ∈ Set.range (g i)) ∧
      ∀ hY : B.Contains Y, Nonempty (F ≅ yoneda.obj (siteObject B S hS hY p)) := by
  have hw := mapGlueData_toScheme_desc_condition B S hS (openChartGlueData hf)
  refine ⟨(openChartSchemeGlueData hf).glued,
    Multicoequalizer.desc (openChartSchemeGlueData hf).diagram S
      (fun i ↦ B.inclusion.map (X i).hom) hw,
    (openChartSchemeGlueData hf).ι,
    fun i ↦ Scheme.GlueData.ι_isOpenImmersion (openChartSchemeGlueData hf) i,
    fun i ↦ Multicoequalizer.π_desc (openChartSchemeGlueData hf).diagram S
      (fun i ↦ B.inclusion.map (X i).hom) hw i,
    fun y ↦ (openChartSchemeGlueData hf).ι_jointly_surjective y, fun hY ↦ ?_⟩
  obtain ⟨W, e, g, ε, -, hgε, -, -⟩ := exists_representing_cover_of_openCharts hF hf hsurj hY
  have hpε : Multicoequalizer.desc (openChartSchemeGlueData hf).diagram S
      (fun i ↦ B.inclusion.map (X i).hom) hw = ε.inv ≫ B.inclusion.map W.hom := by
    refine Multicoequalizer.hom_ext _ _ _ fun i ↦ ?_
    have h₁ : (openChartSchemeGlueData hf).ι i ≫ ε.inv =
        (BigFppfOver.toScheme B S hS).map (g i) := (Iso.comp_inv_eq ε).mpr (hgε i).symm
    exact (Multicoequalizer.π_desc _ S _ hw i).trans
      ((toScheme_map_comp_inclusion_hom B S hS (g i)).symm.trans
        ((congrArg (· ≫ B.inclusion.map W.hom) h₁.symm).trans (Category.assoc _ _ _)))
  have hεp : ε.hom ≫ Multicoequalizer.desc (openChartSchemeGlueData hf).diagram S
      (fun i ↦ B.inclusion.map (X i).hom) hw = B.inclusion.map W.hom :=
    (Iso.eq_inv_comp ε).mp hpε
  refine ⟨e ≪≫ yoneda.mapIso (Over.isoMk
    (B.inclusion.preimageIso (X := W.left) (Y := B.obj hY) ε) ?_)⟩
  exact B.inclusion.map_injective ((B.inclusion.map_comp _ _).trans
    ((congrArg (· ≫ _) 
      (B.inclusion.map_preimage (X := W.left) (Y := B.obj hY) ε.hom)).trans hεp))

/-- A sheaf on the big fppf site over `S` with a Zariski covering by representable open subfunctors,
indexed by a nonempty type smaller than the cofinality of the cutoff, is representable. -/
theorem isRepresentable_of_zariskiCover_of_lt_cof
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {I : Type u} [Nonempty I] (hI : #I < B.cutoff.ord.cof)
    (X : I → BigFppfOver B S hS) (f : ∀ i, yoneda.obj (X i) ⟶ F)
    (hf : ∀ i, Space.IsOpenImmersion B S hS (f i))
    (hsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc f)) :
    F.IsRepresentable := by
  obtain ⟨Y, p, g, hg, -, hcov, hiso⟩ := exists_scheme_of_zariskiCover B S hS hF X f hf hsurj
  have := hg
  exact Functor.IsRepresentable.mk'
    (hiso (B.contains_of_openCover hI g hcov fun i ↦ (X i).left.property)).some.symm

end Gluing

end AlgebraicGeometry

end
