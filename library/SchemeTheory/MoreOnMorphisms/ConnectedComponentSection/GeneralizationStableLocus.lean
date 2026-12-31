/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/
GeneralizationStableLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.GeneralizationModel
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.GeneralizationNoetherian

/-!
# Stability under generalization of the connected components meeting a section

Let `f : X ⟶ Y` be flat and of finite presentation with geometrically reduced fibres and a section.
The union `X⁰` of the connected components of the fibres that meet the section is stable under
generalization; this is part of the proof of Tag 055Q.

## Main results

* `AlgebraicGeometry.ConnectedAlongSection.mem_locus_of_specializes`

## References

* [Stacks Project, Lemma 37.29.5 (Tag 055Q)](https://stacks.math.columbia.edu/tag/055Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace ConnectedAlongSection

/-! ### The case of an affine base -/

/-- For a flat sectioned morphism of finite presentation with geometrically reduced fibres over
`Spec A`, the locus `X⁰` is stable under generalization. -/
private theorem mem_locus_of_specializes_over_spec {X : Scheme.{u}} {A : CommRingCat.{u}}
    (f : X ⟶ Spec A) (s : Spec A ⟶ X) (hsec : s ≫ f = 𝟙 (Spec A))
    (hfp : FinitePresentation f) [Flat f] [GeometricallyReduced f] {x x' : X}
    (hx : x ∈ (⟨X, Spec A, f, s, hsec⟩ : ConnectedAlongSection.{u}).locus) (hspec : x' ⤳ x) :
    x' ∈ (⟨X, Spec A, f, s, hsec⟩ : ConnectedAlongSection.{u}).locus := by
  obtain ⟨D₀, g', g, _, hfp₀, hflat₀, hpb, hs⟩ := exists_isNoetherian_model f s hsec hfp
  have := hfp₀.1
  have := hflat₀ inferInstance
  have : IsLocallyNoetherian D₀.X := LocallyOfFiniteType.isLocallyNoetherian D₀.f
  have hgr : GeometricallyReduced (D₀.f.fiberToSpecResidueField (D₀.f (g' x))) := by
    rw [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply]
    exact (Set.ext_iff.1
      (geometricallyReduced_fiber_set_eq_preimage_of_isPullback D₀.f f g' g hpb) (f x)).1
        (inferInstanceAs (GeometricallyReduced (f.fiberToSpecResidueField (f x))))
  rw [locus_eq_preimage_of_isPullback D₀ ⟨X, Spec A, f, s, hsec⟩ g' g hpb hs] at hx ⊢
  exact mem_locus_of_specializes_of_isLocallyNoetherian D₀ hfp₀ hgr hx (hspec.map g'.continuous)

/-! ### The general case -/

/-- For a flat sectioned morphism of finite presentation with geometrically reduced fibres, the
locus `X⁰` is stable under generalization. -/
theorem mem_locus_of_specializes (D : ConnectedAlongSection.{u}) (hfp : FinitePresentation D.f)
    [Flat D.f] [GeometricallyReduced D.f] {x x' : D.X} (hx : x ∈ D.locus) (hspec : x' ⤳ x) :
    x' ∈ D.locus := by
  obtain ⟨i, z, hz⟩ := D.Y.affineOpenCover.openCover.exists_eq (D.f x)
  let g : Spec (D.Y.affineOpenCover.X i) ⟶ D.Y := D.Y.affineOpenCover.f i
  have : IsOpenImmersion g := D.Y.affineOpenCover.map_prop i
  let D' := D.baseChange g
  have hlift (y : D.X) (hy : D.f y ∈ Set.range g) : ∃ w, pullback.fst D.f g w = y := by
    rwa [← Set.mem_range, IsOpenImmersion.range_pullbackFst g D.f]
  obtain ⟨w, rfl⟩ := hlift x ⟨z, hz⟩
  obtain ⟨w', rfl⟩ := hlift x' <|
    (hspec.map D.f.continuous).mem_open g.isOpenEmbedding.isOpen_range ⟨z, hz⟩
  have hw : w' ⤳ w :=
    (pullback.fst D.f g).isOpenEmbedding.isEmbedding.isInducing.specializes_iff.mp hspec
  have : Flat (Y := Spec (D.Y.affineOpenCover.X i)) D'.f :=
    inferInstanceAs (Flat (pullback.snd D.f g))
  have : GeometricallyReduced (Y := Spec (D.Y.affineOpenCover.X i)) D'.f :=
    inferInstanceAs (GeometricallyReduced (pullback.snd D.f g))
  rw [← Set.mem_preimage, ← D.locus_baseChange] at hx ⊢
  exact mem_locus_of_specializes_over_spec D'.f D'.s D'.section_fac
    (finitePresentation_pullback_snd _ _ hfp) hx hw

end ConnectedAlongSection

end AlgebraicGeometry
