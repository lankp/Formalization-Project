/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteFlatChartRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuotientByFiniteRelation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts
public import SchemeTheory.PropertiesOfSchemes.FiniteSetInAffineOpen

/-!
# Algebraic spaces with a finite locally free chart

Let `f : h_Z ⟶ X` be a surjective étale chart of an algebraic space over `S` that is finite
locally free.  If `Z` has an immersion into an affine scheme, then `X` is a scheme, the quotient of
`Z` by `Z ×[X] Z`.

## Main results

* `AlgebraicGeometry.exists_represents_quotientSheaf_of_extendsRelation_of_affineOrbits`: the
  quotient sheaf of a finite locally free equivalence relation whose orbits lie in affine opens is a
  scheme.
* `AlgebraicGeometry.Space.isRepresentable_of_surjectiveEtale_finiteLocallyFree_of_isImmersion`

## References

* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids DCAG.Morphisms

universe u

namespace AlgebraicGeometry

/-- Let `s, t : R ⟶ U` be morphisms of schemes with `s` finite locally free, and let `U` have an
immersion into an affine scheme.  Then `t(s⁻¹(u))` lies in an affine open of `U` for every point
`u`. -/
theorem exists_isAffineOpen_image_preimage_singleton_of_isImmersion {R U Y : Scheme.{u}}
    [IsAffine Y] (s t : R ⟶ U) (i : U ⟶ Y) [IsImmersion i]
    (hs : IsFiniteLocallyFree s) (u : U) :
    ∃ W : U.Opens, IsAffineOpen W ∧ t.base '' (s.base ⁻¹' {u}) ⊆ (W : Set U) := by
  have : IsFinite s :=
    ((isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation s).mp hs).1
  exact exists_isAffineOpen_of_isImmersion_of_isAffine i
    ((s.finite_preimage_singleton u).image _)

/-- Let `j` be an equivalence relation on a scheme `U` over `S` with finite locally free source and
target, and let `U` and `R` belong to a big fppf site containing `S`.  Assume that every nonempty
closed subset of `U` contains a point whose orbit lies in an affine open of `U`.  Then the quotient
sheaf of `j` is represented by a scheme `M` of the site, compatibly with a morphism `π : U ⟶ M`.
See also [SGA 3, V 4.1]. -/
theorem exists_represents_quotientSheaf_of_extendsRelation_of_affineOrbits {S : Scheme.{u}}
    {R U : Over S} (j : PreRelation R U) (G : GroupoidScheme S) (hExt : ExtendsRelation j G)
    [IsFiniteLocallyFree j.source.left] [IsFiniteLocallyFree j.target.left]
    [IsEquivalenceRelation j.target j.source]
    (B : BigFppfSite.{u}) (hS : B.Contains S) (hU : B.Contains U.left)
    (hR : B.Contains R.left)
    (horbit : ∀ Z : Set U.left, IsClosed Z → Z.Nonempty →
      ∃ u ∈ Z, ∃ W : U.left.Opens, IsAffineOpen W ∧
        j.target.left.base '' (j.source.left.base ⁻¹' {u}) ⊆ (W : Set U.left)) :
    ∃ (M : Over S) (π : U ⟶ M), B.Contains M.left ∧
      ∃ hM : Presheaf.IsSheaf (BigFppfOver.topology B S hS)
          (points (Over.post B.inclusion) M),
        ∃ q : quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) j ⟶
            (⟨points (Over.post B.inclusion) M, hM⟩ :
              Sheaf (BigFppfOver.topology B S hS) (Type u)),
          IsIso q ∧
            toQuotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) j ≫ q.hom =
              (Over.post B.inclusion).op.whiskerLeft (yoneda.map π) := by
  obtain ⟨hobj, harr, hsrc, htgt⟩ := hExt
  subst hobj harr
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hsrc htgt
  have hj : j = prod.lift G.target G.source :=
    prod.hom_ext (by rw [prod.lift_fst, htgt]) (by rw [prod.lift_snd, hsrc])
  have h1 : IsFiniteLocallyFree G.source.left := by rw [hsrc]; infer_instance
  have h2 : IsFiniteLocallyFree G.target.left := by rw [htgt]; infer_instance
  have h3 : IsEquivalenceRelation G.target G.source := by rw [hsrc, htgt]; infer_instance
  rw [← hsrc, ← htgt] at horbit
  obtain ⟨M, π, hM, -, -, -, hMsheaf, q, hq, hfac⟩ :=
    Space.exists_quotientMap_isRepresented_of_affineOrbits G B hS hU hR horbit
  refine ⟨M, π, hM, ?_⟩
  rw [hj]
  exact ⟨hMsheaf, q, hq, hfac⟩

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f : h_Z ⟶ V` be a surjective étale chart of an algebraic space over `S` whose kernel pair
`s, t : R ⟶ Z` is finite locally free.  If `Z` has an immersion into an affine scheme, then `V` is
represented by a scheme of the site. -/
theorem exists_iso_yoneda_of_kernelPair_of_finiteLocallyFree_of_isImmersion
    {Z R : BigFppfOver B S hS} (s t : R ⟶ Z)
    (hsFLF : IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map s))
    (htFLF : IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map t))
    {Y : Scheme.{u}} [IsAffine Y]
    (i : (BigFppfOver.toScheme B S hS).obj Z ⟶ Y)
    [_root_.AlgebraicGeometry.IsImmersion i]
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V)
    (f : yoneda.obj Z ⟶ V)
    (hR : IsPullback (yoneda.map s) (yoneda.map t) f f)
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (hetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f) :
    ∃ (V₀ : BigFppfOver B S hS) (π₀ : Z ⟶ V₀) (e : V ≅ yoneda.obj V₀),
      f ≫ e.hom = yoneda.map π₀ := by
  let j := relation B S hS s t
  have hjs : j.source = (Over.post B.inclusion).map s := prod.lift_snd _ _
  have hjt : j.target = (Over.post B.inclusion).map t := prod.lift_fst _ _
  have : IsEquivalenceRelation j.target j.source := by
    rw [hjt, hjs]
    exact isEquivalenceRelation_of_isPullback B S hS f t s hR.flip
  have hs : IsFiniteLocallyFree j.source.left := by rw [hjs]; exact hsFLF
  have : IsFiniteLocallyFree j.target.left := by rw [hjt]; exact htFLF
  obtain ⟨M, π, hM, hMsheaf, q, hq, hqfac⟩ :=
    exists_represents_quotientSheaf_of_extendsRelation_of_affineOrbits j
      (groupoidSchemeOfIsEquivalenceRelation j)
      (groupoidSchemeOfIsEquivalenceRelation_extendsRelation j) B hS Z.left.property
      R.left.property fun _ _ ⟨u, hu⟩ ↦
        ⟨u, hu, exists_isAffineOpen_image_preimage_singleton_of_isImmersion _ _ i hs u⟩
  obtain ⟨hRsh, hZsh, ⟨hcolim⟩⟩ := isCoequalizer_of_surjectiveEtale B S hS f s t hR hV hsurj hetale
  obtain ⟨π₀, e, he⟩ := exists_iso_yoneda_of_descent_of_represents
    (BigFppfOver.topology B S hS) (Over.post (X := B.obj hS) B.inclusion) s t hjs hjt hV.isSheaf f
    hR.w (existsUnique_desc_of_isColimit (BigFppfOver.topology B S hS)
      (⟨yoneda.map s⟩ : (⟨yoneda.obj R, hRsh⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶
        ⟨yoneda.obj Z, hZsh⟩) ⟨yoneda.map t⟩
      (⟨f⟩ : (⟨yoneda.obj Z, hZsh⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶
        ⟨V, hV.isSheaf⟩) _ hcolim)
    (Over.mk (X := B.obj hS) (Y := (⟨M.left, hM⟩ : B.Schemes)) (ObjectProperty.homMk M.hom)) π
    hMsheaf q hq hqfac
  exact ⟨_, π₀, e, he⟩

/-- Let `f : h_Z ⟶ V` be a surjective étale and finite locally free chart of an algebraic space over
`S`.  If `Z` has an immersion into an affine scheme, then `V` is a scheme. -/
theorem isRepresentable_of_surjectiveEtale_finiteLocallyFree_of_isImmersion
    {Z : BigFppfOver B S hS} {Y : Scheme.{u}} [IsAffine Y]
    (i : (BigFppfOver.toScheme B S hS).obj Z ⟶ Y)
    [_root_.AlgebraicGeometry.IsImmersion i]
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V)
    (f : yoneda.obj Z ⟶ V)
    (hflf : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@IsFiniteLocallyFree.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f)
    (hetale : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f) :
    V.IsRepresentable := by
  set hf := hflf.rep with hfdef
  have htFLF : IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map (hf.snd f)) :=
    hflf.property_snd f
  have hsym : hf.symmetry hf ≫ hf.snd f = hf.fst' f :=
    Functor.relativelyRepresentable.symmetry_snd hf hf
  have hsFLF : IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map (hf.fst' f)) := by
    rw [← hsym, CategoryTheory.Functor.map_comp]
    exact MorphismProperty.RespectsIso.precomp
      (@IsFiniteLocallyFree.{u} : MorphismProperty Scheme.{u})
      ((BigFppfOver.toScheme B S hS).map (hf.symmetry hf)) _ htFLF
  obtain ⟨V₀, π₀, e, -⟩ := exists_iso_yoneda_of_kernelPair_of_finiteLocallyFree_of_isImmersion
    B S hS (hf.fst' f) (hf.snd f) hsFLF htFLF i hV f (hf.isPullback' f) hsurj hetale
  exact CategoryTheory.isRepresentable_of_natIso _ e.symm

end Space

end AlgebraicGeometry
