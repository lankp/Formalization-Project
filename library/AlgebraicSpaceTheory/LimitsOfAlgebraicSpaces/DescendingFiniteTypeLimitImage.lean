/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendingFiniteTypeLimitImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceRange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartNoetherianSituation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitSituation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.NoetherianSystem
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison
public import SchemeTheory.PropertiesOfSchemes.FreeSections

/-!
# Scheme-theoretic images and closed subspaces

## Main results

* `AlgebraicGeometry.Space.ker_le_of_mem_schemeTheoreticImageSubfunctor`: a function that vanishes
  on `A` vanishes on the scheme-theoretic image of `A`.
* `AlgebraicGeometry.Space.isClosedSubspace_range_of_isClosedImmersion`: the range of a closed
  immersion is a closed subspace.
* `AlgebraicGeometry.Space.isQuasiCompact_of_isAffineHom`: an affine morphism is quasi-compact.

## References

* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 03WH](https://stacks.math.columbia.edu/tag/03WH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The scheme-theoretic image of a morphism of the site is in the site. -/
private theorem exists_schemeImage_site {A V : BigFppfOver B S hS} (f : A ⟶ V) :
    ∃ (R : BigFppfOver B S hS) (q : R ⟶ V) (l : A ⟶ R),
      ∃ e : (BigFppfOver.toScheme B S hS).obj R ≅
          ((BigFppfOver.toScheme B S hS).map f).image,
        (BigFppfOver.toScheme B S hS).map q =
            e.hom ≫ ((BigFppfOver.toScheme B S hS).map f).imageι ∧
          l ≫ q = f := by
  have hI : B.Contains ((BigFppfOver.toScheme B S hS).map f).image :=
    lt_of_le_of_lt (Scheme.size_le_of_mono_quasiCompact
      ((BigFppfOver.toScheme B S hS).map f).imageι) V.left.property
  let qI : B.obj hI ⟶ V.left := B.inclusion.preimage (X := B.obj hI) (Y := V.left)
    ((BigFppfOver.toScheme B S hS).map f).imageι
  let lI : A.left ⟶ B.obj hI := B.inclusion.preimage (X := A.left) (Y := B.obj hI)
    ((BigFppfOver.toScheme B S hS).map f).toImage
  have hlI : lI ≫ qI = f.left := by
    refine B.inclusion.map_injective ?_
    rw [B.inclusion.map_comp, B.inclusion.map_preimage (X := A.left) (Y := B.obj hI)
      ((BigFppfOver.toScheme B S hS).map f).toImage,
      B.inclusion.map_preimage (X := B.obj hI) (Y := V.left)
        ((BigFppfOver.toScheme B S hS).map f).imageι]
    change ((BigFppfOver.toScheme B S hS).map f).toImage ≫
      ((BigFppfOver.toScheme B S hS).map f).imageι = (BigFppfOver.toScheme B S hS).map f
    rw [Scheme.Hom.toImage_imageι]
  refine ⟨Over.mk (qI ≫ V.hom), Over.homMk qI, Over.homMk lI (by
    change lI ≫ (qI ≫ V.hom) = A.hom
    rw [← Category.assoc, hlI, f.w]), eqToIso (by rfl), ?_, ?_⟩
  · change B.inclusion.map qI = _
    rw [B.inclusion.map_preimage (X := B.obj hI) (Y := V.left)
      ((BigFppfOver.toScheme B S hS).map f).imageι]
    simp
  · ext
    exact congrArg (fun k ↦ k.hom) hlI

/-- The kernel of `g` is in the kernel of each point of the scheme-theoretic image of `g`. -/
theorem ker_le_of_mem_schemeTheoreticImageSubfunctor {A V T : BigFppfOver B S hS}
    (g : A ⟶ V) (t : T ⟶ V)
    (ht : t ∈ (schemeTheoreticImageSubfunctor B S hS (yoneda.map g)).obj (op T)) :
    ((BigFppfOver.toScheme B S hS).map g).ker ≤
      ((BigFppfOver.toScheme B S hS).map t).ker := by
  obtain ⟨R, q, l, e, hq, hlq⟩ := exists_schemeImage_site B S hS g
  have hqc : AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map q) := by
    rw [hq]; infer_instance
  have hZ : IsClosedSubspace B S hS (Subfunctor.range (yoneda.map q)) :=
    AlgebraicGeometry.Space.isClosedSubspace_range_yoneda_map B S hS q hqc
  have hle : schemeTheoreticImageSubfunctor B S hS (yoneda.map g) ≤
      Subfunctor.range (yoneda.map q) := by
    refine schemeTheoreticImageSubfunctor_le B S hS (yoneda.map g) hZ ?_
    rw [← hlq, yoneda.map_comp]
    exact Subfunctor.range_comp_le _ _
  obtain ⟨r, hr⟩ := hle (op T) ht
  change r ≫ q = t at hr
  have hfac : ((BigFppfOver.toScheme B S hS).map r ≫ e.hom) ≫
      ((BigFppfOver.toScheme B S hS).map g).imageι =
      (BigFppfOver.toScheme B S hS).map t := by
    rw [Category.assoc, ← hq, ← Functor.map_comp, hr]
  calc ((BigFppfOver.toScheme B S hS).map g).ker
      = ((BigFppfOver.toScheme B S hS).map g).imageι.ker :=
        (Scheme.IdealSheafData.ker_subschemeι _).symm
    _ ≤ (((BigFppfOver.toScheme B S hS).map r ≫ e.hom) ≫
          ((BigFppfOver.toScheme B S hS).map g).imageι).ker :=
        Scheme.Hom.le_ker_comp _ _
    _ = ((BigFppfOver.toScheme B S hS).map t).ker := congrArg Scheme.Hom.ker hfac

/-- The range of a closed immersion of an algebraic space is a closed subspace. -/
theorem isClosedSubspace_range_of_isClosedImmersion
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ G)
    (hF : IsAlgebraicSpace B S hS F) (hp : IsClosedImmersion B S hS p) :
    IsClosedSubspace B S hS (Subfunctor.range p) := by
  have hmono : Mono p := mono_of_isClosedImmersion B S hS p hp
  refine ⟨isAlgebraicSpace_of_iso B S hS (asIso (Subfunctor.toRange p)) hF, ?_⟩
  have heq : (asIso (Subfunctor.toRange p)).inv ≫ p = (Subfunctor.range p).ι :=
    (asIso (Subfunctor.toRange p)).inv_comp_eq.2 (Subfunctor.toRange_ι p).symm
  exact heq ▸ MorphismProperty.RespectsIso.precomp
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)))
    (asIso (Subfunctor.toRange p)).inv p hp

/-- An affine morphism of algebraic spaces is quasi-compact. -/
theorem isQuasiCompact_of_isAffineHom {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G)
    (hf : IsAffineHom B S hS f) : IsQuasiCompact B S hS f := by
  refine isQuasiCompact_of_isQuasiCompactSpace_pullback_affine B S hS hF hG f ?_
  intro T hTaff h
  obtain ⟨W, p, q, hpb⟩ := hf ⟨T, hTaff⟩ h
  exact isQuasiCompactSpace_of_iso B S hS
    (hpb.flip.isoIsPullback _ _ (IsPullback.of_hasPullback h f))
    (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ W.property)

end Space

end AlgebraicGeometry
