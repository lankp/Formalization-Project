/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClopenPartRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuotientByFiniteRelation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPointSetDecomposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono

/-!
# Representability of the open and closed part in Stacks 082H

Let `z : h_{Z₁} ⟶ P` be an étale morphism from an affine scheme to an algebraic space, with open
image `V`.  If the kernel pair of `h_{Z₁} ⟶ V` is given by an affine scheme with finite locally free
projections, then `V` is an affine scheme.  This is used for the finiteness in Stacks 082H.

## Main results

* `AlgebraicGeometry.Space.isEtale_of_comp_mono`: if `f ≫ i` is étale and `i` is a monomorphism,
  then `f` is étale.
* `AlgebraicGeometry.Space.exists_iso_yoneda_of_isEtale_comp_mono_of_affine_kernelPair`: the
  representability for an étale atlas of an algebraic space.
* `AlgebraicGeometry.Space.exists_iso_yoneda_lift_openSubspaceOfPoints_range`: the
  representability of the open image.

## References

* [Stacks Project, Tag 0262](https://stacks.math.columbia.edu/tag/0262)
* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 03FR](https://stacks.math.columbia.edu/tag/03FR)
* [Stacks Project, Tag 03H5](https://stacks.math.columbia.edu/tag/03H5)
* [Stacks Project, Tag 082H](https://stacks.math.columbia.edu/tag/082H)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.MorphismProperty

/-- If `i` is a monomorphism and `f ≫ i` is relatively representable with property `P`, then so is
`f`. -/
theorem relative_of_comp_mono {C : Type*} [Category C] {D : Type*} [Category D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (P : MorphismProperty C) [P.RespectsIso]
    {X Y Z : D} (f : X ⟶ Y) (i : Y ⟶ Z) [Mono i] (h : P.relative F (f ≫ i)) :
    P.relative F f :=
  MorphismProperty.relative.of_exists fun _ g ↦
    ⟨h.rep.pullback (g ≫ i), h.rep.fst (g ≫ i), h.rep.snd (g ≫ i),
      IsPullback.of_comp
        ((cancel_mono i).mp (by
          simpa only [Category.assoc] using (h.rep.isPullback (g ≫ i)).w))
        (h.rep.isPullback (g ≫ i)), h.property_snd (g ≫ i)⟩

end CategoryTheory.MorphismProperty

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Étaleness through a monomorphism -/

/-- If the composite of `f` with a monomorphism is étale, then `f` is étale. -/
theorem isEtale_of_comp_mono {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) (i : G ⟶ H)
    [Mono i] (h : IsEtale B S hS (f ≫ i)) : IsEtale B S hS f := by
  have : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  intro U φ hφ
  refine MorphismProperty.relative_of_comp_mono yoneda _ (φ ≫ f) i ?_
  rw [Category.assoc]
  exact h U φ hφ

/-! ### Representability of the piece -/

/-- Let `V` be an algebraic space over `S` with a monomorphism `i : V ⟶ H`, and let `l : h_{Z₁} ⟶ V`
be surjective with `Z₁` affine and `l ≫ i` étale. Suppose that the kernel pair of `l` is given by
`s, t : R ⟶ Z₁` with `R` affine and `s`, `t` finite locally free. Then `V` is representable by an
affine scheme. -/
theorem exists_iso_yoneda_of_isEtale_comp_mono_of_affine_kernelPair
    {V H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hV : IsAlgebraicSpace B S hS V)
    (i : V ⟶ H) [Mono i] {Z₁ : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj Z₁)]
    (l : yoneda.obj Z₁ ⟶ V) (hetale : IsEtale B S hS (l ≫ i))
    (hsurj : IsSurjective B S hS l)
    (hker : ∃ (R : BigFppfOver B S hS) (s t : R ⟶ Z₁),
      IsPullback (yoneda.map s) (yoneda.map t) l l ∧
        IsAffine ((BigFppfOver.toScheme B S hS).obj R) ∧
        DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map s) ∧
        DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map t)) :
    ∃ (V₀ : BigFppfOver B S hS) (π₀ : Z₁ ⟶ V₀) (e : V ≅ yoneda.obj V₀),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V₀) ∧ l ≫ e.hom = yoneda.map π₀ := by
  obtain ⟨R, s, t, hR, hRaff, hsFLF, htFLF⟩ := hker
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj R) := hRaff
  have hpE := presheaf_etale_of_isEtale B S hS (isEtale_of_comp_mono B S hS l i hetale)
  have hpS := (presheafSurjective_iff_isSurjective_yoneda B S hS V hV Z₁ l).mpr hsurj
  exact exists_iso_yoneda_of_kernelPair_of_affine_finiteLocallyFree B S hS s t hsFLF htFLF
    hV l hR hpS hpE

/-- Let `P` be an algebraic space over `S` and let `z : h_{Z₁} ⟶ P` be étale with `Z₁` affine and
with open image in `|P|`. Suppose that the kernel pair of the factorization of `z` through the open
subspace on this image is given by an affine scheme with finite locally free projections. Then this
open subspace is representable by an affine scheme. -/
theorem exists_iso_yoneda_lift_openSubspaceOfPoints_range
    {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hP : IsAlgebraicSpace B S hS P)
    {Z₁ : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj Z₁)]
    (z : yoneda.obj Z₁ ⟶ P) (hze : IsEtale B S hS z)
    (hopen : _root_.IsOpen (Set.range (pointsMap B S hS (yoneda.obj Z₁) z)))
    (hker : ∃ (R : BigFppfOver B S hS) (s t : R ⟶ Z₁),
      IsPullback (yoneda.map s) (yoneda.map t)
          (Subfunctor.lift z (range_le_openSubspaceOfPoints_range_pointsMap z))
          (Subfunctor.lift z (range_le_openSubspaceOfPoints_range_pointsMap z)) ∧
        IsAffine ((BigFppfOver.toScheme B S hS).obj R) ∧
        DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map s) ∧
        DCAG.Morphisms.IsFiniteLocallyFree ((BigFppfOver.toScheme B S hS).map t)) :
    ∃ (V₀ : BigFppfOver B S hS) (π₀ : Z₁ ⟶ V₀)
      (e : (openSubspaceOfPoints B S hS P
        (Set.range (pointsMap B S hS (yoneda.obj Z₁) z))).toFunctor ≅ yoneda.obj V₀),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V₀) ∧
        Subfunctor.lift z (range_le_openSubspaceOfPoints_range_pointsMap z) ≫ e.hom =
          yoneda.map π₀ := by
  have hVs : IsOpenSubspace B S hS
      (openSubspaceOfPoints B S hS P (Set.range (pointsMap B S hS (yoneda.obj Z₁) z))) :=
    isOpenSubspace_openSubspaceOfPoints B S hS hP _ hopen
  refine exists_iso_yoneda_of_isEtale_comp_mono_of_affine_kernelPair B S hS hVs.1
    (openSubspaceOfPoints B S hS P
      (Set.range (pointsMap B S hS (yoneda.obj Z₁) z))).ι _ ?_
    (isSurjective_lift_openSubspaceOfPoints_range B S hS z) hker
  rw [Subfunctor.lift_ι]
  exact hze

end AlgebraicGeometry.Space
