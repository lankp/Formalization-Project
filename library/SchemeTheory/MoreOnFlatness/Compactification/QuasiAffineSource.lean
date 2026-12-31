/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/QuasiAffineSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnFlatness.Flattening.Compactifications
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.ProjectiveSpaceImmersion

/-!
# Compactifications from immersions

## Main results

* `AlgebraicGeometry.exists_quasiCompact_compactificationOf_of_isImmersion_isProper`: a scheme with
  a quasi-compact immersion into a scheme proper over `S` has a compactification over `S`.
* `AlgebraicGeometry.exists_quasiCompact_compactificationOf_of_isQuasiAffine`: so does a
  quasi-affine scheme separated and of finite type over a quasi-compact and quasi-separated scheme
  `S`.

## References

* [Stacks Project, Tag 0F41](https://stacks.math.columbia.edu/tag/0F41)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A scheme with a quasi-compact immersion into a scheme proper over `S` has a compactification
over `S`. -/
theorem exists_quasiCompact_compactificationOf_of_isImmersion_isProper
    {X Y S : Scheme.{u}} (i : X ⟶ Y) (p : Y ⟶ S)
    [IsImmersion i] [QuasiCompact i] [IsProper p] :
    ∃ j : CompactificationOf (Over.mk (i ≫ p)), QuasiCompact j.immersion := by
  let obj : StructuredArrow (Over.mk (i ≫ p)) (𝟭 (Over S)) :=
    StructuredArrow.mk (Over.homMk i.toImage (by
      change i.toImage ≫ (i.imageι ≫ p) = i ≫ p
      rw [← Category.assoc, Scheme.Hom.toImage_imageι]) :
        Over.mk (i ≫ p) ⟶ Over.mk (i.imageι ≫ p))
  exact ⟨⟨obj, inferInstanceAs (IsOpenImmersion i.toImage),
    inferInstanceAs (IsProper (i.imageι ≫ p))⟩, inferInstanceAs (QuasiCompact i.toImage)⟩

/-- A quasi-affine scheme that is separated and of finite type over a quasi-compact and
quasi-separated scheme `S` has a compactification over `S`.  See also [SGA, 4½ Arcata 4.5.3],
[SGA, 4½ Th_finitude 2.8], [SGA, 7 XIII 2.1.6]. -/
@[stacks 0F41 "the case of a quasi-affine source"]
theorem exists_quasiCompact_compactificationOf_of_isQuasiAffine
    {X S : Scheme.{u}} (f : X ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S] [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] [X.IsQuasiAffine] :
    ∃ j : CompactificationOf (Over.mk f), QuasiCompact j.immersion := by
  obtain ⟨n, i, _, hif⟩ := exists_immersion_projectiveSpace f
  have : QuasiSeparatedSpace (ProjectiveSpace n S) :=
    quasiSeparatedSpace_of_quasiSeparated (ProjectiveSpace n S ↘ S)
  rw [← hif]
  exact exists_quasiCompact_compactificationOf_of_isImmersion_isProper i
    (ProjectiveSpace n S ↘ S)

end AlgebraicGeometry
