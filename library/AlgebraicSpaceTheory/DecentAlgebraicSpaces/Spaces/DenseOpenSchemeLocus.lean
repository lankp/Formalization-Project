/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DenseOpenSchemeLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFiniteUniversallyBounded
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImageRepresentableInduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import Preliminaries.Categories.PullbackCancelMono
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae

/-!
# Rydh's theorem: a decent algebraic space has a dense schematic open subspace

Tag 086U, due to David Rydh, says that a *decent* algebraic space over a scheme `S` contains a
dense open subspace which is a scheme. This file proves statements about a single scheme and
permanence statements for decency used in its proof, and deduces the conclusion of Tag 086U
from its geometric core, that a nonempty decent algebraic space has a nonempty representable
open subspace, taken as a hypothesis: either for every nonempty decent algebraic space
(`hcore`), or only for those carrying an affine étale chart surjective on points (`hchart`).

## Main results

* `AlgebraicGeometry.Space.isQuasiCompact_of_comp_mono`: quasi-compactness of a morphism of
  algebraic spaces over `S` in the sense of Tag 03HE may be cancelled against a monomorphism on
  the target side.
* `AlgebraicGeometry.Space.eq_openSubspaceOfPoints_range_pointsMap_ι`: an open subspace is the
  subspace cut out by its own set of points.
* `AlgebraicGeometry.Space.exists_comp_ι_eq_fieldMorphism`: a field-valued point whose class
  lies in the point set of an open subspace factors through that open subspace.
* `AlgebraicGeometry.Space.isDecentSpace_of_isOpenSubspace`: an open subspace of a decent
  algebraic space over `S` is decent.

## References

* [Stacks Project, Tag 086U](https://stacks.math.columbia.edu/tag/086U)
* [Stacks Project, Tag 086T](https://stacks.math.columbia.edu/tag/086T)
* [Stacks Project, Tag 03JI](https://stacks.math.columbia.edu/tag/03JI)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03I8](https://stacks.math.columbia.edu/tag/03I8)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03FX](https://stacks.math.columbia.edu/tag/03FX)
* [Stacks Project, Tag 01Z2](https://stacks.math.columbia.edu/tag/01Z2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-! ### Cancelling a monomorphism out of quasi-compactness -/

set_option synthInstance.maxHeartbeats 200000 in
-- instance search for the pullbacks (`IsPullback.of_hasPullback`) of functors on the fppf site
/-- If `f ≫ m` is a quasi-compact morphism of algebraic spaces over `S` in the sense of
Tag 03HE and `m` is a monomorphism, then `f` is quasi-compact. -/
theorem isQuasiCompact_of_comp_mono {F Y X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ Y) (m : Y ⟶ X) [Mono m] (hf : IsQuasiCompact B S hS (f ≫ m)) :
    IsQuasiCompact B S hS f := by
  intro Z hZ hZqc g
  exact (hf Z hZ hZqc (g ≫ m)).of_iso B S hS
    (isPullback_comp_mono (IsPullback.of_hasPullback g f) m).isoPullback.symm

/-! ### An open subspace is cut out by its own point set -/

/-- An open subspace of an algebraic space over `S` is the subspace cut out by its own set of
points. -/
theorem eq_openSubspaceOfPoints_range_pointsMap_ι
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {G : Subfunctor X} (hG : IsOpenSubspace B S hS G) :
    G = openSubspaceOfPoints B S hS X
      (Set.range (pointsMap B S hS G.toFunctor G.ι)) := by
  have hopen : IsOpen (Set.range (pointsMap B S hS G.toFunctor G.ι)) :=
    isOpen_range_pointsMap_of_isOpenImmersion B S hS G.ι hG.2
  have hrange := range_pointsMap_ι_openSubspaceOfPoints B S hS
    (F := X) (Set.range (pointsMap B S hS G.toFunctor G.ι))
  refine le_antisymm (le_of_range_pointsMap_ι_subset B S hS
      (isOpenSubspace_openSubspaceOfPoints B S hS hX _ hopen) ?_)
    (le_of_range_pointsMap_ι_subset B S hS hG ?_) <;> rw [hrange]

/-- A field-valued point whose class lies in the point set of an open subspace factors through
that open subspace. -/
theorem exists_comp_ι_eq_fieldMorphism
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {G : Subfunctor X} (hG : IsOpenSubspace B S hS G)
    (p : FieldValuedPoint B S hS X)
    (hp : p.class B S hS X ∈ Set.range (pointsMap B S hS G.toFunctor G.ι)) :
    ∃ g : yoneda.obj (FieldValuedPoint.siteObject B S hS X p) ⟶ G.toFunctor,
      g ≫ G.ι = fieldMorphism B S hS X p := by
  set W := Set.range (pointsMap B S hS G.toFunctor G.ι) with hW
  have hGeq := eq_openSubspaceOfPoints_range_pointsMap_ι B S hS hX hG
  rw [hGeq]
  have hmem : p.value ∈ (openSubspaceOfPoints B S hS X W).obj
      (Opposite.op (FieldValuedPoint.siteObject B S hS X p)) := by
    rintro y ⟨w, rfl⟩
    obtain ⟨q, rfl⟩ := Quot.exists_rep w
    rw [FieldValuedPoint.pointsMap_class_eq_class]
    exact hp
  exact ⟨yonedaEquiv.symm ⟨p.value, hmem⟩,
    yonedaEquiv_symm_naturality_right _ (openSubspaceOfPoints B S hS X W).ι _⟩

/-! ### Decency passes to open subspaces -/

/-- An open subspace of a decent algebraic space over `S` is decent. -/
theorem isDecentSpace_of_isOpenSubspace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hdec : IsDecentSpace B S hS X)
    {G : Subfunctor X} (hG : IsOpenSubspace B S hS G) :
    IsDecentSpace B S hS G.toFunctor := by
  intro y
  obtain ⟨p, hpx, hmono, hqc⟩ := hdec (pointsMap B S hS G.toFunctor G.ι y)
  obtain ⟨g, hg⟩ := exists_comp_ι_eq_fieldMorphism B S hS hX hG p (hpx ▸ ⟨y, rfl⟩)
  have hfield : fieldMorphism B S hS G.toFunctor
      (FieldValuedPoint.map B S hS (yoneda.obj (FieldValuedPoint.siteObject B S hS X p)) g
        (FieldValuedPoint.tautological B S hS p)) = g := by
    change yonedaEquiv.symm (yonedaEquiv g) = g
    exact yonedaEquiv.symm_apply_apply g
  refine ⟨FieldValuedPoint.map B S hS (yoneda.obj (FieldValuedPoint.siteObject B S hS X p)) g
    (FieldValuedPoint.tautological B S hS p), ?_, ?_, ?_⟩
  · refine pointsMap_injective_of_mono B S hS G.ι ?_
    rw [← pointsMap_class, ← pointsMap_comp_apply, hg, ← hpx]
    exact FieldValuedPoint.pointsMap_class_eq_class B S hS p
      (FieldValuedPoint.tautological B S hS p)
  · have hgm : Mono (g ≫ G.ι) := by rw [hg]; exact hmono
    rw [hfield]
    exact CategoryTheory.mono_of_mono g G.ι
  · rw [hfield]
    exact isQuasiCompact_of_comp_mono B S hS g G.ι (by rw [hg]; exact hqc)

end AlgebraicGeometry.Space

end
