/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Smooth/StandardRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint

/-!
# Standard smooth coverings refine smooth coverings

Every smooth covering of an affine scheme has a finite refinement by affine schemes which are
standard smooth over the base and open in members of the covering.

## Main results

* `AlgebraicGeometry.exists_finite_affine_standardSmooth_refinement`: this refinement.

## References

* [Stacks Project, Tag 0222](https://stacks.math.columbia.edu/tag/0222)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- A smooth morphism onto an affine scheme is standard smooth on an affine open neighbourhood
of any given point of its source. -/
private lemma local_standardSmooth {X T : Scheme.{u}} [IsAffine T]
    (f : X ⟶ T) [Smooth f] (x : X) :
    ∃ (W : X.Opens) (hW : IsAffineOpen W), x ∈ W ∧
      IsStandardSmooth (hW.fromSpec ≫ f) := by
  have hsm : InfinitesimalLifting.SmoothAt f x := by
    rw [InfinitesimalLifting.smoothAt_iff_exists_affine]
    obtain ⟨V, hV, hfxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := T) (x := f.base x) (U := ⊤) (by simp)
    obtain ⟨U, hU, hxU, hUV⟩ :=
      exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := f ⁻¹ᵁ V) hfxV
    exact ⟨U, V, hU, hV, hxU, hUV,
      HasRingHomProperty.appLE (@Smooth) f ‹Smooth f› ⟨V, hV⟩ ⟨U, hU⟩ hUV⟩
  obtain ⟨W, hW, hxW, hWT, hstd⟩ :=
    (InfinitesimalLifting.smoothAt_iff_exists_affine_isStandardSmooth f x ⊤
      (isAffineOpen_top T) (by simp)).mp hsm
  refine ⟨W, hW, hxW, ?_⟩
  have : IsAffine W.toScheme := hW
  have : IsAffine (⊤ : T.Opens).toScheme := isAffineOpen_top T
  let e : Arrow.mk (f.resLE ⊤ W hWT) ≅ Arrow.mk (hW.fromSpec ≫ f) :=
    Arrow.isoMk hW.isoSpec T.topIso (by
      dsimp; rw [← Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec]
      exact (Scheme.Hom.resLE_comp_ι f hWT).symm)
  exact (isStandardSmooth_iff_of_arrow_iso
    (f.resLE ⊤ W hWT) (hW.fromSpec ≫ f) e).mp hstd

/-- Every point of `T` is in the image of a standard smooth morphism from an affine open of a member
of a smooth covering. -/
private theorem exists_isStandardSmooth_chart {T : Scheme.{u}} [IsAffine T]
    (U : T.Cover.{v} (Scheme.precoverage (@Smooth.{u}))) (t : T) :
    ∃ (i : U.I₀) (R : CommRingCat.{u}) (g : Spec R ⟶ U.X i), IsOpenImmersion g ∧
      Smooth (g ≫ U.f i) ∧ IsStandardSmooth (g ≫ U.f i) ∧ t ∈ Set.range (g ≫ U.f i) := by
  obtain ⟨i, y, hy⟩ := ((Scheme.presieve₀_mem_precoverage_iff U.toPreZeroHypercover).mp U.mem₀).1 t
  have : Smooth (U.f i) := U.map_prop i
  obtain ⟨W, hW, hyW, hstd⟩ := local_standardSmooth (U.f i) y
  obtain ⟨z, hz⟩ := hW.range_fromSpec.ge hyW
  exact ⟨i, _, hW.fromSpec, hW.isOpenImmersion_fromSpec, inferInstance, hstd, z,
    (congrArg (U.f i) hz).trans hy⟩

/-- A smooth covering of an affine scheme has a finite refinement by affine schemes which are
standard smooth over the target; each member of the refinement is an open subscheme of a member of
the original covering. -/
@[stacks 0222]
theorem exists_finite_affine_standardSmooth_refinement {T : Scheme.{u}} [IsAffine T]
    (U : T.Cover.{v} (Scheme.precoverage (@Smooth.{u}))) :
    ∃ (V : T.AffineCover.{u} (@Smooth.{u}))
        (refinement : V.cover.toPreZeroHypercover.Hom U.toPreZeroHypercover),
      Finite V.I₀ ∧
        (∀ j, IsStandardSmooth (V.f j)) ∧
          ∀ j, IsOpenImmersion (refinement.h₀ j) := by
  choose i R g _ hsm hstd hmem using exists_isStandardSmooth_chart U
  let φ (t : T) : Spec (R t) ⟶ T := g t ≫ U.f (i t)
  have hopen (t : T) : IsOpen (Set.range (φ t)) :=
    have : Smooth (φ t) := hsm t
    (φ t).isOpenMap.isOpen_range
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun t : T ↦ Set.range (φ t))
    fun t ↦ (hopen t).mem_nhds (hmem t)
  have hs' (t : T) : ∃ q : s, t ∈ Set.range (φ q.1) := by
    obtain ⟨q, hq, hqt⟩ := Set.mem_iUnion₂.mp (hs.ge (Set.mem_univ t))
    exact ⟨⟨q, hq⟩, hqt⟩
  let V : T.AffineCover.{u} (@Smooth.{u}) :=
    { I₀ := s
      X q := R q.1
      f q := φ q.1
      idx t := (hs' t).choose
      covers t := (hs' t).choose_spec
      map_prop q := hsm q.1 }
  exact ⟨V, { s₀ q := i q.1, h₀ q := g q.1, w₀ q := rfl }, inferInstanceAs (Finite s),
    fun q ↦ hstd q.1, fun q ↦ inferInstanceAs (IsOpenImmersion (g q.1))⟩

end AlgebraicGeometry
