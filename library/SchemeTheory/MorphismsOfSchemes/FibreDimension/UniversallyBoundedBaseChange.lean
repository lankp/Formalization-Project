/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/UniversallyBoundedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange

/-!
# Bounded degrees of fibres and base change

## Main results

* `AlgebraicGeometry.boundsFiberDegrees_isStableUnderBaseChange`: a bound for the degrees of the
  fibres is one for those of every base change.
* `AlgebraicGeometry.boundsFiberDegrees_iff_field_baseChange`: it suffices to consider base changes
  to spectra of fields.
* `AlgebraicGeometry.boundsFiberDegrees_of_isFiniteLocallyFreeOfRank`: the degree of a finite
  locally free morphism is a bound.

## References

* [Stacks Project, Tag 03J5](https://stacks.math.columbia.edu/tag/03J5)
* [Stacks Project, Tag 03J7](https://stacks.math.columbia.edu/tag/03J7)
* [Stacks Project, Tag 0CC2](https://stacks.math.columbia.edu/tag/0CC2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Stacks 03J7.** A bound for the degrees of the fibres of a morphism is one for those of every
base change. -/
@[stacks 03J7]
instance boundsFiberDegrees_isStableUnderBaseChange (n : ℤ) :
    MorphismProperty.IsStableUnderBaseChange
      (fun {X Y : Scheme.{u}} (f : X ⟶ Y) ↦ BoundsFiberDegrees f n) := by
  constructor
  intro X Y Y' S f g f' g' sq hg y
  obtain ⟨r, hr, hrank⟩ := hg (f y)
  exact ⟨r, hr, MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property.{u} r)
    (isPullback_fiberToSpecResidueField_of_isPullback sq y) hrank⟩

/-- In a cartesian square, a bound for the degrees of the fibres of `g` is one for those of its base
change `g'`. -/
theorem boundsFiberDegrees_of_isPullback {X Y Y' S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    {f' : Y' ⟶ Y} {g' : Y' ⟶ X} (sq : IsPullback f' g' g f) {n : ℤ}
    (hg : BoundsFiberDegrees g n) : BoundsFiberDegrees g' n :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := fun {X Y : Scheme.{u}} (f : X ⟶ Y) ↦ BoundsFiberDegrees f n) sq hg

/-- For a field `k`, the morphism from the spectrum of the residue field at the point of `Spec k` is
an isomorphism. -/
lemma isIso_fromSpecResidueField_closedPoint (k : Type u) [Field k] :
    IsIso ((Spec (.of k)).fromSpecResidueField (IsLocalRing.closedPoint k : Spec (.of k))) := by
  let p : Spec (.of k) := IsLocalRing.closedPoint k
  have : IsIso (CommRingCat.ofHom (algebraMap k p.asIdeal.ResidueField)) :=
    p.asIdeal.algEquivResidueFieldOfField.toRingEquiv.toCommRingCatIso.isIso_hom
  change IsIso ((Spec (.of k)).fromSpecResidueField p)
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  infer_instance

/-- **Stacks 03J5, on base changes.** The degrees of the fibres of `f` are at most `n` if and only
if every base change of `f` to the spectrum of a field is finite locally free of degree at most `n`.
-/
@[stacks 03J5 "bounded_degree_iff_field_base_changes"]
theorem boundsFiberDegrees_iff_field_baseChange {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℤ) :
    BoundsFiberDegrees f n ↔
      ∀ (k : Type u) [Field k] (g : Spec (.of k) ⟶ Y),
        ∃ r : ℕ, (r : ℤ) ≤ n ∧
          DCAG.Morphisms.IsFiniteLocallyFreeOfRank (pullback.fst g f) r := by
  constructor
  · intro h k _ g
    obtain ⟨r, hr, hrank⟩ := boundsFiberDegrees_of_isPullback (IsPullback.of_hasPullback g f).flip
      h (IsLocalRing.closedPoint k)
    refine ⟨r, hr, ?_⟩
    have := isIso_fromSpecResidueField_closedPoint k
    have hι : IsIso ((pullback.fst g f).fiberι (IsLocalRing.closedPoint k)) :=
      (IsPullback.of_hasPullback (pullback.fst g f) ((Spec (.of k)).fromSpecResidueField
        (IsLocalRing.closedPoint k : Spec (.of k)))).isIso_fst_of_isIso
    have h1 : DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property.{u} r
        ((pullback.fst g f).fiberToSpecResidueField (IsLocalRing.closedPoint k) ≫
          (Spec (.of k)).fromSpecResidueField (IsLocalRing.closedPoint k)) :=
      MorphismProperty.RespectsIso.postcomp _ _ _ hrank
    rw [← Scheme.Hom.fiber_fac (pullback.fst g f) (IsLocalRing.closedPoint k)] at h1
    exact (MorphismProperty.cancel_left_of_respectsIso _
      ((pullback.fst g f).fiberι (IsLocalRing.closedPoint k)) (pullback.fst g f)).mp h1
  · intro h y
    obtain ⟨r, hr, hrank⟩ := h (Y.residueField y) (Y.fromSpecResidueField y)
    refine ⟨r, hr, ?_⟩
    have h1 : DCAG.Morphisms.IsFiniteLocallyFreeOfRank.property.{u} r
        ((pullbackSymmetry f (Y.fromSpecResidueField y)).hom ≫
          pullback.fst (Y.fromSpecResidueField y) f) :=
      MorphismProperty.RespectsIso.precomp _ _ _ hrank
    rwa [pullbackSymmetry_hom_comp_fst] at h1

/-- **Stacks 0CC2.** The degrees of the fibres of a finite locally free morphism of degree `d` are
at most `d`. -/
@[stacks 0CC2]
theorem boundsFiberDegrees_of_isFiniteLocallyFreeOfRank {X Y : Scheme.{u}} (f : X ⟶ Y) (d : ℕ)
    [DCAG.Morphisms.IsFiniteLocallyFreeOfRank f d] : BoundsFiberDegrees f (d : ℤ) := fun y ↦
  ⟨d, le_rfl, DCAG.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
    (IsPullback.of_hasPullback f (Y.fromSpecResidueField y))⟩

end AlgebraicGeometry

end
