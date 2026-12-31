/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Proper/SeparatedDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Proper.UniversallyClosedPullback

/-!
# Images of separated schemes

## Main results

* `AlgebraicGeometry.isSeparated_of_surjective_universallyClosed`: let `X ⟶ Y` be a surjective
  universally closed morphism over `S`. If `X` is separated over `S`, then so is `Y`.
* `AlgebraicGeometry.Scheme.isSeparated_of_surjective_universallyClosed`: the same for separated
  schemes.

## References

* [Stacks Project, Tag 09MQ](https://stacks.math.columbia.edu/tag/09MQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- For a morphism `X ⟶ Y` over `S` the diagonals of `X` and `Y` commute with `X ×_S X ⟶ Y ×_S Y`.
-/
private lemma diagonal_comp_map_self_pullback {S X Y : Scheme.{u}}
    (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y) (h : p = f ≫ q) :
    pullback.diagonal p ≫ pullback.map p p q q f f (𝟙 S)
      ((Category.comp_id p).trans h) ((Category.comp_id p).trans h) =
      f ≫ pullback.diagonal q := by
  apply pullback.hom_ext <;> simp only [pullback.map, Category.assoc,
    pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst, pullback.diagonal_snd]
    <;> simp

/-- For a surjective morphism `X ⟶ Y` over `S`, the diagonal of `Y` is the image of `X` in `Y ×_S
Y`. -/
private lemma range_diagonal_eq_range_diagonal_comp_map_self_pullback
    {S X Y : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S) (f : X ⟶ Y)
    (h : p = f ≫ q) [Surjective f] :
    Set.range (pullback.diagonal q) =
      Set.range (pullback.diagonal p ≫ pullback.map p p q q f f (𝟙 S)
        ((Category.comp_id p).trans h) ((Category.comp_id p).trans h)) := by
  have heq := congrArg (fun k : X ⟶ pullback q q ↦ Set.range (fun x : X ↦ k x))
    (diagonal_comp_map_self_pullback p q f h)
  rw [heq]
  apply Set.Subset.antisymm
  · rintro z ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := Scheme.Hom.surjective f y
    exact ⟨x, by simp⟩
  · rintro z ⟨x, rfl⟩
    exact ⟨f x, by simp⟩

/-- Let `X ⟶ Y` be a surjective universally closed morphism over `S`. If `X` is separated over `S`,
then so is `Y` ([Stacks, Tag 09MQ]). -/
@[stacks 09MQ "separated_over_s", sga "3 V 7.4"]
theorem isSeparated_of_surjective_universallyClosed {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) [Surjective f.left] [UniversallyClosed f.left] [IsSeparated X.hom] :
    IsSeparated Y.hom := by
  have hg : UniversallyClosed
      (pullback.map X.hom X.hom Y.hom Y.hom f.left f.left (𝟙 S)
        ((Category.comp_id X.hom).trans f.w.symm)
        ((Category.comp_id X.hom).trans f.w.symm)) :=
    universallyClosed_map_self_pullback X.hom Y.hom f.left f.w.symm
  have hclosed : IsClosed (Set.range (pullback.diagonal Y.hom)) := by
    rw [range_diagonal_eq_range_diagonal_comp_map_self_pullback X.hom Y.hom f.left f.w.symm]
    simpa using
      (Scheme.Hom.isClosedMap (pullback.diagonal X.hom ≫ _)) Set.univ isClosed_univ
  exact ⟨IsClosedImmersion.of_isPreimmersion _ hclosed⟩

/-- Let `X ⟶ Y` be a surjective universally closed morphism. If `X` is separated, then so is `Y`
([Stacks, Tag 09MQ]). -/
@[stacks 09MQ "separated_scheme", sga "1 V 1.6" "more general", sga "3 V 7.4" "special case"]
theorem Scheme.isSeparated_of_surjective_universallyClosed {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Surjective f] [UniversallyClosed f] [X.IsSeparated] : Y.IsSeparated := by
  let g : (Over.mk (terminal.from X) : Over (⊤_ Scheme)) ⟶ Over.mk (terminal.from Y) :=
    Over.homMk f (terminal.comp_from f)
  have : Surjective g.left := show Surjective f from inferInstance
  have : UniversallyClosed g.left := show UniversallyClosed f from inferInstance
  have : IsSeparated (Over.mk (terminal.from X) : Over (⊤_ Scheme)).hom :=
    show IsSeparated (terminal.from X) from inferInstance
  exact ⟨_root_.AlgebraicGeometry.isSeparated_of_surjective_universallyClosed g⟩

end AlgebraicGeometry
