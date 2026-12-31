/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Proper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties

/-!
# Composites and images of proper morphisms

## Main results

* `AlgebraicGeometry.Space.isFiniteType_comp`, `AlgebraicGeometry.Space.isProper_comp`: composites
  of morphisms of finite type and of proper morphisms.
* `AlgebraicGeometry.Space.universallyClosed_of_isSurjective_comp`,
  `AlgebraicGeometry.Space.isProper_of_isSurjective_comp`: **Stacks 08AJ**, images of universally
  closed morphisms.

## References

* [Stacks Project, Tag 03XG](https://stacks.math.columbia.edu/tag/03XG)
* [Stacks Project, Tag 04XY](https://stacks.math.columbia.edu/tag/04XY)
* [Stacks Project, Tag 08AJ](https://stacks.math.columbia.edu/tag/08AJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03XG**, for morphisms of finite type. A composite of morphisms of finite type is of
finite type. -/
@[stacks 03XG "finite type"]
theorem isFiniteType_comp (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsFiniteType B S hS f) (hg : IsFiniteType B S hS g) :
    IsFiniteType B S hS (f ≫ g) :=
  ⟨isLocallyOfFiniteType_comp B S hS hX hY hZ f g hf.1 hg.1,
    isQuasiCompact_comp B S hS hY hZ f g hf.2 hg.2⟩

/-- **Stacks 04XY.** A composite of proper morphisms is proper. -/
theorem isProper_comp (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsProper B S hS f) (hg : IsProper B S hS g) :
    IsProper B S hS (f ≫ g) :=
  ⟨isSeparated_comp B S hS f g hf.1 hg.1,
    isFiniteType_comp B S hS hX hY hZ f g hf.2.1 hg.2.1,
    universallyClosed_comp B S hS hY hZ f g hf.2.2 hg.2.2⟩

/-- **Stacks 08AJ**, universally closed. Let `f` be surjective. If `f ≫ q` is universally closed,
then `q` is universally closed. -/
@[stacks 08AJ "universally closed image"]
theorem universallyClosed_of_isSurjective_comp
    (f : X ⟶ Y) (q : Y ⟶ T)
    (hfq : UniversallyClosed B S hS (f ≫ q)) (hf : IsSurjective B S hS f) :
    UniversallyClosed B S hS q := by
  intro W hW k
  set r : pullback k (f ≫ q) ⟶ pullback k q :=
    pullback.lift (pullback.fst k (f ≫ q)) (pullback.snd k (f ≫ q) ≫ f)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hrfst : r ≫ pullback.fst k q = pullback.fst k (f ≫ q) := pullback.lift_fst _ _ _
  have hrsnd : r ≫ pullback.snd k q = pullback.snd k (f ≫ q) ≫ f := pullback.lift_snd _ _ _
  have hsquare : IsPullback r (pullback.snd k (f ≫ q)) (pullback.snd k q) f :=
    IsPullback.of_right (by rw [hrfst]; exact IsPullback.of_hasPullback k (f ≫ q)) hrsnd
      (IsPullback.of_hasPullback k q)
  have hsurj : IsSurjective B S hS r := fun w ↦ by
    obtain ⟨x, hx⟩ := hf (pointsMap B S hS _ (pullback.snd k q) w)
    obtain ⟨z, hz, -⟩ := exists_points_of_isPullback B S hS hsquare w x hx.symm
    exact ⟨z, hz⟩
  let _tR := pointTopology B S hS (pullback k (f ≫ q))
  let _tP := pointTopology B S hS (pullback k q)
  let _tW := pointTopology B S hS W
  refine IsClosedMap.of_comp_surjective hsurj (continuous_pointsMap B S hS r) ?_
  rw [← pointsMap_comp, hrfst]
  exact hfq W hW k

/-- **Stacks 08AJ**, proper. Let `f` be surjective and `q` separated and of finite type. If `f ≫ q`
is universally closed, then `q` is proper. -/
@[stacks 08AJ "properness of the image"]
theorem isProper_of_isSurjective_comp
    (f : X ⟶ Y) (q : Y ⟶ T)
    (hfq : UniversallyClosed B S hS (f ≫ q)) (hf : IsSurjective B S hS f)
    (hsep : IsSeparated B S hS q) (hft : IsFiniteType B S hS q) :
    IsProper B S hS q :=
  ⟨hsep, hft, universallyClosed_of_isSurjective_comp B S hS f q hfq hf⟩

end AlgebraicGeometry.Space

end
