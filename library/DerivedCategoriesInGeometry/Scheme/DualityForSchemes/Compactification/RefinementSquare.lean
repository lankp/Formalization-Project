/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Compactification/RefinementSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.PreservesInterior

/-!
# The cartesian square of an interior-preserving morphism of compactifications

A morphism `g : j ⟶ k` of compactifications of `X` over `S`, with underlying morphism `G` of ambient
schemes, gives the commutative square

```
X --j.immersion--> j.space
|𝟙                  |G
X --k.immersion--> k.space
```

## Main results

* `AlgebraicGeometry.CompactificationOf.isPullback_of_preservesInterior`: the square is cartesian
  if `g` preserves the interior.
* `AlgebraicGeometry.CompactificationOf.isProper_homMap`: `G` is proper.

## References

* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.CompactificationOf

variable {S : Scheme.{u}} {X : Over S}

/-- A morphism of compactifications commutes with the open immersions. -/
theorem immersion_comp_homMap {j k : CompactificationOf X} (g : j ⟶ k) :
    j.immersion ≫ Hom.map g = k.immersion := by
  simpa [Hom.map] using congrArg (Over.forget S).map g.hom.w

/-- A morphism of compactifications commutes with the structure morphisms to the base. -/
theorem homMap_comp_toBase {j k : CompactificationOf X} (g : j ⟶ k) :
    Hom.map g ≫ k.toBase = j.toBase := by
  simp [Hom.map, CompactificationOf.toBase]

/-- The morphism of ambient schemes underlying an identity is the identity. -/
@[simp]
theorem homMap_id (j : CompactificationOf X) : Hom.map (𝟙 j) = 𝟙 j.space := rfl

/-- The morphism of ambient schemes underlying a composite is the composite. -/
@[simp]
theorem homMap_comp {j k l : CompactificationOf X} (g : j ⟶ k) (h : k ⟶ l) :
    Hom.map (g ≫ h) = Hom.map g ≫ Hom.map h := rfl

/-- **The morphism of ambient schemes underlying a morphism of compactifications is proper.** -/
theorem isProper_homMap {j k : CompactificationOf X} (g : j ⟶ k) : IsProper (Hom.map g) := by
  have : IsProper (Hom.map g ≫ k.toBase) := by rw [homMap_comp_toBase]; infer_instance
  exact IsProper.of_comp _ k.toBase

/-- **The square of an interior-preserving morphism of compactifications is cartesian.** -/
theorem isPullback_of_preservesInterior {j k : CompactificationOf X} (g : j ⟶ k)
    (hg : PreservesInterior g) :
    IsPullback (𝟙 X.left) j.immersion k.immersion (Hom.map g) := by
  refine IsOpenImmersion.isPullback (𝟙 X.left) j.immersion k.immersion (Hom.map g)
    (by simpa using immersion_comp_homMap g) (TopologicalSpace.Opens.ext ?_)
  simpa [Scheme.Hom.opensRange, PreservesInterior] using hg

end AlgebraicGeometry.CompactificationOf

end
