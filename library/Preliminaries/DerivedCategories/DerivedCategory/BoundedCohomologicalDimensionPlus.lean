/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedCohomologicalDimensionPlus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# Functors of bounded cohomological dimension

Let `G : D⁺(C) ⥤ D(D)` be a triangulated functor and `B` a property of objects of `C` such that `G`
carries `M[-q]` into `D^{≤ q + d}` for all `q` and all `M` in `B`. Then `G` carries an object of
`D^{[a, b]}` with cohomology in `B` into `D^{≤ b + d}`.

## Main results

* `DCAG.BoundedCohomologicalDimension.isLE_map_obj_of_cohomology_mem`: this statement.

## References

* [Stacks Project, Tag 0D6T](https://stacks.math.columbia.edu/tag/0D6T)
* [Stacks Project, Tag 0D6R](https://stacks.math.columbia.edu/tag/0D6R)
* [Stacks Project, Tag 07K7](https://stacks.math.columbia.edu/tag/07K7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.BoundedCohomologicalDimension

/-- Let `G : D⁺(C) ⥤ D(D)` be a triangulated functor with `G(M[-q])` in `D^{≤ q + d}` for all `q`
and all `M` in `B`. Then `G(K)` is in `D^{≤ a + n + d}` for every `K` with cohomology in the
degrees `[a, a + n]` and in `B`. -/
theorem isLE_map_obj_of_cohomology_mem
    {C D : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    [Category D] [Abelian D] [HasDerivedCategory D]
    (G : DerivedCategory.Plus C ⥤ DerivedCategory D) [G.CommShift ℤ] [G.IsTriangulated]
    (B : ObjectProperty C) (d : ℤ)
    (hSingle : ∀ (q : ℤ) (M : C), B M →
      (G.obj ((DerivedCategory.Plus.singleFunctor C q).obj M)).IsLE (q + d))
    (a : ℤ) (n : ℕ) (K : DerivedCategory.Plus C) (hGE : K.IsGE a) (hLE : K.IsLE (a + n))
    (hmem : ∀ q : ℤ, a ≤ q → q ≤ a + n → B ((DerivedCategory.Plus.homologyFunctor C q).obj K)) :
    (G.obj K).IsLE (a + n + d) := by
  let t := DerivedCategory.TStructure.t (C := D)
  let P : ObjectProperty (DerivedCategory.Plus C) := fun X ↦ t.IsLE (G.obj X) (a + n + d)
  have : P.IsClosedUnderIsomorphisms := ⟨fun e (h : t.IsLE _ _) ↦ t.isLE_of_iso (G.mapIso e) _⟩
  have : P.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦
    t.isLE₂ (G.mapTriangle.obj T) (G.map_distinguished T hT) _ h₁ h₃
  refine DerivedCategory.Plus.TStructure.t.prop_of_prop_truncGELT P a n K hGE hLE fun q hq hq' ↦
    P.prop_of_iso ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q).app K).symm
      ?_
  have : t.IsLE (G.obj ((DerivedCategory.Plus.homologyFunctor C q ⋙
      DerivedCategory.Plus.singleFunctor C q).obj K)) (q + d) := hSingle q _ (hmem q hq hq')
  exact t.isLE_of_le _ (q + d) _ (by lia)

end DCAG.BoundedCohomologicalDimension
