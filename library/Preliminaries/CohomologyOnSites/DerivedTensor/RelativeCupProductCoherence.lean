/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RelativeCupProductCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.Categories.BifunctorProdMap
public import Preliminaries.CohomologyOnSites.DerivedTensor.RelativeCupProduct
import Preliminaries.Tags.StacksAttribute

/-!
# The relative cup product and composites of adjoint functors

Let `L ⊣ R` be an adjunction with bifunctors on the two categories and a comparison of these along
`L`. Under the adjunction, the relative cup product `R G ⊗ R H ⟶ R(G ⊗ H)` corresponds to the
comparison followed by the counit in both factors. For two functors with such comparisons, the
composite of the comparisons is a comparison along the composite functor.

## Main definitions

* `compComparison`: the comparison along a composite of two functors.

## Main results

* `adjunctionCupProduct_transpose`: the adjoint of the relative cup product.
* `compComparison_app`: the components of the composite comparison.

## References

* [Stacks Project, Tag 0FPL](https://stacks.math.columbia.edu/tag/0FPL)
* [Stacks Project, Tag 0FPM](https://stacks.math.columbia.edu/tag/0FPM)
* [Stacks Project, Tag 0FPN](https://stacks.math.columbia.edu/tag/0FPN)
* [Stacks Project, Tag 0B6C](https://stacks.math.columbia.edu/tag/0B6C)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0DV0](https://stacks.math.columbia.edu/tag/0DV0)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.DerivedTensor.RingedSite
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.RelativeCupProductOnRingedTopoi

universe v₀ v₁ v₂ u₀ u₁ u₂ u

/-! ### Transposition lemmas for the abstract cup product -/

section Transpose

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)

/-- The defining property of `adjunctionCupProduct`: its adjoint transpose is the comparison
followed by the counit in both factors. Tagged `@[reassoc]` so that it can be used as a rewrite
rule in the middle of a composite. -/
@[reassoc]
lemma adjunctionCupProduct_transpose (G H : D) :
    L.map (adjunctionCupProduct adj A B α G H) ≫ adj.counit.app (B.obj (G, H)) =
      α.app (R.obj G, R.obj H) ≫ B.map (adj.counit.app G ×ₘ adj.counit.app H) := by
  have h := (adj.homEquiv (A.obj (R.obj G, R.obj H)) (B.obj (G, H))).symm_apply_apply
    (α.app (R.obj G, R.obj H) ≫ B.map (adj.counit.app G ×ₘ adj.counit.app H))
  rwa [Adjunction.homEquiv_counit] at h

end Transpose

/-! ### Compatibility with composition in the abstract setting -/

section Composition

variable {C₀ : Type u₀} {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₀} C₀] [Category.{v₁} C₁] [Category.{v₂} C₂]
  {Lf : C₁ ⥤ C₀} {Rf : C₀ ⥤ C₁} (adjf : Lf ⊣ Rf)
  {Lg : C₂ ⥤ C₁} {Rg : C₁ ⥤ C₂} (adjg : Lg ⊣ Rg)
  (B₀ : C₀ × C₀ ⥤ C₀) (B₁ : C₁ × C₁ ⥤ C₁) (B₂ : C₂ × C₂ ⥤ C₂)
  (αf : B₁ ⋙ Lf ⟶ Lf.prod Lf ⋙ B₀) (αg : B₂ ⋙ Lg ⟶ Lg.prod Lg ⋙ B₁)

/-- The comparison of the composite `Lg ⋙ Lf` with the two outer bifunctors: `Lf` applied to the
comparison for `Lg`, followed by the comparison for `Lf`.  This is the monoidal structure of a
composite of two monoidal functors. -/
def compComparison : B₂ ⋙ (Lg ⋙ Lf) ⟶ (Lg ⋙ Lf).prod (Lg ⋙ Lf) ⋙ B₀ where
  app P := Lf.map (αg.app P) ≫ αf.app (Lg.obj P.1, Lg.obj P.2)
  naturality P Q h := by
    have h1 := αg.naturality h
    have h2 := αf.naturality (Lg.map h.1 ×ₘ Lg.map h.2)
    dsimp at h1 h2 ⊢
    rw [← Category.assoc, ← Lf.map_comp, h1, Lf.map_comp, Category.assoc, h2,
      ← Category.assoc]

/-- The composite comparison at a pair of objects. -/
lemma compComparison_app (P : C₂ × C₂) :
    (compComparison B₀ B₁ B₂ αf αg).app P =
      Lf.map (αg.app P) ≫ αf.app (Lg.obj P.1, Lg.obj P.2) :=
  rfl

end Composition

end DCAG.Cohomology.RelativeCupProductOnRingedTopoi

end
