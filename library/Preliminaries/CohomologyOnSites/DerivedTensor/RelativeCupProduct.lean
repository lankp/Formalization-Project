/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RelativeCupProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
import Preliminaries.Tags.StacksAttribute

/-!
# The relative cup product, for adjoint functors

For a morphism `f` of ringed topoi and objects `K`, `L` of the derived category there is a canonical
map `Rf_*K ⊗^L Rf_*L ⟶ Rf_*(K ⊗^L L)`, the *relative cup product*. It is adjoint to

`Lf^*(Rf_*K ⊗^L Rf_*L) ≅ Lf^*Rf_*K ⊗^L Lf^*Rf_*L ⟶ K ⊗^L L`,

where the second map is the counit `Lf^*Rf_* ⟶ id` in both factors. This file has the construction
for an adjunction `L ⊣ R`, bifunctors on the two categories and a comparison of these along `L`. The
comparison need not be invertible.

## Main definitions

In the namespace `DCAG.Cohomology.RelativeCupProductOnRingedTopoi`:

* `adjunctionCupProduct`: the construction.

## Main results

* `adjunctionCupProduct_natural`: the map is natural in the two objects.

## References

* [Stacks Project, Tag 0B6C](https://stacks.math.columbia.edu/tag/0B6C)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.DerivedTensor.RingedSite
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.RelativeCupProductOnRingedTopoi

universe u

/-! ### The construction for an abstract adjunction -/

section Abstract

variable {C : Type*} {D : Type*} [Category C] [Category D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)

/-- The canonical map `A(R G, R H) ⟶ R (B(G, H))`: the adjoint transpose of the comparison
followed by the counit in both factors. -/
def adjunctionCupProduct (G H : D) :
    A.obj (R.obj G, R.obj H) ⟶ R.obj (B.obj (G, H)) :=
  adj.homEquiv _ _
    (α.app (R.obj G, R.obj H) ≫ B.map (adj.counit.app G ×ₘ adj.counit.app H))

/-- The canonical map is natural in both arguments. -/
lemma adjunctionCupProduct_natural {G G' H H' : D} (g : G ⟶ G') (k : H ⟶ H') :
    A.map (R.map g ×ₘ R.map k) ≫ adjunctionCupProduct adj A B α G' H' =
      adjunctionCupProduct adj A B α G H ≫ R.map (B.map (g ×ₘ k)) := by
  apply (adj.homEquiv _ _).symm.injective
  unfold adjunctionCupProduct
  rw [Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_right_symm]
  simp only [Functor.comp_obj, Functor.prod_obj, Equiv.symm_apply_apply]
  have ha := α.naturality (R.map g ×ₘ R.map k)
  change L.map (A.map (R.map g ×ₘ R.map k)) ≫ α.app (R.obj G', R.obj H') =
    α.app (R.obj G, R.obj H) ≫ B.map (L.map (R.map g) ×ₘ L.map (R.map k)) at ha
  rw [← Category.assoc, ha, Category.assoc, ← Functor.map_comp,
    Category.assoc, ← Functor.map_comp]
  congr 2
  exact Prod.ext (adj.counit.naturality g) (adj.counit.naturality k)

end Abstract

end DCAG.Cohomology.RelativeCupProductOnRingedTopoi

end
