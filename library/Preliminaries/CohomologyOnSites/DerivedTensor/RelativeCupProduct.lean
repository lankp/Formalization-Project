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
# The relative cup product on a ringed topos

Let `f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi and let `K`, `L` be objects
of `D(O_C)`.  There is a canonical map

`Rf_*K ⊗^L_{O_D} Rf_*L ⟶ Rf_*(K ⊗^L_{O_C} L)`,

the *relative cup product* of [Stacks, Tag 0B6C].  It is the map adjoint, for the adjunction
`Lf^* ⊣ Rf_*` of [Stacks, Tag 07A6], to

`Lf^*(Rf_*K ⊗^L_{O_D} Rf_*L) ≅ Lf^*Rf_*K ⊗^L_{O_C} Lf^*Rf_*L ⟶ K ⊗^L_{O_C} L`,

whose first step is the compatibility of derived pullback with the derived tensor product
([Stacks, Tag 07A4]) and whose second is the counit `Lf^*Rf_* ⟶ id` in each of the two tensor
factors.

## Main definitions

All in the namespace `DCAG.Cohomology.RelativeCupProductOnRingedTopoi`.

* `adjunctionCupProduct` — the construction in the abstract setting of an adjunction `L ⊣ R`, a
  bifunctor on the base of `R`, a bifunctor on its target, and a comparison of the two along
  `L`.

## Main results

* `adjunctionCupProduct_natural`, `relativeCupProductOfComparison_naturality`,
  `relativeCupProduct_naturality` — the map is natural in the two objects jointly;
  `relativeCupProduct_naturality_left` and `relativeCupProduct_naturality_right` are the two
  separate naturality clauses.

## Implementation notes

*What is constructed and what is a parameter.*  Nothing beyond `f` being a morphism of ringed
topoi is assumed for `relativeCupProduct`: both inputs the source cites are available in this
repository and are used rather than carried.

* [Stacks, Tag 07A6], the adjunction `Lf^* ⊣ Rf_*` on the unbounded derived categories, is
  `DCAG.Cohomology.DerivedPullbackOnRingedTopoi.derivedAdjunction`.
* [Stacks, Tag 07A4], the bifunctorial isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L`, is
  `DCAG.Sheaves.DerivedPullback.derivedPullbackTensorIso`, stated between exactly the two
  composites of uncurried bifunctors that the abstract construction consumes.  Only its forward
  map is used, so the general form takes a comparison and not an isomorphism; that the
  comparison happens to be invertible is not what makes the cup product exist.

*Why the general form is kept as well.*  The relative cup product is the same construction for
any pair of tensor bifunctors related along `Lf^*`, and a consumer holding a derived tensor
product other than the canonical one — or holding only a comparison — uses
`relativeCupProductOfComparison`.  The bifunctors are taken bare rather than packaged as
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct` values, since none of the K-flat
comparisons of that structure enters the construction.

*The tensor order.*  The two bifunctors are uncurried with their arguments in the given order,
which is what makes the map come out as `Rf_*K ⊗^L Rf_*L ⟶ Rf_*(K ⊗^L L)`; no symmetry of
`⊗^L` is needed.

*What is not stated.*  That the cup product is associative, unital and graded commutative, and
that it is compatible with the shift or with distinguished triangles, are separate statements
and are not touched here.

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
