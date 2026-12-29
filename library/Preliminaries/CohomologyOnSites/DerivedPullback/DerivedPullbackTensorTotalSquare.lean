/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorTotalSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorComparison

/-! # Derived pullback against the comparison with the ordinary total tensor complex

Let `f : (Sh(C), O) ⟶ (Sh(D), O')` be a morphism of ringed topoi and let `K` and `M` be cochain
complexes of `O'`-modules. **Stacks 0FPH** asserts that the square whose two paths from
`Lf^*(K ⊗^L_{O'} M)` to `Tot(f^*K ⊗_O f^*M)` are

* `Lf^*(K ⊗^L_{O'} M) ⟶ Lf^*Tot(K ⊗_{O'} M) ⟶ f^*Tot(K ⊗_{O'} M) ⟶ Tot(f^*K ⊗_O f^*M)` and
* `Lf^*(K ⊗^L_{O'} M) ⟶ Lf^*K ⊗^L_O Lf^*M ⟶ f^*K ⊗^L_O f^*M ⟶ Tot(f^*K ⊗_O f^*M)`

commutes. The horizontal maps are the canonical map from a derived tensor product to the
ordinary total tensor complex (**Stacks 06YU**), the left-hand vertical map is the comparison
of **Stacks 07A4** followed by the derived-to-degreewise pullback comparison of **Stacks 06YY**
in each tensor factor, and the right-hand vertical map is that same comparison followed by the
identification of total tensor complexes of **Stacks 03EL**.

## Implementation notes

The proof is the source's. Choosing K-flat resolutions with flat terms `P ⟶ K` and `N ⟶ M`
(**Stacks 06YS**), every arrow of the square is natural in the pair of complexes, and the arrow
`Lf^*(P ⊗^L_{O'} N) ⟶ Lf^*(K ⊗^L_{O'} M)` induced by the resolutions is invertible because `Q`
inverts quasi-isomorphisms; so it suffices to prove the square at `(P, N)`. There both paths
are identified with the two halves of the five-step chain of Stacks 07A4: the left path is its
first half followed by the comparison of total tensor complexes, and the right path is its
second half followed by the same comparison, the canonical map to the ordinary total tensor
complex being the two-sided K-flat comparison on both sides — on the target because `f^*P` and
`f^*N` are again K-flat by **Stacks 0G7E**. The square at `(P, N)` is therefore the statement
that the comparison of Stacks 07A4 at a pair of models is that chain, which is
`derivedPullbackTensorIso_hom_app_model`.

That lemma is where the descent of Stacks 07A4 along the localization of pairs of models is
read backwards: `Localization.liftNatTrans_app` evaluates the descended transformation on the
image of a pair of models, and naturality transports the value from there to the pair of
objects of `D(O')` the models represent.

`tensorComplexMap`, `pullbackTensorComplexIso` and `derivedPullbackTensorComparison` restate
three maps that already exist with their sources and targets written in terms of the total
tensor complex functor and of the derived tensor bifunctor applied to its arguments. This is
not decoration: the objects of the square are reached by the existing results under several
interchangeable spellings, and a composite whose two adjacent arrows use different ones, while
well typed, has no single syntactic object at the junction for a rewrite to match on.

The morphism-of-sites hypothesis `hmos`, the left-derived-functor instance and the collapsed
universes are those of Stacks 07A4 in this development. What `hmos` is — this development's
encoding of "`f` is a morphism of ringed topoi", not a hypothesis beyond the source's — is
spelled out in the docstring of `derivedPullback_toTensor_square`; for the collapsed universes
see the implementation notes of the module
`Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorComparison`.
The left-derived-functor instance and the six tensor-side instance arguments are discharged in
`DerivedPullbackTensorTotalSquareUnconditional.lean`, which carries the tag.

## References

* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.Sheaves.DerivedPullback.KFlatPullback

namespace DCAG.Sheaves.DerivedPullback

universe u

/-! ## Diagram bookkeeping -/

section Bookkeeping

universe v₀ u₀ v₁ u₁

variable {Z : Type u₀} [Category.{v₀} Z]

/-- An isomorphism transported along isomorphisms of its source and target is undone by the
isomorphism of the target. -/
lemma transportedIso_hom_comp {A B A' B' : Z} (eA : A ≅ A') (eB : B ≅ B') (g : A' ≅ B') :
    (eA ≪≫ g ≪≫ eB.symm).hom ≫ eB.hom = eA.hom ≫ g.hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end Bookkeeping

end DCAG.Sheaves.DerivedPullback

end
