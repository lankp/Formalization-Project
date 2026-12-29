/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/PullbackTensorAlongASiteMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackAlongRingedTopoi
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorTotalNaturality
public import Preliminaries.ModulesOnSites.RingedToposModulesPullbackTopos

/-! # Pullback and the total tensor complex, for a site-presented morphism of ringed topoi

Let `f : (Sh(C), O) ⟶ (Sh(D), O')` be a morphism of ringed topoi presented by a functor `f.u`
of the underlying sites which is a morphism of sites, and let `K`, `L` be cochain complexes of
`O'`-modules. For the pullback `f^*` of sheaves of modules attached to that presentation there
is a comparison

`f^*Tot(K ⊗_{O'} L) ≅ Tot(f^*K ⊗_O f^*L)`,

natural in `K` and in `L`, whose component on the summand of bidegree `(p, q)` is the
comparison `f^*(K^p ⊗_{O'} L^q) ≅ f^*K^p ⊗_O f^*L^q` of **Stacks 03EL**.

## Implementation notes

Stacks 03EL, and with it the comparison of total tensor complexes, is proved for the pullback
of sheaves of modules built from the adjoint-pair presentation of the geometric morphism, while
the derived pullback of Stacks 06YY is built from the presentation by a functor of the
underlying sites. The two pullbacks agree by
`AlgebraicGeometry.RingedSite.Hom.pullbackModulesToposIso`, by uniqueness of left adjoints, and
everything here is the transport of the comparison along that identification: degreewise by
`CategoryTheory.NatTrans.mapHomologicalComplex` and then in each tensor factor by
`mapBifunctorMapIso`. The morphism-of-sites hypothesis is what the passage from a
site-presented morphism of ringed topoi to a morphism of ringed sites consumes; it is the same
hypothesis the derived pullback of Stacks 06YY carries.

The algebra of the total tensor product of a pair of morphisms is read off the uncurried
bifunctor on cochain complexes: `uncurry_map₂CochainComplex_map` identifies
`HomologicalComplex.mapBifunctorMap` with its action on a pair, so composition and identities
are `CategoryTheory.Functor.map_comp` and `map_id` rather than summandwise calculations.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules

namespace DCAG.Sheaves.DerivedPullback

/-! ## Composing two naturality squares -/

section Squares

universe v₀ u₀

variable {Z : Type u₀} [Category.{v₀} Z]

/-- Two commuting squares with a common middle column compose to a commuting square for the
composite of the two isomorphisms. -/
lemma trans_naturality {A A' B B' D D' : Z} {u : A ⟶ A'} {v : B ⟶ B'} {w : D ⟶ D'}
    {e : A ≅ B} {e' : A' ≅ B'} {i : B ≅ D} {i' : B' ≅ D'}
    (he : u ≫ e'.hom = e.hom ≫ v) (hi : v ≫ i'.hom = i.hom ≫ w) :
    u ≫ (e' ≪≫ i').hom = (e ≪≫ i).hom ≫ w := by
  conv_lhs => rw [Iso.trans_hom, ← Category.assoc, he, Category.assoc, hi]
  rw [Iso.trans_hom, Category.assoc]

end Squares

end DCAG.Sheaves.DerivedPullback

end
