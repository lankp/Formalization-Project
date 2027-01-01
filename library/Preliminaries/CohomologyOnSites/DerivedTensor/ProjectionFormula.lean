/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/ProjectionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackOfComplexes
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic

/-!
# The projection formula map and base change, for adjoint functors

For a morphism `f` of ringed topoi and objects `E`, `K` of the derived categories there is a
canonical map `Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)`. It is adjoint to

`Lf^*(Rf_*E ⊗^L K) ≅ Lf^*Rf_*E ⊗^L Lf^*K ⟶ E ⊗^L Lf^*K`,

where the second map is the counit `Lf^*Rf_*E ⟶ E` in the first factor. For adjoint functors and
bifunctors this construction is `CategoryTheory.adjunctionTensorMap`. This file shows, for a square
of adjoint functors with bifunctors at its corners, that it is compatible with the base change maps.

## Main definitions

In the namespace `DCAG.AffineProjectionFormula`:

* `squareCompositeIso`: the isomorphism of the two composites around a square of functors, if both
  are isomorphic to a third functor.
* `TensorComparisonCompatible`: the four comparisons `F(M ⊗ N) ⟶ F M ⊗ F N` of the functors of the
  square are compatible with this isomorphism.

## Main results

* `DCAG.AffineProjectionFormula.adjunctionTensorMap_baseChange_square`: the compatibility of the
  projection formula map with the base change maps.

## Implementation notes

The composites `Lf'^* ∘ Lg^*` and `Lg'^* ∘ Lf^*` around a commutative square are isomorphic, not
equal, since both are isomorphic to the derived pullback along the composite. So the theorem has the
hypothesis `TensorComparisonCompatible`. For the derived pullbacks of ringed spaces it holds, and
`DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_derivedBaseChangeMap` is the theorem.

## References

* [Stacks Project, Tag 0B56](https://stacks.math.columbia.edu/tag/0B56)
* [Stacks Project, Tag 0E48](https://stacks.math.columbia.edu/tag/0E48)
* [Stacks Project, Tag 0943](https://stacks.math.columbia.edu/tag/0943)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 07A7](https://stacks.math.columbia.edu/tag/07A7)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.DerivedTensor.RingedSite
open scoped CategoryTheory.Prod

/-! ### Compatibility with base change, over abstract adjunctions

The remark [Stacks, Tag 0E48] is a statement about two adjunctions, two further functors, four
bifunctors and four comparisons; no sheaf, complex or derived category enters its proof.  It is
therefore proved here in that generality and instantiated in
`ProjectionFormulaBaseChange.lean`, which is the same
factorization `DCAG.CategoryTheory.BaseChange` performs for the base change map itself and for
the same reason: `derivedPullback` and `derivedPushforward` are reducible abbreviations over
total derived functors, and rewriting inside a goal mentioning six of them builds a proof term
the kernel cannot check in its budget. -/

namespace DCAG.AffineProjectionFormula

section Square

variable {S : Type*} {T : Type*} {S' : Type*} {T' : Type*}
  [Category S] [Category T] [Category S'] [Category T']
  {Lf : S ⥤ T} {Rf : T ⥤ S} {Lf' : S' ⥤ T'} {Rf' : T' ⥤ S'}
  {Lg : S ⥤ S'} {Lg' : T ⥤ T'} {Lc : S ⥤ T'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)

/-- The comparison `Lg ⋙ Lf' ≅ Lf ⋙ Lg'` of the two composites around a square both of which are
identified with one functor `Lc`.  This is the morphism underlying
`DCAG.CategoryTheory.BaseChange.pullbackComparison`, kept as an isomorphism because the
compatibility below uses its inverse as well. -/
def squareCompositeIso : Lg ⋙ Lf' ≅ Lf ⋙ Lg' := eg ≪≫ ef.symm

/-- The components of `squareCompositeIso eg ef`. -/
lemma squareCompositeIso_hom_app (X : S) :
    (squareCompositeIso eg ef).hom.app X = eg.hom.app X ≫ ef.inv.app X := rfl

/-- The components of the inverse of `squareCompositeIso eg ef`. -/
lemma squareCompositeIso_inv_app (X : S) :
    (squareCompositeIso eg ef).inv.app X = ef.hom.app X ≫ eg.inv.app X := rfl

/-- The adjunct of the base change map, in the form "apply `Lf'`, then the counit": it is the
comparison of the two composites around the square followed by `Lg'` of the counit of `Lf ⊣ Rf`.
This is `DCAG.CategoryTheory.BaseChange.homEquiv_symm_map` written without
`Adjunction.homEquiv`. -/
@[reassoc]
lemma map_baseChangeMap_comp_counit (W : T) :
    Lf'.map (DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef W) ≫
        adjf'.counit.app (Lg'.obj W) =
      (squareCompositeIso eg ef).hom.app (Rf.obj W) ≫ Lg'.map (adjf.counit.app W) := by
  have h := DCAG.CategoryTheory.BaseChange.homEquiv_symm_map adjf adjf' eg ef W
  rw [Adjunction.homEquiv_counit] at h
  rw [h, squareCompositeIso_hom_app, Category.assoc]

/-- Naturality of a tensor comparison `α` in its first variable, with the second fixed. -/
private theorem map_comp_tensorComparison_app_prod_id {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {A : C × C ⥤ C} {B : D × D ⥤ D} (α : A ⋙ L ⟶ L.prod L ⋙ B) {M M' : C}
    (g : M ⟶ M') (N : C) :
    L.map (A.map (g ×ₘ 𝟙 N)) ≫ α.app (M', N) =
      α.app (M, N) ≫ B.map (L.map g ×ₘ 𝟙 (L.obj N)) := by
  simpa using α.naturality (g ×ₘ 𝟙 N)

variable (A : S × S ⥤ S) (A' : S' × S' ⥤ S') (B : T × T ⥤ T) (B' : T' × T' ⥤ T')
  (αf : A ⋙ Lf ⟶ Lf.prod Lf ⋙ B) (αf' : A' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ B')
  (αg : A ⋙ Lg ⟶ Lg.prod Lg ⋙ A') (αg' : B ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ B')

/-- **The compatibility of four tensor comparisons around a square.**  Each of the four functors
of the square carries a comparison of the bifunctor downstairs with the bifunctor upstairs, and
the two composites around the square are identified by `squareCompositeIso`.  This says that
going down then across and going across then down give the same comparison at the pair `(M, N)`,
after transport along that identification.

It is the hypothesis of `adjunctionTensorMap_baseChange_square`. -/
def TensorComparisonCompatible (M N : S) : Prop :=
  Lf'.map (αg.app (M, N)) ≫
      αf'.app (Lg.obj M, Lg.obj N) ≫
        B'.map ((squareCompositeIso eg ef).hom.app M ×ₘ (squareCompositeIso eg ef).hom.app N) =
    (squareCompositeIso eg ef).hom.app (A.obj (M, N)) ≫
      Lg'.map (αf.app (M, N)) ≫ αg'.app (Lf.obj M, Lf.obj N)

/-- **The projection formula map is compatible with base change, for adjoint functors**
([Stacks, Tag 0E48]). For a square of categories in which the two horizontal functors `Lf`, `Lf'`
have right adjoints and the two composites around the square are identified with one functor, and
for bifunctors on the four corners with a comparison along each of the four functors, the canonical
map `adjunctionTensorMap` of the vertical adjunctions is compatible with the base change map
`DCAG.CategoryTheory.BaseChange.map`: the hexagon below commutes.

The only input is `TensorComparisonCompatible`; everything else is the adjunction calculus.
Concretely: both composites are maps into `Rf'`-of-something, so it is enough to compare their
adjuncts under `Lf' ⊣ Rf'`.  Those adjuncts are computed by
`map_adjunctionTensorMap_comp_counit` and `map_baseChangeMap_comp_counit`, after which the left
one is the comparison along `Lg` then along `Lf'` with the counit of `Lf ⊣ Rf` in the first
factor, and the right one is the comparison along `Lf` then along `Lg'` with the same counit in
the same factor; the compatibility identifies them. -/
@[stacks 0E48 "for adjoint functors"]
theorem adjunctionTensorMap_baseChange_square (E : T) (K : S)
    (hsq : TensorComparisonCompatible eg ef A A' B B' αf αf' αg αg' (Rf.obj E) K) :
    αg.app (Rf.obj E, K) ≫
        A'.map (DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef E ×ₘ 𝟙 (Lg.obj K)) ≫
          adjunctionTensorMap adjf' A' B' αf' (Lg'.obj E) (Lg.obj K) =
      Lg.map (adjunctionTensorMap adjf A B αf E K) ≫
        DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef (B.obj (E, Lf.obj K)) ≫
          Rf'.map (αg'.app (E, Lf.obj K) ≫
            B'.map (𝟙 (Lg'.obj E) ×ₘ (squareCompositeIso eg ef).inv.app K)) := by
  rw [TensorComparisonCompatible] at hsq
  have h1 := map_comp_tensorComparison_app_prod_id αf'
    (DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef E) (Lg.obj K)
  have h2 : Lf'.map (Lg.map (adjunctionTensorMap adjf A B αf E K)) ≫
      (squareCompositeIso eg ef).hom.app (Rf.obj (B.obj (E, Lf.obj K))) =
      (squareCompositeIso eg ef).hom.app (A.obj (Rf.obj E, K)) ≫
        Lg'.map (Lf.map (adjunctionTensorMap adjf A B αf E K)) := by
    have h := (squareCompositeIso eg ef).hom.naturality
      (adjunctionTensorMap adjf A B αf E K)
    simpa using h
  have h3 := map_comp_tensorComparison_app_prod_id αg' (adjf.counit.app E) (Lf.obj K)
  refine (adjf'.homEquiv _ _).symm.injective ?_
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    map_adjunctionTensorMap_comp_counit,
    Adjunction.counit_naturality, Adjunction.counit_naturality_assoc,
    map_baseChangeMap_comp_counit_assoc]
  conv_lhs => rw [reassoc_of% h1, ← Functor.map_comp, prod_comp, Category.comp_id,
    map_baseChangeMap_comp_counit]
  conv_rhs => rw [reassoc_of% h2, ← Functor.map_comp_assoc,
    map_adjunctionTensorMap_comp_counit, Functor.map_comp, Category.assoc,
    reassoc_of% h3, ← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp,
    ← reassoc_of% hsq, ← Functor.map_comp, prod_comp, Iso.hom_inv_id_app]
  rfl

end Square

end DCAG.AffineProjectionFormula

open DCAG.Sheaves.DerivedPullback
end
