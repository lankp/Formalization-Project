/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/DerivedPullbackTensorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.PullbackTensorAlongASiteMorphism
public import Preliminaries.ModulesOnSites.FlatTensorProduct
public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackCyclesInput
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackPreservesFlatness
public import Preliminaries.CohomologyOfSheaves.KFlat.TensorProduct

/-! # Derived pullback and the derived tensor product on a ringed topos

Let `f : (Sh(C), O) ⟶ (Sh(D), O')` be a morphism of ringed topoi. **Stacks 07A4** asserts a
canonical bifunctorial isomorphism

`Lf^*(K ⊗^L_{O'} L) ≅ Lf^*K ⊗^L_O Lf^*L`

for `K, L ∈ D(O')`. The source proves it by replacing `K` and `L` by K-flat complexes with flat
terms, where both sides are computed by total tensor complexes, and exhibiting the isomorphism
`f^*Tot(K ⊗_{O'} L) ≅ Tot(f^*K ⊗_O f^*L)` whose constituents are the comparisons
`f^*(K^p ⊗_{O'} L^q) ≅ f^*K^p ⊗_O f^*L^q` of **Stacks 03EL**.

Reading the composite at a pair of K-flat complexes with flat terms left to right:

1. `K ⊗^L L` is `Q Tot(K ⊗ L)`, by the K-flat comparison of **Stacks 06YU**;
2. `Lf^*` of that is `Q(f^*Tot(K ⊗ L))`, because `Tot(K ⊗ L)` is again K-flat with flat terms by
   **Stacks 079R** and **Stacks 0G6Q**, and such a complex computes `Lf^*` by **Stacks 06YY**;
3. `f^*Tot(K ⊗ L)` is `Tot(f^*K ⊗ f^*L)`, degreewise by **Stacks 03EL**;
4. `Tot(f^*K ⊗ f^*L)` is `f^*K ⊗^L f^*L`, because `f^*K` and `f^*L` are K-flat by
   **Stacks 0G7E**;
5. `f^*K` and `f^*L` are `Lf^*K` and `Lf^*L`, by the same computation as step 2.

The passage from K-flat representatives to arbitrary objects of `D(O')` is the descent along a
localization: the K-flat complexes with flat terms already localize to `D(O')`, so pairs of them
localize to pairs of objects of `D(O')`, and the value of the composite at a pair of models,
being natural in homotopy classes of maps between models, extends uniquely.

## Implementation notes

*The morphism-of-sites hypothesis.* `AlgebraicGeometry.RingedToposSiteHom` asks only that the
underlying functor `f.u` be *continuous*; left exactness of `f^{-1}` is not a field of it, and
the inverse image along a merely continuous functor need not be exact, so such an `f` need not
present a morphism of topoi at all. A morphism of ringed topoi in the source's sense has that
exactness, and `f.u.IsMorphismOfSites Y.J X.J` is exactly what supplies it. So `hmos` is not a
weakening of Stacks 07A4: it is what makes the Lean object a morphism of ringed topoi, which is
what the tag assumes, and it is the hypothesis carried by every statement of this chain —
Stacks 05VD, 0G6R, 0G7E and 06YY. It is additionally what the passage from a site-presented
morphism of ringed topoi to a morphism of ringed sites consumes, which is how the comparison of
Stacks 03EL becomes available to the site-presented pullback at all.

*The left-derived-functor instance.* `Lf^*` cannot be written down without
`(pullbackOnHomotopy f).HasLeftDerivedFunctor`, so it is an instance argument. It is not a
residual hypothesis: it is a `Prop` class, it is discharged for every morphism of ringed topoi
by `DCAG.Cohomology.DerivedPullbackOnRingedTopoi.hasLeftDerivedFunctor_pullbackOnHomotopy`,
and by proof irrelevance `derivedPullback f` is the same functor whichever witness is supplied.
The same applies to the two `PullbackPreservesIsFlat` and `PullbackPreservesShortExact` inputs
of Stacks 0G7E and to the `CyclesIsFlat` input: all three are theorems of the tree
(`AlgebraicGeometry.RingedToposSiteHom.pullbackPreservesIsFlat`,
`AlgebraicGeometry.RingedToposSiteHom.pullbackPreservesShortExact` and
`DCAG.Sheaves.DerivedPullback.KFlatPullback.cyclesIsFlat`) and are supplied here rather than
carried.

*The universe narrowing, inherited.* Both ringed topoi are taken at `RingedTopos.{u, u, u}`: the
object, morphism and section universes agree, and the site is small. This is **not** chosen
here. The derived tensor product of Stacks 06YU is available only at those universes, a
narrowing `DCAG.DerivedTensor.RingedSite.exists_derivedTensorProduct` records as coming down
from `DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution` and ultimately from
`DCAG.PresheafOfModules.FlatFreeYoneda.isFlat_freeYoneda`, which pins the ring universe to the
site's hom universe; the same pin is carried by Stacks 0G7E and by Stacks 06YY in this tree. The
derived category's own hom universe stays independent.

*Uncurrying.* The isomorphism is stated between the two uncurried bifunctors on
`D(O') × D(O')`, so that naturality in both variables is part of its type rather than two
separate clauses, and so that the descent is a single application of
`CategoryTheory.Localization.liftNatIso` along one localization functor.

## References

* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
* [Stacks Project, Tag 079R](https://stacks.math.columbia.edu/tag/079R)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.Sheaves.DerivedPullback.KFlatPullback

namespace DCAG.Sheaves.DerivedPullback

universe u

/-! ## Two pieces of naturality bookkeeping -/

section Bookkeeping

universe v₀ u₀ v₁ u₁

variable {Z : Type u₀} [Category.{v₀} Z]

/-- Two isomorphisms onto a common target give a naturality square for the induced isomorphism
of their sources. -/
lemma isoOverCommonTarget_naturality {A B D A' B' D' : Z} {u : A ⟶ A'} {v : B ⟶ B'}
    {w : D ⟶ D'} {e : A ≅ D} {e' : A' ≅ D'} {i : B ≅ D} {i' : B' ≅ D'}
    (he : u ≫ e'.hom = e.hom ≫ w) (hi : v ≫ i'.hom = i.hom ≫ w) :
    u ≫ (e' ≪≫ i'.symm).hom = (e ≪≫ i.symm).hom ≫ v := by
  apply (cancel_mono i'.hom).1
  calc
    (u ≫ (e' ≪≫ i'.symm).hom) ≫ i'.hom = u ≫ e'.hom := by
      simp [Iso.trans_hom, Category.assoc]
    _ = e.hom ≫ w := he
    _ = ((e ≪≫ i.symm).hom ≫ v) ≫ i'.hom := by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [hi]
      simp

/-- Transporting a pointwise isomorphism of two functors along isomorphisms of the objects
preserves naturality. -/
lemma transportedIso_naturality {W : Type u₁} [Category.{v₁} W] (F G : Z ⥤ W)
    {A B A' B' : Z} (eA : A ≅ A') (eB : B ≅ B')
    (α : F.obj A' ≅ G.obj A') (β : F.obj B' ≅ G.obj B')
    (g : A ⟶ B) (g' : A' ⟶ B') (hg : g ≫ eB.hom = eA.hom ≫ g')
    (hg' : F.map g' ≫ β.hom = α.hom ≫ G.map g') :
    F.map g ≫ (F.mapIso eB ≪≫ β ≪≫ (G.mapIso eB).symm).hom =
      (F.mapIso eA ≪≫ α ≪≫ (G.mapIso eA).symm).hom ≫ G.map g := by
  have hgi : eA.inv ≫ g = g' ≫ eB.inv := by
    apply (cancel_mono eB.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hg, Iso.inv_hom_id_assoc]
  dsimp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_inv]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, hg, F.map_comp_assoc, reassoc_of% hg', ← G.map_comp, ← G.map_comp, hgi]

end Bookkeeping

end DCAG.Sheaves.DerivedPullback

end
