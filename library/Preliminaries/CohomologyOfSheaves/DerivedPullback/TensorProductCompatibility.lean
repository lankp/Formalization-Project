/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/TensorProductCompatibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackFromTheStalkCriterion
public import Preliminaries.CohomologyOfSheaves.KFlat.TensorProduct
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.MoreOnAlgebra.TotalComplexTransport
import Preliminaries.Tags.StacksAttribute

/-!
# Derived pullback and the derived tensor product on a ringed space

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces.  Stacks 079U asserts a
canonical bifunctorial isomorphism

`Lf^*(K ⊗^L_{𝒪_Y} L) ≅ Lf^*K ⊗^L_{𝒪_X} Lf^*L`

for `K, L ∈ D(𝒪_Y)`.  The source proves it by reducing to K-flat `K` and `L`, where both
sides are total tensor complexes, and then exhibiting the isomorphism

`Tot(f^*K ⊗_{𝒪_X} f^*L) ⟶ f^*Tot(K ⊗_{𝒪_Y} L)`

"whose constituents are the isomorphisms `f^*K^p ⊗_{𝒪_X} f^*L^q ⟶ f^*(K^p ⊗_{𝒪_Y} L^q)` of
Modules, Lemma 01CD".  This file supplies that reduction: the K-flatness statements it needs,
unconditionally, and the passage from the degreewise comparison of Stacks 01CD to the
comparison of total complexes.

## Main results

* `DCAG.Cohomology.DerivedPullbackTensor.kFlat_tensorComplex`: **Stacks 079R at a ringed space**,
  in the
  `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat` spelling — `Tot(K ⊗_{𝒪_Y} L)` is
    K-flat when `K` and `L` are.
* `DCAG.Cohomology.DerivedPullbackTensor.modulePullback_preservesAntidiagonalCoproducts`: `f^*`
  preserves exactly the
  coproducts occurring in a total complex over `ℤ`.
* `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIso`: **the isomorphism the source
  names**,
  `f^*Tot(K ⊗_{𝒪_Y} L) ≅ Tot(f^*K ⊗_{𝒪_X} f^*L)`, built from an arbitrary degreewise
  comparison of the two tensor bifunctors along `f^*`, and
  `DCAG.Cohomology.DerivedPullbackTensor.pullbackTensorComplexIsoOfIsIso`, the same with that
    comparison supplied by
  the tree's own Stacks 01CD morphism.

## Implementation notes

*Everything here is unconditional, and nothing here carries the `079U` attribute.*  No
statement in the last two sections carries invertibility of the components of
`DCAG.RingedSpace.comparisonNatTrans` — Stacks 01CD, not a hypothesis of Stacks 079U — as a
hypothesis: `DCAG.RingedSpace.comparisonNatTrans_app_isIso` is an instance, so instance search
supplies it.  What is still missing for the `079U`
attribute is the *shape* of the source statement, not a hypothesis: Stacks 079U is an
isomorphism of *bifunctors on the derived categories*, and what is built here is its value on
K-flat representatives.  The descent to arbitrary objects of `D(𝒪_Y)` — and with it the
naturality of that value in homotopy classes of maps between K-flat complexes — is not here.

*The degreewise comparison is also available as an argument, not only as the tree's term.*
This follows the tree's own precedent at
`AlgebraicGeometry.SheafOfModules.stalkTotalComplexIso`, which leaves its comparison `ε` as
an argument.  Here the reason is weaker than it was there: the total tensor complex
`DCAG.SheafOfModules.Tensor.tensorComplex` is built from the *curried*
  `DCAG.SheafOfModules.Tensor.sheafTensor`, while
`DCAG.RingedSpace.comparisonNatTrans` is stated over the *uncurried*
`Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor _)`, so both APIs use the
same canonical tensor product.  So no bridge isomorphism is needed and
`pullbackTensorComplexIsoOfIsIso` supplies `ε` directly; the general form is kept because it is
the one a different model of `f^*` would use.

*Do not mix the two tensor spellings inside one tactic proof.*  With a pair `(A, B)`
whose components are typed as `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y` and a
  bifunctor expecting
`SheafOfModules (DCAG.RingedSpace.structureRingSheaf Y)`, the naturality square is not
type-correct at `implicit` transparency — the two ring-sheaf spellings differ by a
semireducible `def` — so `dsimp only [Functor.comp_map, Functor.prod_map]` silently does
nothing and the following `rw [Functor.map_id]` reports *"did not find an occurrence"* against
a goal that visibly contains `f^*(𝟙 B)`.  The degreewise-comparison section is therefore written
at the `pullbackFunctor`/`sheafTensor`/`structureRingSheaf` spelling, and the passage to the
other spelling is left to the conversion check at the application site, where it is free.

*The retyped pullback.*  `DCAG.KFlat.modulePullback f` is
`RingedSpaceModuleAdjunction.modulePullback f` retyped over `DCAG.SheafOfModules.Tensor.ringSheaf
  _.sheaf`,
which is the spelling `DCAG.SheafOfModules.Tensor.sheafTensor` and hence
  `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat` are stated at.
The two are `rfl`-equal; the retyping exists because a complex whose type is written at the
other spelling leaves the module universe of the tensor bifunctor unsolved at the moment its
instance arguments are synthesized.

*Colimit preservation is not found by instance search.*  `f^*` is a left adjoint and so
preserves all colimits, but `PreservesColimitsOfSize` at the ambient universes is not seen as
supplying `PreservesColimitsOfShape (Discrete T)` for `T : Type 0`, because the shrinking step
`preservesColimitsOfSize_shrink` is a lemma and not an instance.  The shrunk and antidiagonal
forms are therefore named below, exactly as
`AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesAntidiagonalCoproducts` is.  The
shrinking also has to be *written at the un-retyped spelling* and transported by the
conversion check: a `letI` of the `RingedSpaceModuleAdjunction` form is not seen by instance
search for the `DCAG.KFlat` form, which is a semireducible `def`.

*The universe narrowing, inherited.*  The derived tensor product of Stacks 06YU is available
only with the site's object, hom, ring and module universes all equal and the site small, a
narrowing that `DCAG.DerivedTensor.RingedSite.exists_derivedTensorProduct` records as coming down
  the chain
from `DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution` and ultimately
  `DCAG.PresheafOfModules.FlatFreeYoneda.isFlat_freeYoneda`.
A ringed space `RingedSpace.{u, u}` satisfies it on the nose — `Opens Y.carrier` is a `Type u`
whose category instance is `Preorder.smallCategory` — so nothing is narrowed *here*; the
narrowing is recorded because it is inherited rather than chosen.

*The four sheafification binders.*  `HasSheafify` and `WEqualsLocallyBijective` for
`AddCommGrpCat.{u}` on the two open-cover sites are the binders Stacks 06YU's derived tensor
product is stated under, and the tagged statement of Stacks 079U carries them too.  Both
are `Prop`s and both are inhabited for every ringed space, by
`DCAG.AssociatedSheaf.hasModuleSheafify` and
`DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective`.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 079R](https://stacks.math.columbia.edu/tag/079R)
* [Stacks Project, Tag 06YC](https://stacks.math.columbia.edu/tag/06YC)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.SheafOfModules.Tensor
  (sheafTensor sheafTensor_uncurry_map sheafTensor_map_app sheafTensor_obj_map
    sheafTensor_additive sheafTensor_obj_additive hasMapBifunctor_sheafTensor)
open DCAG.SheafOfModules.KFlatPullback (kFlat_modulePullback)

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

noncomputable section

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf
  AlgebraicGeometry.SheafedSpace.sheaf structureSheafRing
attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive

/-! ### K-flatness of the complexes the two sides of Stacks 079U are computed by -/

section KFlat

variable (Y : RingedSpace.{u, u})

/-- **Stacks 079R at a ringed space.**  The total tensor complex of two K-flat complexes of
`𝒪_Y`-modules is K-flat.

This is `DCAG.SheafOfModules.kFlat_tensorComplex` read at `Y.sheaf`; the restatement exists
only to put it at the `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat` spelling, which is
  the one the pullback statements
below are written at. -/
theorem kFlat_tensorComplex (K L : CochainComplex
  (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K) (hL :
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y L) :
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y
      (((@DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} _ _ _ ⟨Y.presheaf, Y.IsSheaf⟩
          inferInstance inferInstance
          (sheafTensor_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (sheafTensor_obj_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (hasMapBifunctor_sheafTensor.{u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)).obj K).obj L) :=
  let := sheafTensor_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩
  let := sheafTensor_obj_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩
  let := fun (left right : CochainComplex
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) =>
    hasMapBifunctor_sheafTensor.{u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩ left right
  DCAG.SheafOfModules.kFlat_tensorComplex (R := ⟨Y.presheaf, Y.IsSheaf⟩) hK hL

end KFlat

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-! ### `f^*` preserves the coproducts occurring in a total complex -/

/-- `f^*` preserves colimits indexed by a category whose objects and morphisms live in
`Type 0`.

This is `RingedSpaceModuleAdjunction.preservesColimits_modulePullback` — `f^*` is a left
adjoint — shrunk in size.  The shrinking is not found by instance search, since
`preservesColimitsOfSize_shrink` is a lemma and not an instance. -/
lemma modulePullback_preservesColimitsOfSize_zero :
    PreservesColimitsOfSize.{0, 0} (DCAG.KFlat.modulePullback f) :=
  let := RingedSpaceModuleAdjunction.preservesColimits_modulePullback f
  preservesColimitsOfSize_shrink (RingedSpaceModuleAdjunction.modulePullback f)

/-- **`f^*` preserves the coproducts occurring in the total complex of a double cochain complex
over `ℤ`**: those indexed by an antidiagonal `ComplexShape.π (up ℤ) (up ℤ) (up ℤ) ⁻¹' {n}`.

This is the hypothesis of `CategoryTheory.Functor.mapBifunctorTotalIso`, so this lemma is what
makes the total tensor complex transport along `f^*` at all. -/
lemma modulePullback_preservesAntidiagonalCoproducts (n : ℤ) :
    PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) ⁻¹' {n}))
      (DCAG.KFlat.modulePullback f) :=
  let := modulePullback_preservesColimitsOfSize_zero f
  inferInstance

/-! ### The comparison of total complexes -/

/-- **The total tensor complex transports along `f^*`.**  If `f^*` carries the tensor product of
`𝒪_Y`-modules to the tensor product of `𝒪_X`-modules — that is, if there are isomorphisms
`ε : f^*(A ⊗_{𝒪_Y} B) ≅ f^*A ⊗_{𝒪_X} f^*B` natural in `A` and in `B`, which is Stacks 01CD —
then it carries the total tensor complex to the total tensor complex:

`f^*Tot(K ⊗_{𝒪_Y} L) ≅ Tot(f^*K ⊗_{𝒪_X} f^*L)`.

This is the isomorphism the proof of Stacks 079U names, together with the statement that its
constituents are the degreewise isomorphisms of Stacks 01CD: that is exactly what `ε` is, and
`CategoryTheory.Functor.mapBifunctorTotalIso` is the assembly. -/
def pullbackTensorComplexIso
    (ε : ∀ A B : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y,
      (DCAG.KFlat.modulePullback f).obj
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨(Y).presheaf, (Y).IsSheaf⟩).obj A).obj B) ≅
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(X).presheaf, (X).IsSheaf⟩).obj
            ((DCAG.KFlat.modulePullback f).obj A)).obj
          ((DCAG.KFlat.modulePullback f).obj B))
    (hε₁ : ∀ {A A' : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y} (u : A ⟶ A') (B :
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y),
      (DCAG.KFlat.modulePullback f).map
            (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨(Y).presheaf, (Y).IsSheaf⟩).map u).app B) ≫ (ε A' B).hom =
        (ε A B).hom ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨(X).presheaf, (X).IsSheaf⟩).map
              ((DCAG.KFlat.modulePullback f).map u)).app
            ((DCAG.KFlat.modulePullback f).obj B))
    (hε₂ : ∀ (A : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) {B B' :
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y} (v : B ⟶ B'),
      (DCAG.KFlat.modulePullback f).map
            (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              ⟨(Y).presheaf, (Y).IsSheaf⟩).obj A).map v) ≫ (ε A B').hom =
        (ε A B).hom ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨(X).presheaf, (X).IsSheaf⟩).obj
              ((DCAG.KFlat.modulePullback f).obj A)).map
            ((DCAG.KFlat.modulePullback f).map v))
    (K L : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    ((DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((@DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} _ _ _ ⟨Y.presheaf, Y.IsSheaf⟩
          inferInstance inferInstance
          (sheafTensor_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (sheafTensor_obj_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (hasMapBifunctor_sheafTensor.{u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)).obj K).obj L) ≅
      ((@DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} _ _ _ ⟨X.presheaf, X.IsSheaf⟩
          inferInstance inferInstance
          (sheafTensor_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)
          (sheafTensor_obj_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)
          (hasMapBifunctor_sheafTensor.{u, u, u} ⟨X.presheaf, X.IsSheaf⟩)).obj
          (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)).obj
        (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L) := by
  letI : (Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u} Y
  letI : (Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u} X
  letI := fun n : ℤ => modulePullback_preservesAntidiagonalCoproducts f n
  letI : (show AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y ⥤
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X from
        DCAG.KFlat.modulePullback f).Additive :=
    DCAG.KFlat.modulePullback_additive f
  letI : (show AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y ⥤
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y ⥤
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y from
        sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).Additive :=
    sheafTensor_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩
  letI : (show AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X ⥤
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X ⥤
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X from
        sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).Additive :=
    sheafTensor_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩
  letI : ∀ left : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y,
      ((show AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y ⥤
        AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y ⥤
        AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y from
          sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj left).Additive :=
    sheafTensor_obj_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩
  letI : ∀ left : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X,
      ((show AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X ⥤
        AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X ⥤
        AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X from
          sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj left).Additive :=
    sheafTensor_obj_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩
  refine CategoryTheory.Functor.mapBifunctorTotalIso
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(Y).presheaf, (Y).IsSheaf⟩)
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} ⟨(X).presheaf, (X).IsSheaf⟩)
    (DCAG.KFlat.modulePullback f) (DCAG.KFlat.modulePullback f)
    (DCAG.KFlat.modulePullback f) ?_
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ?_ ?_ K L
  · exact ε
  · exact hε₁
  · exact hε₂

/-! ### The comparison supplied by the tree's own Stacks 01CD morphism -/

section DegreewiseComparison

open scoped CategoryTheory.Prod

-- Invertibility of the components of `DCAG.RingedSpace.comparisonNatTrans` — the canonical
-- morphism `f^*(A ⊗_{𝒪_Y} B) ⟶ f^*A ⊗_{𝒪_X} f^*B` of Stacks 01CD — was the hypothesis of this
-- section.  It is now an instance, `DCAG.RingedSpace.comparisonNatTrans_app_isIso`, so
-- everything below is unconditional and instance search supplies it.

/-- **Stacks 01CD as a degreewise comparison** `f^*(A ⊗_{𝒪_Y} B) ≅ f^*A ⊗_{𝒪_X} f^*B`.

The comparison and the total tensor complex use the same canonical `sheafTensor`.
The naturality formulas below use its native maps in each variable; the product-category
naturality square is simplified using the generic laws for `Functor.uncurry`. -/
def comparisonAppIso (A B : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)) :
    (DCAG.RingedSpace.pullbackFunctor f).obj
        (((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B) ≅
      ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj A)).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj B) :=
  letI := DCAG.RingedSpace.comparisonNatTrans_app_isIso f (A, B)
  asIso ((DCAG.RingedSpace.comparisonNatTrans f).app (A, B))

/-- The naturality square of `DCAG.RingedSpace.comparisonNatTrans` at `v ×ₘ w`, with the images
of `v ×ₘ w` under the two uncurried tensor bifunctors rewritten as `m` and `m'`. -/
private lemma comparisonAppIso_naturality_aux
    {A A' B B' : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)}
    (v : A ⟶ A') (w : B ⟶ B')
    {p : (DCAG.RingedSpace.pullbackFunctor f).obj A ⟶
      (DCAG.RingedSpace.pullbackFunctor f).obj A'}
    {q : (DCAG.RingedSpace.pullbackFunctor f).obj B ⟶
      (DCAG.RingedSpace.pullbackFunctor f).obj B'}
    (hp : (DCAG.RingedSpace.pullbackFunctor f).map v = p)
    (hq : (DCAG.RingedSpace.pullbackFunctor f).map w = q)
    {m : ((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A).obj B ⟶
      ((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A').obj B'}
    {m' : ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj A)).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj B) ⟶
      ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj A')).obj
        ((DCAG.RingedSpace.pullbackFunctor f).obj B')}
    (hm : (Functor.uncurry.obj (sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)).map
      (v ×ₘ w) = m)
    (hm' : (Functor.uncurry.obj (sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)).map
      (p ×ₘ q) = m') :
    (DCAG.RingedSpace.pullbackFunctor f).map m ≫ (comparisonAppIso f A' B').hom =
      (comparisonAppIso f A B).hom ≫ m' := by
  subst hp hq hm hm'
  exact (DCAG.RingedSpace.comparisonNatTrans f).naturality (v ×ₘ w)

/-- The degreewise comparison is natural in the first module variable: this is the naturality
square of `DCAG.RingedSpace.comparisonNatTrans` at a morphism `v ×ₘ 𝟙` of the product
category, with `f^*(𝟙 B)` normalised to `𝟙 (f^*B)`. -/
lemma comparisonAppIso_naturality_left
    {A A' : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)} (v : A ⟶ A')
    (B : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)) :
    (DCAG.RingedSpace.pullbackFunctor f).map
          (((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).map v).app B) ≫
        (comparisonAppIso f A' B).hom =
      (comparisonAppIso f A B).hom ≫
        ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).map
          ((DCAG.RingedSpace.pullbackFunctor f).map v)).app
          ((DCAG.RingedSpace.pullbackFunctor f).obj B) :=
  comparisonAppIso_naturality_aux f v (𝟙 B) rfl ((DCAG.RingedSpace.pullbackFunctor f).map_id B)
    ((sheafTensor_uncurry_map ⟨Y.presheaf, Y.IsSheaf⟩ v (𝟙 B)).trans
      (sheafTensor_map_app ⟨Y.presheaf, Y.IsSheaf⟩ v B).symm)
    ((sheafTensor_uncurry_map ⟨X.presheaf, X.IsSheaf⟩ ((DCAG.RingedSpace.pullbackFunctor f).map v)
      (𝟙 ((DCAG.RingedSpace.pullbackFunctor f).obj B))).trans
        (sheafTensor_map_app ⟨X.presheaf, X.IsSheaf⟩ ((DCAG.RingedSpace.pullbackFunctor f).map v)
          ((DCAG.RingedSpace.pullbackFunctor f).obj B)).symm)

/-- The degreewise comparison is natural in the second module variable. -/
lemma comparisonAppIso_naturality_right
    (A : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y))
    {B B' : SheafOfModules.{u} (DCAG.RingedSpace.structureRingSheaf Y)} (w : B ⟶ B') :
    (DCAG.RingedSpace.pullbackFunctor f).map
          (((sheafTensor.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩).obj A).map w) ≫
        (comparisonAppIso f A B').hom =
      (comparisonAppIso f A B).hom ≫
        ((sheafTensor.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩).obj
          ((DCAG.RingedSpace.pullbackFunctor f).obj A)).map
          ((DCAG.RingedSpace.pullbackFunctor f).map w) :=
  comparisonAppIso_naturality_aux f (𝟙 A) w ((DCAG.RingedSpace.pullbackFunctor f).map_id A) rfl
    ((sheafTensor_uncurry_map ⟨Y.presheaf, Y.IsSheaf⟩ (𝟙 A) w).trans
      (sheafTensor_obj_map ⟨Y.presheaf, Y.IsSheaf⟩ A w).symm)
    ((sheafTensor_uncurry_map ⟨X.presheaf, X.IsSheaf⟩
      (𝟙 ((DCAG.RingedSpace.pullbackFunctor f).obj A))
      ((DCAG.RingedSpace.pullbackFunctor f).map w)).trans
        (sheafTensor_obj_map ⟨X.presheaf, X.IsSheaf⟩ ((DCAG.RingedSpace.pullbackFunctor f).obj A)
          ((DCAG.RingedSpace.pullbackFunctor f).map w)).symm)

/-- **`f^*Tot(K ⊗_{𝒪_Y} L) ≅ Tot(f^*K ⊗_{𝒪_X} f^*L)`, from Stacks 01CD alone.**  This is
`pullbackTensorComplexIso` with its degreewise comparison supplied by the tree's own Stacks
01CD morphism, so the only hypothesis left is invertibility of that morphism's components. -/
def pullbackTensorComplexIsoOfIsIso (K L : CochainComplex
  (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    ((DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((@DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} _ _ _ ⟨Y.presheaf, Y.IsSheaf⟩
          inferInstance inferInstance
          (sheafTensor_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (sheafTensor_obj_additive.{u, u, u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)
          (hasMapBifunctor_sheafTensor.{u, u, u} ⟨Y.presheaf, Y.IsSheaf⟩)).obj K).obj L) ≅
      ((@DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} _ _ _ ⟨X.presheaf, X.IsSheaf⟩
          inferInstance inferInstance
          (sheafTensor_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)
          (sheafTensor_obj_additive.{u, u, u, u, u} ⟨X.presheaf, X.IsSheaf⟩)
          (hasMapBifunctor_sheafTensor.{u, u, u} ⟨X.presheaf, X.IsSheaf⟩)).obj
          (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)).obj
        (((DCAG.KFlat.modulePullback f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L) :=
  pullbackTensorComplexIso f (comparisonAppIso f)
    (fun {_ _} v B => comparisonAppIso_naturality_left f v B)
    (fun A {_ _} w => comparisonAppIso_naturality_right f A w) K L

end DegreewiseComparison

end

end DCAG.Cohomology.DerivedPullbackTensor

end
