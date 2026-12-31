/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.RelativeCupProductBaseChange
public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormula

/-!
# The projection morphism is compatible with base change

Let `g' ≫ f = f' ≫ g` be a commutative square of ringed spaces, with `f : X ⟶ Y`, `f' : X' ⟶ Y'`,
`g : Y' ⟶ Y` and `g' : X' ⟶ X`. Let `E` be in `D(O_X)` and `K` in `D(O_Y)`. The two composites
`Lg^*(Rf_* E ⊗^L K) ⟶ Rf'_*(Lg'^* E ⊗^L Lf'^* Lg^* K)` given by the projection morphisms of `f` and
of `f'` and by the base change maps are equal.

## Main definitions

* `DCAG.Cohomology.DerivedProjectionFormula.ProjectionFormulaBaseChangeSquare`: the diagram.
* `DCAG.Cohomology.DerivedProjectionFormula.derivedPullbackSquareIso`: the isomorphism
  `Lg^* ⋙ Lf'^* ≅ Lf^* ⋙ Lg'^*`.

## Main results

* `DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_derivedBaseChangeMap`: the diagram
  commutes.

## References

* [Stacks Project, Tag 0B6B](https://stacks.math.columbia.edu/tag/0B6B)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped CategoryTheory.Prod
open DCAG.DerivedPullback.Composition
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces DCAG.DerivedTensor.RingedSite

namespace DCAG.Cohomology.DerivedProjectionFormula

/-! ### The diagram -/

section Predicate

variable {P P' Q Q' : Type*} [Category P] [Category P'] [Category Q] [Category Q']

/-- The condition that the following two morphisms `Lg(Rf E ⊗ K) ⟶ Rf'(Lg' E ⊗ Lf' Lg K)` are equal.
The first is the comparison `αg`, followed by the base change map `bcE` in the first factor and the
projection morphism `p'`. The second is the image under `Lg` of the projection morphism `p`,
followed by the base change map `bc`, the comparison `αg'` and the isomorphism `c` in the second
factor. -/
def ProjectionFormulaBaseChangeSquare (Rf : Q ⥤ P) (Rf' : Q' ⥤ P') (Lf : P ⥤ Q) (Lf' : P' ⥤ Q')
    (Lg : P ⥤ P') (Lg' : Q ⥤ Q')
    (AP : P × P ⥤ P) (AQ : Q × Q ⥤ Q) (AP' : P' × P' ⥤ P') (AQ' : Q' × Q' ⥤ Q')
    (αg : AP ⋙ Lg ⟶ Lg.prod Lg ⋙ AP') (αg' : AQ ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ AQ')
    (E : Q) (K : P)
    (p : AP.obj (Rf.obj E, K) ⟶ Rf.obj (AQ.obj (E, Lf.obj K)))
    (bc : Lg.obj (Rf.obj (AQ.obj (E, Lf.obj K))) ⟶ Rf'.obj (Lg'.obj (AQ.obj (E, Lf.obj K))))
    (bcE : Lg.obj (Rf.obj E) ⟶ Rf'.obj (Lg'.obj E))
    (c : Lg'.obj (Lf.obj K) ⟶ Lf'.obj (Lg.obj K))
    (p' : AP'.obj (Rf'.obj (Lg'.obj E), Lg.obj K) ⟶
      Rf'.obj (AQ'.obj (Lg'.obj E, Lf'.obj (Lg.obj K)))) : Prop :=
  αg.app (Rf.obj E, K) ≫ AP'.map (bcE ×ₘ 𝟙 (Lg.obj K)) ≫ p' =
    Lg.map p ≫ bc ≫ Rf'.map (αg'.app (E, Lf.obj K) ≫ AQ'.map (𝟙 (Lg'.obj E) ×ₘ c))

/-- The condition `ComparisonCompatibleWithSquare` on the comparisons with tensor products around a
square implies the condition `TensorComparisonCompatible`. -/
lemma tensorComparisonCompatible_of_comparisonSquare
    {Lg : P ⥤ P'} {Lf' : P' ⥤ Q'} {Lf : P ⥤ Q} {Lg' : Q ⥤ Q'} {Lc : P ⥤ Q'}
    (AP : P × P ⥤ P) (AP' : P' × P' ⥤ P') (AQ : Q × Q ⥤ Q) (AQ' : Q' × Q' ⥤ Q')
    (αg : AP ⋙ Lg ⟶ Lg.prod Lg ⋙ AP') (αf' : AP' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ AQ')
    (αf : AP ⋙ Lf ⟶ Lf.prod Lf ⋙ AQ) (αg' : AQ ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ AQ')
    {eg : Lg ⋙ Lf' ≅ Lc} {ef : Lf ⋙ Lg' ≅ Lc}
    (h : DCAG.Cohomology.DerivedRelativeCupProduct.ComparisonCompatibleWithSquare
      AP AP' AQ AQ' αg αf' αf αg' eg ef) (M N : P) :
    DCAG.AffineProjectionFormula.TensorComparisonCompatible eg ef AP AP' AQ AQ'
      αf αf' αg αg' M N := by
  simpa only [DCAG.AffineProjectionFormula.TensorComparisonCompatible,
    DCAG.AffineProjectionFormula.squareCompositeIso_hom_app,
    DCAG.Cohomology.RelativeCupProductOnRingedTopoi.compComparison_app,
    NatTrans.comp_app, Category.assoc] using h M N

end Predicate

universe u

attribute [local instance] HasDerivedCategory.standard

/-! ### The diagram for adjunctions -/

section Mate

variable {X' X Y' Y : RingedSpace.{u, u}}
  {Lf : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
  {Rf : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))}
  {Lf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y')) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Rf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X')) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y'))}
  {Lg : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y'))}
  {Lg' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Lc : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
  (AP : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ×
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
  (AQ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ×
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
  (AP' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y')) ×
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y')) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing Y')))
  (AQ' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X')) ×
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X')) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X')))
  (αf : AP ⋙ Lf ⟶ Lf.prod Lf ⋙ AQ) (αf' : AP' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ AQ')
  (αg : AP ⋙ Lg ⟶ Lg.prod Lg ⋙ AP') (αg' : AQ ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ AQ')
  (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)

/-- For adjunctions `Lf ⊣ Rf` and `Lf' ⊣ Rf'` and comparisons with tensor products that are
compatible around the square, the projection morphisms and base change maps satisfy
`ProjectionFormulaBaseChangeSquare`. -/
lemma adjunctionTensorMap_derivedBaseChangeMap
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (hsq : DCAG.AffineProjectionFormula.TensorComparisonCompatible eg ef AP AP' AQ AQ'
      αf αf' αg αg' (Rf.obj E) K) :
    ProjectionFormulaBaseChangeSquare Rf Rf' Lf Lf' Lg Lg' AP AQ AP' AQ' αg αg' E K
      (CategoryTheory.adjunctionTensorMap adjf AP AQ αf E K)
      (DCAG.Cohomology.DerivedBaseChange.Mate.derivedBaseChangeMap adjf adjf' eg ef
        (AQ.obj (E, Lf.obj K)))
      (DCAG.Cohomology.DerivedBaseChange.Mate.derivedBaseChangeMap adjf adjf' eg ef E)
      ((DCAG.AffineProjectionFormula.squareCompositeIso eg ef).inv.app K)
      (CategoryTheory.adjunctionTensorMap adjf' AP' AQ' αf'
        (Lg'.obj E) (Lg.obj K)) :=
  DCAG.AffineProjectionFormula.adjunctionTensorMap_baseChange_square adjf adjf' eg ef
    AP AP' AQ AQ' αf αf' αg αg' E K hsq

end Mate

/-! ### The diagram for ringed spaces -/

section Canonical

variable {X' X Y' Y : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) (sq : g' ≫ f = f' ≫ g)
  [HasSheafify (Opens.grothendieckTopology X'.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X'.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y'.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y'.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For a commutative square of ringed spaces, the isomorphism `Lg^* ⋙ Lf'^* ≅ Lf^* ⋙ Lg'^*`. Both
are isomorphic to the derived pullback along the composite. -/
def derivedPullbackSquareIso :
    derivedPullback g ⋙ derivedPullback f' ≅ derivedPullback f ⋙ derivedPullback g' :=
  DCAG.AffineProjectionFormula.squareCompositeIso
    (DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f)

/-- Let `g' ≫ f = f' ≫ g` be a commutative square of ringed spaces, with `f : X ⟶ Y`,
`f' : X' ⟶ Y'`, `g : Y' ⟶ Y` and `g' : X' ⟶ X`. For `E` in `D(O_X)` and `K` in `D(O_Y)`, the
projection morphisms of `f` and `f'` are compatible with the base change maps. See
[Stacks, Tag 0B6B]. -/
@[stacks 0B6B]
theorem projectionFormulaMap_derivedBaseChangeMap
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    ProjectionFormulaBaseChangeSquare (derivedPushforward f) (derivedPushforward f')
      (derivedPullback f) (derivedPullback f') (derivedPullback g) (derivedPullback g')
      (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf))
      (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf))
      (Functor.uncurry.obj (derivedTensorProductFunctor Y'.sheaf))
      (Functor.uncurry.obj (derivedTensorProductFunctor X'.sheaf))
      (pullbackTensorComparison g) (pullbackTensorComparison g') E K
      (projectionFormulaMap f E K)
      (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g' f' f g sq
        ((Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf)).obj
          (E, (derivedPullback f).obj K)))
      (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap g' f' f g sq E)
      ((derivedPullbackSquareIso g' f' f g sq).inv.app K)
      (projectionFormulaMap f' ((derivedPullback g').obj E) ((derivedPullback g).obj K)) :=
  adjunctionTensorMap_derivedBaseChangeMap (derivedAdjunction f) (derivedAdjunction f')
    (Functor.uncurry.obj (derivedTensorProductFunctor Y.sheaf))
    (Functor.uncurry.obj (derivedTensorProductFunctor X.sheaf))
    (Functor.uncurry.obj (derivedTensorProductFunctor Y'.sheaf))
    (Functor.uncurry.obj (derivedTensorProductFunctor X'.sheaf))
    (pullbackTensorComparison f) (pullbackTensorComparison f')
    (pullbackTensorComparison g) (pullbackTensorComparison g')
    (DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g' f' f g sq)
    (derivedPullbackCompIsoCanonical g' f) E K
    (tensorComparisonCompatible_of_comparisonSquare _ _ _ _ _ _ _ _
      (DCAG.Cohomology.DerivedRelativeCupProduct.derivedPullbackTensorIso_comparison_square
        g' f' f g sq) _ _)

end Canonical

end DCAG.Cohomology.DerivedProjectionFormula

end
