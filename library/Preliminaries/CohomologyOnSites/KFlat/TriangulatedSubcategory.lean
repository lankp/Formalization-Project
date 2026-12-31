/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/TriangulatedSubcategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorLocalization
import Preliminaries.Tags.StacksAttribute

/-!
# The K-flat complexes on a ringed site form a triangulated subcategory

## Main definitions

* `DCAG.SheafOfModules.kFlatObjects`: the K-flat complexes, as a property of the objects of the
  homotopy category.
* `DCAG.SheafOfModules.kFlatQ`: the functor from the K-flat complexes to the derived category.

## Main results

* `DCAG.SheafOfModules.kFlatObjects_isTriangulated`: the K-flat complexes of modules over a sheaf of
  commutative rings on a site form a triangulated subcategory of the homotopy category.

## References

* [Stacks Project, Tag 07A3](https://stacks.math.columbia.edu/tag/07A3)
-/

@[expose] public section

open CategoryTheory

universe u v w d

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, v, w, w, w} R).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor R) (ComplexShape.up ℤ)]

/-- The K-flat complexes, as a property of the objects of the homotopy category. -/
abbrev kFlatObjects :
    ObjectProperty (HomotopyCategory (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R))
      (ComplexShape.up ℤ)) :=
  CochainComplex.KFlatBifunctor.kFlatObjects (Tensor.sheafTensor R)

/-- The quasi-isomorphisms between K-flat complexes. -/
abbrev kFlatQuasiIso : MorphismProperty (kFlatObjects.{u, v, w} R).FullSubcategory :=
  CochainComplex.KFlatBifunctor.kFlatQuasiIso (Tensor.sheafTensor R)

/-- The functor from the K-flat complexes, as a subcategory of the homotopy category, to the derived
category. -/
noncomputable abbrev kFlatQ
    [HasDerivedCategory.{d} (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R))] :
    (kFlatObjects.{u, v, w} R).FullSubcategory ⥤
      DerivedCategory (SheafOfModules.{w} (Tensor.ringSheaf.{u, v, w} R)) :=
  CochainComplex.KFlatBifunctor.kFlatQ (Tensor.sheafTensor R)

/-- A complex isomorphic to a K-flat complex in the homotopy category is K-flat. -/
instance kFlatObjects_isClosedUnderIsomorphisms :
    (kFlatObjects R).IsClosedUnderIsomorphisms where
  of_iso {K L} e hK :=
    (CochainComplex.KFlatBifunctor.kFlatObjects_iff _ L).2 fun M hM ↦
      (CochainComplex.KFlatBifunctor.acyclicPreimage _ M).prop_of_iso e
        ((CochainComplex.KFlatBifunctor.kFlatObjects_iff _ K).1 hK M hM)

/-- The K-flat complexes of `R`-modules form a triangulated subcategory of the homotopy category:
the zero complex is K-flat, shifts of K-flat complexes are K-flat, and in a distinguished triangle
two K-flat vertices force the third. -/
@[stacks 07A3 "two out of three in a distinguished triangle"]
instance kFlatObjects_isTriangulated :
    (kFlatObjects R).IsTriangulated :=
  CochainComplex.KFlatBifunctor.kFlatObjects_isTriangulated _

end DCAG.SheafOfModules

end
