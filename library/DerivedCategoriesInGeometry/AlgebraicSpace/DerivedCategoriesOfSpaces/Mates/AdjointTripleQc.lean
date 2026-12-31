/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import TriangulatedCategories.Mates.AdjointTripleExtension

/-!
# The adjoint triple `(Lf^*, Rf_*, f^×)` on `D_qc`

On the category `Sp` of quasi-compact quasi-separated algebraic spaces, the adjoint triples
`Lf^* ⊣ Rf_* ⊣ f^×` of functors on `D_qc` form an adjoint triple of pseudofunctors, in exactly one
way with the canonical isomorphisms of `L(-)^*`.  This is the instance of [GL26, Remark 7.23 (3)]
for algebraic spaces.

## Main definitions

* `DCAG.Mates.dqcAdjointTriple`: the adjoint triple of pseudofunctors.

## Main results

* `DCAG.Mates.existsUnique_isAdjointTriple_dqc`: existence and uniqueness of its unit and
  composition isomorphisms.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Lemma 2.13 and Remark 7.23.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Mates

open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The adjoint triple of pseudofunctors** `(Lf^*, Rf_*, f^×)` on `D_qc` of quasi-compact
quasi-separated algebraic spaces: the adjoint pair of [GL26, Lemma 2.13] with the right adjoints
`f^×` of `Rf_*` (Stacks 0E55), whose unit and composition isomorphisms are the conjugates of those
of `R(-)_*`. -/
@[simps! toPullPushData cross adjCross]
def dqcAdjointTriple : AdjointTriple (Sp B S hS) :=
  .ofPullPushData dqcPullPushData (fun f ↦ upperTimes f) (fun f ↦ upperTimesAdj f)

/-- **Remark 7.23 (3)** (`rem:abstract_nonsense_for_base_change3`), the instance of algebraic
spaces: for `D_qc` of quasi-compact quasi-separated algebraic spaces, the pseudofunctor `L(-)^*`
with the adjoint triples `Lf^* ⊣ Rf_* ⊣ f^×` extends in exactly one way to an adjoint triple of
pseudofunctors.

Source statement: Suppose we have a contravariant $^{\ast}$ or a covariant $_{\ast}$ pseudofunctor
on $\mathbf{S}$. Suppose furthermore that for each morphism $f\colon X\to Y$ on $\mathbf{S}$, there
is an adjoint triple $f^\ast\dashv f_\ast\dashv f^\times$, that we fix for each $f$. Then the data
of these adjoint triples extend uniquely to an adjoint triple of pseudofunctors $(^{\ast},\,
_{\ast},\, ^{\times})$. [...] Two instances where this result applies to are [...] or for
quasi-compact quasi-separated algebraic spaces, Lemma 2.13. -/
@[paper GL26 "rem:abstract_nonsense_for_base_change3" "D_qc of algebraic spaces"]
theorem existsUnique_isAdjointTriple_dqc :
    ∃! d : (∀ X : Sp B S hS, pushSp (𝟙 X) ≅ 𝟭 (Dqc X.obj).FullSubcategory) ×
        (∀ {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
          pushSp (f ≫ g) ≅ pushSp f ⋙ pushSp g) ×
        (∀ X : Sp B S hS, upperTimes (𝟙 X) ≅
          𝟭 (Dqc X.obj).FullSubcategory) ×
        (∀ {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
          upperTimes (f ≫ g) ≅
            upperTimes g ⋙ upperTimes f),
      IsAdjointTriple (fun X : Sp B S hS ↦ (Dqc X.obj).FullSubcategory)
        (fun {X Y} (f : X ⟶ Y) ↦ pullQc f.hom) (fun {X Y} (f : X ⟶ Y) ↦ pushSp f)
        (fun {X Y} (f : X ⟶ Y) ↦ upperTimes f)
        (fun {X Y} (f : X ⟶ Y) ↦ adjQc f)
        (fun {X Y} (f : X ⟶ Y) ↦ upperTimesAdj f) (fun X ↦ pullIdQc X)
        (fun {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) ↦ pullCompQc f g) d.1 d.2.1 d.2.2.1 d.2.2.2 :=
  AdjointTriple.existsUnique_isAdjointTriple_of_pull dqc (fun f ↦ upperTimes f)
    (fun f ↦ upperTimesAdj f)

end DCAG.Mates
