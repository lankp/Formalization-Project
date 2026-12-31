/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs

/-!
# The definition of relative Serre functors

The bifunctors `Rf_* R𝓗om(P, Q)` and `R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X)` of a morphism `f : Y ⟶ X` of
algebraic spaces, and the `f`-Serre functors.  This file holds definitions only; their API is in
`library/TopicsForDerivedCategoriesInGeometry/Duality/SerreFunctor.lean`, which imports it.

The internal Hom `R𝓗om` is that of `D(𝒪_X)`.  It agrees with the internal Hom of `D_qc` where
[GL26b, Definition 4.1 (`def:relative_serre_functor`), Lemma 4.5 (`lem:Gorenstein_alt_proof1`) and
Lemma 4.6 (`lem:Gorenstein_alt_proof2`)] use it: there the first argument is perfect or
pseudo-coherent and the second is bounded below.

## Main definitions

* `DCAG.Duality.pushSheafHom`, `DCAG.Duality.dualPushSheafHom`: the two
  bifunctors.
* `TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctor`: relative Serre functors.

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- The bifunctor `(P, Q) ↦ Rf_* R𝓗om(P, Q)`, contravariant in `P`. -/
def pushSheafHom (f : Y ⟶ X) : (D B S hS Y)ᵒᵖ ⥤ D B S hS Y ⥤ D B S hS X :=
  AlgebraicSpace.sheafHom Y ⋙ (Functor.whiskeringRight _ _ _).obj (push f)

/-- The bifunctor `(Q, P) ↦ R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X)`, contravariant in `Q`. -/
def dualPushSheafHom (f : Y ⟶ X) : (D B S hS Y)ᵒᵖ ⥤ D B S hS Y ⥤ D B S hS X where
  obj Q := ((pushSheafHom f).flip.obj Q.unop).rightOp ⋙
    (AlgebraicSpace.sheafHom X).flip.obj (IntegralTransform.structureObj X)
  map q := Functor.whiskerRight (NatTrans.rightOp ((pushSheafHom f).flip.map q.unop))
    ((AlgebraicSpace.sheafHom X).flip.obj (IntegralTransform.structureObj X))

variable (f : Y ⟶ X)

/-- **Definition 4.1** (`def:relative_serre_functor`).  An `f`-Serre functor for `f : Y ⟶ X` is an
autoequivalence `𝕊` of `Perf(Y)` with an isomorphism
`R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X) ≅ Rf_* R𝓗om(Q, 𝕊(P))`, natural in `P, Q ∈ Perf(Y)`.

Source statement: Let $f\colon Y \to X$ be a proper flat morphism of Noetherian algebraic spaces.
An \textbf{$f$-Serre functor} is an autoequivalence $\mathbb{S}_f\colon \operatorname{Perf}(Y) \to
\operatorname{Perf}(Y)$ equipped with a bifunctorial isomorphism
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (\mathbf{R}f_\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (P,Q),\mathcal{O}_X) \cong \mathbf{R}f_\ast
\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}} (Q,\mathbb{S}_f (P))$ for all $P,Q\in
\operatorname{Perf}(Y)$.

The definition makes sense for every morphism `f`; that `f` is proper and flat and that `X` and
`Y` are Noetherian are hypotheses of the results. -/
@[paper GL26b "def:relative_serre_functor"]
structure SerreFunctor where
  /-- The autoequivalence `𝕊` of `Perf(Y)`. -/
  equivalence : (Perf Y).FullSubcategory ≌ (Perf Y).FullSubcategory
  /-- The isomorphism `R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X) ≅ Rf_* R𝓗om(Q, 𝕊(P))`, natural in `Q` and
  `P`. -/
  iso : (Perf Y).ι.op ⋙ dualPushSheafHom f ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y).ι ≅
    (Perf Y).ι.op ⋙ pushSheafHom f ⋙
      (Functor.whiskeringLeft _ _ _).obj (equivalence.functor ⋙ (Perf Y).ι)

end DCAG.Duality
