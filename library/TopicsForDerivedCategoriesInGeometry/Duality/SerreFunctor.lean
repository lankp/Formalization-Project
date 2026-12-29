/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Basic
public import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctor.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic

/-!
# Relative Serre functors

Let `f : Y ⟶ X` be a morphism of algebraic spaces.  An `f`-Serre functor is an autoequivalence
`𝕊` of `Perf(Y)` with an isomorphism
`R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X) ≅ Rf_* R𝓗om(Q, 𝕊(P))`, natural in `P, Q ∈ Perf(Y)`.

## Main definitions

* `DCAG.Duality.SerreFunctor.isoApp`: the isomorphism of an `f`-Serre functor at `P`, `Q`.

## Implementation notes

Relative Serre functors (`SerreFunctor`, `def:relative_serre_functor`) and the two bifunctors
(`pushSheafHom`, `dualPushSheafHom`) are defined in
`library/TopicsForDerivedCategoriesInGeometry/Duality/SerreFunctor/Defs.lean`.

`R𝓗om` is the internal Hom of `D(𝒪)`.  For `f` proper and flat and `X`, `Y` Noetherian it agrees
with the internal Hom of `D_qc` on the objects that occur, naturally (`pushQcHomIso` and
`dualPushQcHomIso` in `library/TopicsForDerivedCategoriesInGeometry/Duality/SerreFunctorQc.lean`).

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
* [Stacks Project, Tag 08J7](https://stacks.math.columbia.edu/tag/08J7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

variable (f : Y ⟶ X)

/-- The isomorphism of an `f`-Serre functor at `P, Q ∈ Perf(Y)`. -/
def SerreFunctor.isoApp {f : Y ⟶ X} (𝕊 : SerreFunctor f) (P Q : (Perf Y).FullSubcategory) :
    sheafHomObj ((push f).obj (sheafHomObj P.obj Q.obj)) (IntegralTransform.structureObj X) ≅
      (push f).obj (sheafHomObj Q.obj (𝕊.equivalence.functor.obj P).obj) :=
  (𝕊.iso.app (op Q)).app P

end DCAG.Duality
