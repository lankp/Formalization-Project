/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Perfect/TorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules

/-!
# Tor dimension for a given derived tensor product

Let `X` be a ringed space with a tensor product of `O_X`-modules and its left derived functor, given
as data. This file defines Tor amplitude and finite Tor dimension with respect to it.

## Main definitions

* `AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring`: a tensor product of `O_X`-modules
  with its left derived functor.
* `AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring.HasTorAmplitudeIn` and
  `AlgebraicGeometry.RingedSpace.CertifiedDerivedSheafTensoring.HasFiniteTorDimension`.
* `AlgebraicGeometry.RingedSpace.LocallyHasFiniteTorDimension`: finite Tor dimension on the members
  of an open covering.

## Implementation notes

`DCAG.Cohomology.TorAmplitude.HasTorAmplitude` is the notion for the derived tensor product of
`O_X`-modules.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.RingedSpace

variable (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- A bifunctor on `O_X`-modules, additive in the first variable, together with a bifunctor on
`D(O_X)` which is its left derived functor in the first variable. -/
structure CertifiedDerivedSheafTensoring where
  /-- The tensor product of `O_X`-modules. -/
  tensor : OXMod.{u, u} X ⥤ OXMod.{u, u} X ⥤ OXMod.{u, u} X
  /-- `- ⊗ F` is additive. -/
  additive : ∀ F : OXMod.{u, u} X, (tensor.flip.obj F).Additive
  /-- The derived tensor product on `D(O_X)`. -/
  derivedTensor : DerivedCategory (OXMod.{u, u} X) ⥤ DerivedCategory (OXMod.{u, u} X) ⥤
    DerivedCategory (OXMod.{u, u} X)
  /-- The comparison of `- ⊗^L F[0]` with `- ⊗ F` on complexes. -/
  comparison : ∀ F : OXMod.{u, u} X,
    letI := additive F
    DerivedCategory.Q ⋙
        derivedTensor.flip.obj ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F) ⟶
      (tensor.flip.obj F).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
  /-- The comparison makes `- ⊗^L F[0]` the left derived functor of `- ⊗ F`. -/
  isLeftDerived : ∀ F : OXMod.{u, u} X,
    letI := additive F
    (derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F)).IsLeftDerivedFunctor
      (comparison F) (HomologicalComplex.quasiIso (OXMod.{u, u} X) (ComplexShape.up ℤ))

namespace CertifiedDerivedSheafTensoring

variable {X}

/-- An object `E` of `D(O_X)` has Tor amplitude in `[a, b]` if `H^i(E ⊗^L F[0]) = 0` for every
`O_X`-module `F` and every `i` outside `[a, b]`. -/
def HasTorAmplitudeIn (D : CertifiedDerivedSheafTensoring.{d, u} X)
    (E : DerivedCategory (OXMod.{u, u} X)) (a b : ℤ) : Prop :=
  ∀ (F : OXMod.{u, u} X) (i : ℤ), i ∉ Set.Icc a b →
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} X) i).obj
      ((D.derivedTensor.obj E).obj ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj F)))

/-- An object of `D(O_X)` has finite Tor dimension if it has Tor amplitude in some interval. -/
def HasFiniteTorDimension (D : CertifiedDerivedSheafTensoring.{d, u} X)
    (E : DerivedCategory (OXMod.{u, u} X)) : Prop :=
  ∃ a b : ℤ, D.HasTorAmplitudeIn E a b

end CertifiedDerivedSheafTensoring

/-- An object of `D(O_X)` locally has finite Tor dimension if there is an open covering of `X` such
that its restriction to each member has finite Tor dimension. -/
def LocallyHasFiniteTorDimension
    [∀ U : Opens X.carrier, HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict U.isOpenEmbedding))]
    (D : ∀ U : Opens X.carrier,
      CertifiedDerivedSheafTensoring.{d', u} (X.restrict U.isOpenEmbedding))
    (E : DerivedCategory (OXMod.{u, u} X)) : Prop :=
  ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
    ∀ i : I, (D (U i)).HasFiniteTorDimension ((derivedRestrictModules X (U i)).obj E)

end AlgebraicGeometry.RingedSpace

end
