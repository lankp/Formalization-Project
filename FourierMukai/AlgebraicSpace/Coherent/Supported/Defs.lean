/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.CoherentAbelian
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportTriangulated

/-!
# The coherent modules supported on a set of points

For an algebraic space `X` and `T ⊆ |X|`, the coherent `𝒪_X`-modules supported on `T` are a Serre
class in `Coh(X)`, so that they form an abelian category.  The API is in
`FourierMukai/AlgebraicSpace/Coherent/Supported.lean`.

## Main definitions

* `FourierMukai.AlgebraicSpace.cohSupported`: the property to be supported on `T`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 4.2.
* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 7.1.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The coherent `𝒪_X`-modules supported on `T ⊆ |X|`, as a property of the objects of `Coh(X)`. -/
def cohSupported (X : AlgebraicSpaces B S hS) (T : Set (Pts X)) :
    ObjectProperty (CoherentModules.{u, u} B S hS X.1 X.2) :=
  (supportedModules B S hS X T).inverseImage (isCoherent.{u, u} B S hS X.1 X.2).ι

/-- The coherent modules supported on `T` are a Serre class in `Coh(X)`. -/
instance isSerreClass_cohSupported {X : AlgebraicSpaces B S hS} (T : Set (Pts X)) :
    (cohSupported X T).IsSerreClass := by
  have := supportedModules_isSerreClass B S hS X T
  unfold cohSupported
  infer_instance

end FourierMukai.AlgebraicSpace
