/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/FiberMaximalSpectrum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Affine.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Localization.Integral

/-!
# The points of an affine open subscheme and their prime ideals

Sending a point of an affine open subscheme `U` to its prime ideal in `Γ(Z, U)` is a bijection onto
the prime spectrum.

* `AlgebraicGeometry.IsAffineOpen.primeIdealOf_injective`
* `AlgebraicGeometry.IsAffineOpen.primeIdealOf_surjective`
-/

@[expose] public noncomputable section

universe u

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry

/-- A point of an affine open is determined by the prime ideal of the sections it cuts out. -/
lemma IsAffineOpen.primeIdealOf_injective {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U) :
    Function.Injective hU.primeIdealOf := fun z z' h ↦
  Subtype.ext (((hU.fromSpec_primeIdealOf z).symm.trans (congrArg hU.fromSpec h)).trans
    (hU.fromSpec_primeIdealOf z'))

/-- Every prime ideal of the sections over an affine open is cut out by a point of it. -/
lemma IsAffineOpen.primeIdealOf_surjective {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U) :
    Function.Surjective hU.primeIdealOf :=
  (Scheme.homeoOfIso hU.isoSpec).surjective

end AlgebraicGeometry

end
