/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/ChangeOfRings/ExtendScalarsRingIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extension of scalars of the ring itself

## Main definitions

* `RingHom.extendScalarsRingIso`: the extension of scalars of `R` along `R →+* S` is `S`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace RingHom

/-- The extension of scalars of `R` along a ring map `φ : R →+* S` is isomorphic to `S`. -/
def extendScalarsRingIso {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    (ModuleCat.extendScalars φ).obj (ModuleCat.of R R) ≅ ModuleCat.of S S := by
  let := φ.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso

end RingHom
