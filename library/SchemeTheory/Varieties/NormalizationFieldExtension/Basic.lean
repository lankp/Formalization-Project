/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationFieldExtension/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# The morphism of spectra of an extension of rings

For an algebra `K` over a ring `k`, this module names the morphism `Spec K ⟶ Spec k`.

## Main definitions

* `AlgebraicGeometry.specMapAlgebraMap`: the morphism `Spec K ⟶ Spec k` of a `k`-algebra `K`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The morphism `Spec K ⟶ Spec k` given by a `k`-algebra `K`. -/
noncomputable abbrev specMapAlgebraMap (k K : Type u) [CommRing k] [CommRing K]
    [Algebra k K] : Spec (.of K) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

end AlgebraicGeometry
