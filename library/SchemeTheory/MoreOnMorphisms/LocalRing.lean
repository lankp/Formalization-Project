/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/LocalRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.FinTrdeg
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap

/-!
# Cohen–Macaulay local rings and ring homomorphisms

## Main results

* `isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay`: a Noetherian local ring is Cohen–Macaulay
  if and only if it is a maximal Cohen–Macaulay module over itself.
* `isCohenMacaulayLocalRing_iff_of_ringEquiv`: invariance under isomorphisms.
* `Module.depth_eq_depth_self_of_surjective_algebraMap`: the depth of a quotient ring `B` of a local
  ring `A` is the same over `A` and over `B`.
* `isCohenMacaulayLocalRing_iff_depth_eq_ringKrullDim`: such a `B` is Cohen–Macaulay if and only if
  its depth over `A` is its dimension.

## References

* [Stacks Project, Tag 00N8](https://stacks.math.columbia.edu/tag/00N8)
-/

@[expose] public section

open RingTheory.Sequence

/-- A Noetherian local ring is Cohen–Macaulay if and only if it is a maximal Cohen–Macaulay module
over itself. -/
public theorem isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    IsCohenMacaulayLocalRing R ↔ Module.IsMaximalCohenMacaulay R R := by
  rw [isCohenMacaulayLocalRing_iff_isCohenMacaulayModule_self,
    IsCohenMacaulayModule, Module.IsMaximalCohenMacaulay]
  change Module.depthSup R (IsLocalRing.maximalIdeal R) R = Module.supportDim R R ↔ _
  rw [Module.supportDim_self_eq_ringKrullDim, Module.depthSup_eq_iSup,
    Module.depth, ite_eq_right (by simpa using (IsLocalRing.maximalIdeal.isMaximal R).ne_top)]

/-- Being Cohen–Macaulay is invariant under isomorphisms of Noetherian local rings. -/
public theorem isCohenMacaulayLocalRing_iff_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    IsCohenMacaulayLocalRing A ↔ IsCohenMacaulayLocalRing B := by
  rw [isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay A,
    isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay B]
  exact Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv e

/-- For a surjection `A → B` of local rings, the depth of `B` with respect to the maximal ideal is
the same over `A` and over `B`. -/
public theorem Module.depth_eq_depth_self_of_surjective_algebraMap {A B : Type*} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    (hsurj : Function.Surjective (algebraMap A B)) :
    Module.depth A (IsLocalRing.maximalIdeal A) B =
      Module.depth B (IsLocalRing.maximalIdeal B) B := by
  have : IsScalarTower A B B := IsScalarTower.of_algebraMap_eq' rfl
  rw [Module.depth_eq_depth_map_algebraMap (A := A) (B := B) hsurj,
    IsLocalRing.map_maximalIdeal_of_surjective (algebraMap A B) hsurj]

/-- Let `A → B` be a surjection of local rings.  Then `B` is Cohen–Macaulay if and only if its depth
over `A` is its dimension. -/
public theorem isCohenMacaulayLocalRing_iff_depth_eq_ringKrullDim {A B : Type*} [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    (hsurj : Function.Surjective (algebraMap A B)) :
    IsCohenMacaulayLocalRing B ↔
      (Module.depth A (IsLocalRing.maximalIdeal A) B : WithBot ℕ∞) = ringKrullDim B := by
  rw [isCohenMacaulayLocalRing_iff_isMaximalCohenMacaulay,
    Module.depth_eq_depth_self_of_surjective_algebraMap hsurj]
  exact Iff.rfl
