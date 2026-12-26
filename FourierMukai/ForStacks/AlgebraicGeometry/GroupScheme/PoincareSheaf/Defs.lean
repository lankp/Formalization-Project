/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianTorsion.Cube.AssemblyCubeRelation
public import StacksFrontier.AlgebraicGeometry.Picard.DiagonalFibreDivisor

/-!
# The definition of the Poincaré sheaf of a one-dimensional abelian variety

Let `A` be an abelian variety of dimension one over a field, with multiplication `m`, projections
`p₁`, `p₂` of `A × A` and unit `o`.  This file defines the module
`𝒫 = m^*𝒪(o) ⊗ p₁^*𝒪(-o) ⊗ p₂^*𝒪(-o)` on `A × A`; it holds definitions only.

## Main definitions

* `Stacks.Groupoids.mumfordSheaf`: the module `m^*L ⊗ p₁^*N ⊗ p₂^*N`.
* `Stacks.Groupoids.unitIdeal`: the ideal of the unit of a group scheme.
* `Stacks.Groupoids.poincareSheaf`: the module `𝒫`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open Stacks.SheafOfModules (schemeTensor)
open scoped CategoryTheory.MonObj

universe u

namespace Stacks.Groupoids

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

section Mumford

variable (L N : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))

/-- The module `m^*L ⊗ p₁^*N ⊗ p₂^*N` on `A × A`, for modules `L`, `N` on a group scheme `A`. For
`N` a tensor inverse of `L` it is the Mumford bundle of `L`. -/
def mumfordSheaf : SheafOfModules.{u} (structureSheafRing (A ⊗ A).left.toRingedSpace) :=
  schemeTensor (A ⊗ A).left (schemeTensor (A ⊗ A).left (pullbackOver μ[A] L)
    (pullbackOver (fst A A) N)) (pullbackOver (snd A A) N)

end Mumford

/-- The ideal of the unit `o` of a group scheme over a field, a closed point. -/
def unitIdeal : A.left.IdealSheafData := (η[A]).left.ker

/-- **The Poincaré sheaf** `𝒫 = m^*𝒪(o) ⊗ p₁^*𝒪(-o) ⊗ p₂^*𝒪(-o)` on `A × A`, for an abelian variety
`A` of dimension one with unit `o`: the inverse image of the normalized Poincaré sheaf under
`1 × φ_{𝒪(o)}`, where `φ_{𝒪(o)}(a) = t_a^*𝒪(o) ⊗ 𝒪(-o)` is the principal polarization given by the
origin. -/
def poincareSheaf : SheafOfModules.{u} (structureSheafRing (A ⊗ A).left.toRingedSpace) :=
  mumfordSheaf A (Stacks.Divisors.invertibleSheaf' (unitIdeal A))
    (Stacks.Divisors.negativeTwist' (unitIdeal A))

end Stacks.Groupoids
