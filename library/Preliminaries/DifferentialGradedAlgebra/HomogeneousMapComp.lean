/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DirectSum
public import Preliminaries.DifferentialGradedAlgebra.Module.DGCategory

/-!
# Composition of a homogeneous map with a homomorphism of differential graded modules

The composites of a homogeneous map of degree `n` between differential graded modules (AxiomMath's
`DifferentialGradedModule.HomogeneousMap`) with homomorphisms of differential graded modules are
homogeneous maps of degree `n`.

## Main definitions

* `DifferentialGradedModule.Hom.compHomogeneousMap`,
  `DifferentialGradedModule.Hom.precompHomogeneousMap`: the composites.

## Main results

* `DifferentialGradedModule.Hom.homogeneousMapDifferential_compHomogeneousMap_val`: the
  differential of the composite is the composite with the differential.
* `DifferentialGradedModule.Hom.homogeneousMapDifferential_precompHomogeneousMap`: the same for
  the composition on the right.

## Tags

differential graded module, homogeneous map
-/

@[expose] public section

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, v} R}
  {L M N : DifferentialGradedModule.{u, v, w} B}

/-- The composite `φ ∘ β` of a homogeneous map `β` of degree `n` with a homomorphism `φ` of
differential graded modules, a homogeneous map of degree `n`. -/
def Hom.compHomogeneousMap (φ : Hom M N) {n : ℤ} (β : HomogeneousMap B L M n) :
    HomogeneousMap B L N n :=
  ⟨φ.toFun ∘ₗ β.1, fun i x hx ↦ φ.map_grading _ _ (β.2.1 i x hx), fun a x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, β.2.2 a x, φ.map_smul]⟩

/-- The underlying linear map of `φ.compHomogeneousMap β` is the composite. -/
@[simp]
theorem Hom.compHomogeneousMap_val (φ : Hom M N) {n : ℤ} (β : HomogeneousMap B L M n) :
    (φ.compHomogeneousMap β).1 = φ.toFun ∘ₗ β.1 :=
  rfl

/-- The differential of the composite of a homogeneous map `f` with a homomorphism `φ` of
differential graded modules is the composite of `φ` with the differential of `f`. -/
theorem Hom.homogeneousMapDifferential_compHomogeneousMap_val (φ : Hom M N) {n : ℤ}
    (f : HomogeneousMap B L M n) :
    (homogeneousMapDifferential B (φ.compHomogeneousMap f)).1 =
      φ.toFun ∘ₗ (homogeneousMapDifferential B f).1 := by
  rw [homogeneousMapDifferential_val, homogeneousMapDifferential_val, compHomogeneousMap_val,
    LinearMap.comp_sub, LinearMap.comp_smul, ← LinearMap.comp_assoc, ← φ.map_d,
    LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- The composite of a closed homogeneous map with a homomorphism of differential graded modules
is closed. -/
theorem Hom.homogeneousMapDifferential_compHomogeneousMap_eq_zero (φ : Hom M N) {n : ℤ}
    {f : HomogeneousMap B L M n} (hf : homogeneousMapDifferential B f = 0) :
    homogeneousMapDifferential B (φ.compHomogeneousMap f) = 0 :=
  Subtype.ext <| by
    rw [φ.homogeneousMapDifferential_compHomogeneousMap_val, hf]
    exact LinearMap.comp_zero _

/-- The composite `β ∘ φ` of a homomorphism `φ` of differential graded modules with a homogeneous
map `β` of degree `n`, a homogeneous map of degree `n`. -/
def Hom.precompHomogeneousMap (φ : Hom L M) {n : ℤ} (β : HomogeneousMap B M N n) :
    HomogeneousMap B L N n :=
  ⟨β.1 ∘ₗ φ.toFun, fun i x hx ↦ β.2.1 i _ (φ.map_grading _ _ hx), fun a x ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, φ.map_smul, β.2.2 a]⟩

/-- The underlying linear map of `φ.precompHomogeneousMap β` is the composite. -/
@[simp]
theorem Hom.precompHomogeneousMap_val (φ : Hom L M) {n : ℤ} (β : HomogeneousMap B M N n) :
    (φ.precompHomogeneousMap β).1 = β.1 ∘ₗ φ.toFun :=
  rfl

/-- The composition with a homomorphism `φ` of differential graded modules on the right commutes
with the differentials of homogeneous maps. -/
theorem Hom.homogeneousMapDifferential_precompHomogeneousMap (φ : Hom L M) {n : ℤ}
    (β : HomogeneousMap B M N n) :
    homogeneousMapDifferential B (φ.precompHomogeneousMap β) =
      φ.precompHomogeneousMap (homogeneousMapDifferential B β) :=
  Subtype.ext <| by
    rw [homogeneousMapDifferential_val, precompHomogeneousMap_val, precompHomogeneousMap_val,
      homogeneousMapDifferential_val, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.comp_assoc,
      LinearMap.comp_assoc, LinearMap.comp_assoc, φ.map_d]

end DifferentialGradedModule
