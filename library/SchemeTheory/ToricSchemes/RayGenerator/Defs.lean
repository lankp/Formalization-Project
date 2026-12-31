/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Preliminaries.Tags.Attribute

/-!
# Ray generators of a rational cone

## Main definitions

* `DCAG.Toric.IsRayGenerator`: the ray generators of a cone.
* `DCAG.Toric.positiveCharacters`: the elements of `M` that are at least `1` on every ray
  generator.
-/

@[expose] public section

open Module PointedCone
open scoped TensorProduct

namespace DCAG.Toric

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : Type*} [AddCommGroup M]

/-- **Definition 5.3**, ray generators: an element `w` of the lattice $\mathrm{Hom}(M, ℤ)$ is a ray
generator of the cone `σ` if the ray through `w` is a face of `σ` of dimension one, and `w`
generates the semigroup of the lattice points on this ray.

Source statement: "A ray of a cone $\sigma$ is a face of $\sigma$ of dimension one. [...] the points
of $\operatorname{X}_\ast(T)$ on a ray of $\sigma$ form a semigroup with a unique generator $w$.
These elements $w$ are the ray generators of $\sigma$." -/
@[paper Lan26n "5.3" "ray generators"]
structure IsRayGenerator (σ : PointedCone K (K ⊗[ℤ] Dual ℤ M)) (w : Dual ℤ M) : Prop where
  /-- The ray has dimension one. -/
  ne_zero : w ≠ 0
  /-- The ray is a face of the cone. -/
  isFaceOf : (hull K {(1 : K) ⊗ₜ[ℤ] w}).IsFaceOf σ
  /-- The lattice points of the ray are the multiples of `w`. -/
  exists_eq_nsmul (v : Dual ℤ M) : (1 : K) ⊗ₜ[ℤ] v ∈ hull K {(1 : K) ⊗ₜ[ℤ] w} → ∃ n : ℕ, v = n • w

variable {σ : PointedCone K (K ⊗[ℤ] Dual ℤ M)}

/-- **Notation 5.4**, the characters in the interior of the dual cone: the set of the elements `u`
of `M` with $⟨u, w⟩ ≥ 1$ for all ray generators `w` of the cone `σ`.

Source statement: "For a cone $\sigma$, we set [...] $\operatorname{X}^\ast(T)^+_\sigma :=
\{ u \in \operatorname{X}^\ast(T) : \langle u, w \rangle \geq 1
\textrm{ for all ray generators } w \textrm{ of } \sigma \}$." -/
@[paper Lan26n "5.4" "the interior characters"]
def positiveCharacters (σ : PointedCone K (K ⊗[ℤ] Dual ℤ M)) : Set M :=
  {u | ∀ w, IsRayGenerator σ w → 1 ≤ w u}

end DCAG.Toric
