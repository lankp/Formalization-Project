/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.LocallyConstant.Basic
public import Preliminaries.Tags.Attribute

/-!
# The shift of a sheaf by a locally constant function

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.levelSet`: the open subscheme $\varsigma^{-1}(i)$.
* `AlgebraicGeometry.Scheme.Modules.locallyConstantShift`: the object $\mathcal{L}[\varsigma]$ of
  $D(Z)$.
* `AlgebraicGeometry.Scheme.Modules.locallyConstantShiftComplex`: the complex in which the
  restriction of the module to each level set stands in the degree given by the function.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance 100000] HasDerivedCategory.standard

variable {Z : Scheme.{u}} (L : Z.Modules) (s : LocallyConstant Z ℤ)

/-- The open subscheme $\varsigma^{-1}(i)$ on which $\varsigma$ is equal to $i$. -/
def levelSet (i : ℤ) : Z.Opens := ⟨s ⁻¹' {i}, s.isLocallyConstant.isOpen_fiber i⟩

/-- The complex $\mathcal{L}[\varsigma]$ with zero differentials, whose term in degree $n$ is the
sheaf $V \mapsto \mathcal{L}(V \cap \varsigma^{-1}(-n))$ of the sections of $\mathcal{L}$ with
support in the open and closed subset $\varsigma^{-1}(-n)$. -/
def locallyConstantShiftComplex : CochainComplex Z.Modules ℤ where
  X n := (pushforward (levelSet s (-n)).ι).obj ((restrictFunctor (levelSet s (-n)).ι).obj L)
  d _ _ := 0

/-- **Notation 3.5 (definition)**.

Source statement: "Let $Z$ be a scheme, $\mathcal{L}$ an $\mathcal{O}_Z$-module, and $\varsigma$ a
locally constant function on $Z$ with integer values. We denote by $\mathcal{L}[\varsigma]$ the
complex of $\mathcal{O}_Z$-modules with zero differentials whose term in degree $-i$ is the
submodule of $\mathcal{L}$ of sections with support in the open and closed subset
$\varsigma^{-1}(i)$ of $Z$."

The object $\mathcal{L}[\varsigma]$ of $D(Z)$. -/
@[paper Lan26n "3.5" "(definition)"]
def locallyConstantShift : DerivedCategory Z.Modules :=
  DerivedCategory.Q.obj (locallyConstantShiftComplex L s)

end AlgebraicGeometry.Scheme.Modules
