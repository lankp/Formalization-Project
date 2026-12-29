/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
import Preliminaries.Tags.Attribute

/-!
# Finite flat dimension

Objects of the derived category of an algebraic space of finite flat dimension.

## Main definitions

* `Perfectness.HasFiniteFlatDimension`: Definition 3.10 (`def:finite_flat_dimension`): an object `E
  ∈ D_qc(X)` has finite flat dimension if `E ⊗^L A ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`.

## References

* [GL26] Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)
    (E : D B S hS X)

namespace DCAG.Perfectness

/-- **Definition 3.10** (`def:finite_flat_dimension`): an object `E ∈ D_qc(X)` has
**finite flat dimension** if `E ⊗^L A ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`.

Source statement: Let $X$ be an algebraic space. An object $E\in D_{\operatorname{qc}}(X)$ is said
to have \textbf{finite flat dimension} if $E\otimes^{\mathbf{L}} B\in D^b_{\operatorname{qc}}(X)$
for all $B\in D^b_{\operatorname{qc}}(X)$. -/
@[paper GL26 "def:finite_flat_dimension"]
def HasFiniteFlatDimension : Prop :=
  Dqc X E ∧ ∀ A : D B S hS X, Dbqc X A → Dbqc X (tensorObj E A)

end DCAG.Perfectness
