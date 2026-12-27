/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
public import FourierMukai.Tags.Attribute

/-!
# Objects of finite flat dimension

The objects of finite flat dimension of the results of [GL26] stated in `Preprints/`.  It holds the
definition only; its API is in `FourierMukai/Perfectness/Characterization.lean`, which imports this
file.

## Main definitions

* `FourierMukai.Perfectness.HasFiniteFlatDimension`: objects of finite flat dimension.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (X : AlgebraicSpaces B S hS) (E : D B S hS X)

/-- **Definition 3.10** (`def:finite_flat_dimension`): an object `E ∈ D_qc(X)` has
**finite flat dimension** if `E ⊗^L A ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`.

Source statement: Let $X$ be an algebraic space. An object $E\in D_{\operatorname{qc}}(X)$ is said
to have \textbf{finite flat dimension} if $E\otimes^{\mathbf{L}} B\in D^b_{\operatorname{qc}}(X)$
for all $B\in D^b_{\operatorname{qc}}(X)$. -/
@[paper GL26 "def:finite_flat_dimension"]
def HasFiniteFlatDimension : Prop :=
  Dqc X E ∧ ∀ A : D B S hS X, Dbqc X A → Dbqc X (tensorObj E A)

variable {X E}

end FourierMukai.Perfectness
