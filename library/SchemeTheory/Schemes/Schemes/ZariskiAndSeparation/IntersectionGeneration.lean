/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Schemes/ZariskiAndSeparation/IntersectionGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.TensorProduct.Maps
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of sections as a ring homomorphism

## Main definitions

* `AlgebraicGeometry.sectionsRestrict`: the restriction `Γ(X, U) → Γ(X, V)` for `V ≤ U`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-- The restriction `Γ(X, U) → Γ(X, V)` for `V ≤ U`, as a ring homomorphism.  An abbreviation, so
that lemmas on the presheaf apply. -/
abbrev sectionsRestrict {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

end AlgebraicGeometry
