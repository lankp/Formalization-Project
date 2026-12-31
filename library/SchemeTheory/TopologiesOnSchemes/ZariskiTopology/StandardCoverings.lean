/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/ZariskiTopology/StandardCoverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.Tags.StacksAttribute

/-!
# Standard Zariski coverings

## Main definitions

* `AlgebraicGeometry.IsStandardZariskiCovering`: a finite covering of an affine scheme by standard
  opens.

## References

* [Stacks Project, Tag 020R](https://stacks.math.columbia.edu/tag/020R)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- A Zariski covering of an affine scheme `T` is standard if it is finite and every member is a
standard open `D(f)` of `T`.  It is an abbreviation, so that a proof is a pair. -/
@[stacks 020R]
abbrev IsStandardZariskiCovering {T : Scheme.{u}} [IsAffine T]
    (𝒰 : T.Cover.{v} Scheme.zariskiPrecoverage) : Prop :=
  Finite 𝒰.I₀ ∧ ∀ j, ∃ f : Γ(T, ⊤), ∃ e : 𝒰.X j ≅ (T.basicOpen f).toScheme,
    𝒰.f j = e.hom ≫ (T.basicOpen f).ι

end AlgebraicGeometry
