/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/SpecQuotientInSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import Preliminaries.SetTheory.Monomorphism
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The spectrum of a quotient in a big fppf site

If `Spec R` belongs to a big fppf site, so does `Spec (R ⧸ I)`: `Spec (R ⧸ I) ⟶ Spec R` is a
quasi-compact monomorphism, so the size does not grow.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_specQuotient`: `Spec (R ⧸ I)` belongs to the site.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The closed immersion `Spec (R ⧸ I) ⟶ Spec R`.  It is an abbreviation, so that the lemmas on
`Spec.map` apply. -/
noncomputable abbrev specQuotientMk {R : CommRingCat.{u}} (I : Ideal R) :
    Spec (.of (R ⧸ I)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))

/-- If `Spec R` belongs to a big fppf site, so does `Spec (R ⧸ I)`. -/
theorem BigFppfSite.contains_specQuotient (B : BigFppfSite.{u}) {R : CommRingCat.{u}}
    (hR : B.Contains (Spec R)) (I : Ideal R) :
    B.Contains (Spec (.of (R ⧸ I))) :=
  lt_of_le_of_lt (Scheme.size_le_of_mono_quasiCompact (specQuotientMk I)) hR

end AlgebraicGeometry
