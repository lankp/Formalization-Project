/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Algebraization/CoherentTriple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation

/-!
# Coherent triples on the punctured spectrum and the closed fibre

Let `A` be a local ring and `f ∈ A`. A *coherent triple* for the pair `(A, f)` consists of a
coherent module `F` on the punctured spectrum `Spec A ∖ {𝔪}` on which multiplication by `f` is
injective, a coherent module `F₀` on the closed fibre `Spec (A / fA)`, and an identification of
the two over the punctured closed fibre. Such a triple is the datum from which the Euler
characteristic attached to `(A, f)` is computed.

This file sets up that datum: the three schemes involved, the action of `f` on the sections of a
module over the punctured spectrum, the torsion-freeness condition, and the triple itself.

## Main definitions

* `DCAG.Algebraization.baseScheme`, `DCAG.Algebraization.closedFibre` and
  `DCAG.Algebraization.closedImmersion`: the spectrum of `A`, the spectrum of `A / fA` and the
  closed immersion between them.

## Implementation notes

The punctured spectrum is `DCAG.Divisors.puncturedSpectrum`, the complement of the closed
point, and the punctured closed fibre is its preimage under the closed immersion rather than the
punctured spectrum of `A / fA`; the two agree when `f` lies in the maximal ideal, which is not
assumed here.

The compatibility datum of a triple is an isomorphism of pullbacks along the two routes around
the square

```
Spec(A/fA) ∖ {𝔪}  ⟶  Spec A ∖ {𝔪}
       |                   |
       v                   v
   Spec(A/fA)        ⟶   Spec A
```

phrased with `AlgebraicGeometry.morphismRestrict` for the top horizontal arrow, so that no
choice of pullback has to be made.

Multiplication by `f` is recorded as `IsSMulRegular` on the sections over each open rather than
as injectivity of a morphism of sheaves, because that is the form in which the length
computations downstream consume it.

## References

* [Stacks Project, Tag 0F23](https://stacks.math.columbia.edu/tag/0F23)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace DCAG.Algebraization

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

/-- The spectrum of the base ring. -/
public noncomputable abbrev baseScheme (A : Type u) [CommRing A] : Scheme.{u} :=
  Spec (.of A)

/-- The closed fibre of the base scheme at `f`, the spectrum of `A / fA`. -/
public noncomputable abbrev closedFibre (A : Type u) [CommRing A] (f : A) : Scheme.{u} :=
  Spec (.of (A ⧸ Ideal.span {f}))

/-- The closed immersion of the closed fibre into the base scheme. -/
public noncomputable abbrev closedImmersion (A : Type u) [CommRing A] (f : A) :
    closedFibre A f ⟶ baseScheme A :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {f})))

end DCAG.Algebraization

end
