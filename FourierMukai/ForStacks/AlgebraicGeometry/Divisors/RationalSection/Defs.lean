/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.CohomologySheaf
public import FourierMukai.Tags.Attribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkColimit

/-!
# Rational sections of a dualizing complex

A dualizing complex $\omega$ of a normal Noetherian scheme has at every generic point $\eta$ exactly
one cohomology sheaf $H^m(\omega)$ with a nonzero stalk.  A rational section of $\omega$ is a
nonzero element of this stalk, for every generic point.

## Main definitions

* `AlgebraicGeometry.RationalSection`: rational sections.
* `AlgebraicGeometry.RationalSection.map`: transport along an isomorphism of complexes.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

@[expose] public noncomputable section

open CategoryTheory
open Stacks.ModuleSkyscraper

universe w u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} [HasDerivedCategory.{w} W.Modules]

/-- **Definition 9.9 (1)** (`def:pairs`), a rational section of a complex $\omega$: at each generic
point $\eta$ of `W` a nonzero element of the stalk of $H^m(\omega)$, for an integer `m` depending on
$\eta$.

Source statement: "A rational section is a nonzero element $s$ of its stalk at $\eta$."

The source fixes a connected component of `W`; here the sections on all components are taken
together.  For a dualizing complex `m` is determined by the component
(`AlgebraicGeometry.RationalSection.existsUnique_degree`). -/
@[paper Lan26m "def:pairs" "(1, rational sections)"]
structure RationalSection (ω : DerivedCategory W.Modules) where
  /-- The degree `m` at `η`. -/
  degree : genericPoints W → ℤ
  /-- The element of the stalk at `η`. -/
  val : ∀ η : genericPoints W, (modulesStalkFunctor W η.1).obj (cohomologySheaf ω (degree η))
  ne_zero : ∀ η, val η ≠ 0

namespace RationalSection

variable {ω ω' : DerivedCategory W.Modules}

/-- Transport along an isomorphism of complexes. -/
def map (φ : ω ≅ ω') (s : RationalSection ω) : RationalSection ω' where
  degree := s.degree
  val η := (modulesStalkFunctor W η.1).map
    ((DerivedCategory.homologyFunctor W.Modules (s.degree η)).map φ.hom) (s.val η)
  ne_zero η h := s.ne_zero η <| LinearEquiv.map_eq_zero_iff ((modulesStalkFunctor W η.1).mapIso
    ((DerivedCategory.homologyFunctor W.Modules (s.degree η)).mapIso φ)).toLinearEquiv |>.1 h

end RationalSection

end AlgebraicGeometry
