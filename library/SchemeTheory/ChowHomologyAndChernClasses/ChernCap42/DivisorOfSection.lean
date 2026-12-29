/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ChernCap42/DivisorOfSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.CommRingCat
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.ModulesOnSites.DifferentialsComparisonMap
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits

/-!
# Nonzero sections of an invertible module on an integral scheme

Let `X` be an integral scheme and let `L` be an invertible `𝒪_X`-module. The Stacks Project
computes the Weil divisor of a nonzero global section `s ∈ Γ(X, L)` as the cycle of the zero
scheme of `s` (Tag 02SK), and the first step of that computation is that the canonical
meromorphic image of `s` is a *regular* meromorphic section. This file establishes the
pointwise input to that step: on an integral scheme a nonzero global section of an invertible
module has a nonzero germ at every point, and those germs survive the passage to the sheaf
`𝒦(L)` of meromorphic sections.

The arguments here deliberately avoid Stacks 0B8M — that an invertible module is finite locally
free of rank one — which is not available in this repository (see the implementation notes of
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/InvertibleRankOne.lean`: the
unconditional
direction needs an internal hom for sheaves of modules, which the pinned Mathlib does not have).
What is used instead is the *stalkwise* shadow of 0B8M, which Tag 0B8K and the stalk pairing of
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/FinitePresentationStalk.lean`
already supply: a
trivialization `L ⊗ N ≅ 𝒪_X` has a stalk at every point, exhibiting `L_x` as an invertible
module over the local ring `𝒪_{X,x}`, hence — the Picard group of a local ring being trivial —
free of rank one. That is enough for every statement below; no trivializing open cover is ever
produced.

## Implementation notes

Three different encodings of "the stalk of a sheaf of modules on a scheme" meet here, and the
statements are phrased to keep them apart. `DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk`
  with
`DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule` is the one the stalk pairing of Tag 0B8K
  is stated in;
`DCAG.ModuleStalk.presheafOn` with `DCAG.ModuleStalk.moduleStalk` is the one the stalk of
the sheaf of meromorphic sections is stated in; and Mathlib's own instance on
`AlgebraicGeometry.Scheme.Modules` is what instance search finds. The underlying abelian groups
and germ maps agree definitionally, and the two module structures are *equal* by
`DCAG.SheafOfModules.stalkModule_eq`, which `moduleInvertible_stalk` uses to move between
them. Where instance search cannot bridge the spellings the instances are passed explicitly;
`DCAG.ModuleStalk.moduleStalk` exists for exactly that purpose.

No declaration here carries a `@[stacks]` attribute. The covering set of Tag 02SK is its two
displayed equalities — `div_L(s) = [Z(s)]_{n-1}` in `Z_{n-1}(X)` and `c₁(L) ∩ [X] =
[Z(s)]_{n-1}` in `CH_{n-1}(X)` — and neither can even be stated here, because the divisor cycle
and the first Chern class of Tag 02SJ are not formalized in this repository. Tagging the
auxiliary results below would over-claim the tag.

## References

* [Stacks Project, Tag 02SK](https://stacks.math.columbia.edu/tag/02SK)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
* [Stacks Project, Tag 02OX](https://stacks.math.columbia.edu/tag/02OX)
-/
@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk grpStalk grpGerm ringGerm)
open DCAG.SheafOfModules (tensorPairing stalkPairing)

universe u

namespace DCAG.ChernCap42

/-! ### Sections of an invertible module on an integral scheme -/

variable {X : Scheme.{u}}

/-! ### Torsion-freeness of the stalks -/

/-- The invertibility hypothesis of the Stacks Project's chapter 42 statements, in the spelling that
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne` proves Tag 0B8K for. The
two
predicates are the same by `DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry`. -/
theorem isInvertible_stacks_of_algebraicGeometry (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L :=
  DCAG.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
    ‹AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L›

end DCAG.ChernCap42

end
