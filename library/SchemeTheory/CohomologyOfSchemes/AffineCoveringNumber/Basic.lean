/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/AffineCoveringNumber/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCoverVanishing.CoveringNumber
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.Topology.Sheaves.MayerVietoris

/-!
# The affine covering number and cohomological vanishing

The affine covering number of an open subscheme is the least number of affine opens needed to
cover it. If a scheme with affine diagonal is covered by `t` affine open subschemes, then the
cohomology of every quasi-coherent module vanishes in all degrees at least `t`; for a
quasi-compact scheme with affine diagonal this gives vanishing above the affine covering number.
That `X` has affine diagonal is expressed by the diagonal of `terminal.from X` being affine.

## Main definitions

* `minimalAffineCoverCardinality` is the least cardinality of a finite affine open cover of an
  open subscheme.
* `FiniteAffineCoversWithBound` packages chosen finite affine covers of a quasi-compact base and
  of the inverse images of their members along a quasi-compact quasi-separated morphism, and
  `FiniteAffineCoversWithBound.localBound` and `FiniteAffineCoversWithBound.bound` are the local
  and common numerical bounds those covers determine.

## Main results

* `exists_fin_affine_cover_of_isCompact`: a quasi-compact open of a scheme admits a finite affine
  open cover indexed by a `Fin`.

## References

* [Stacks Project, Tag 01X8](https://stacks.math.columbia.edu/tag/01X8)
* [Stacks Project, Tag 01XI](https://stacks.math.columbia.edu/tag/01XI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian Limits Opposite TopologicalSpace
open AlgebraicGeometry

namespace DCAG.AlgebraicGeometry.AffineCoveringNumber

universe w v u

/-! ### The affine covering number -/

/-- The least number of affine opens in a finite affine open cover of `U`; it is zero if `U` has
no finite affine open cover. -/
noncomputable def minimalAffineCoverCardinality {X : Scheme.{u}} (U : X.Opens) : ℕ :=
  sInf {n : ℕ | ∃ V : Fin n → X.Opens, (∀ i, IsAffineOpen (V i)) ∧ iSup V = U}

/-- Chosen finite affine covers for a quasi-compact, quasi-separated morphism over a
quasi-compact base. -/
structure FiniteAffineCoversWithBound where
  /-- The source scheme. -/
  X : Scheme.{u}
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The morphism being covered. -/
  f : X ⟶ S
  /-- The morphism is quasi-compact. -/
  quasiCompact : QuasiCompact f
  /-- The morphism is quasi-separated. -/
  quasiSeparated : QuasiSeparated f
  /-- The base is quasi-compact. -/
  compactSpace : CompactSpace S
  /-- The number of members of the chosen affine cover of the base. -/
  baseCard : ℕ
  /-- The base cover is nonempty. -/
  baseCard_pos : 0 < baseCard
  /-- The chosen affine opens of the base. -/
  baseOpen : Fin baseCard → S.Opens
  /-- Every member of the base cover is affine. -/
  baseOpen_isAffine : ∀ j, IsAffineOpen (baseOpen j)
  /-- The chosen base opens cover the base. -/
  iSup_baseOpen : iSup baseOpen = ⊤
  /-- The number of members covering the inverse image of each base open. -/
  fiberCard : Fin baseCard → ℕ
  /-- The chosen affine opens above each member of the base cover. -/
  fiberOpen : ∀ j, Fin (fiberCard j) → X.Opens
  /-- Every member of every fiber cover is affine. -/
  fiberOpen_isAffine : ∀ j i, IsAffineOpen (fiberOpen j i)
  /-- Above each base open, the chosen fiber opens cover its inverse image. -/
  iSup_fiberOpen : ∀ j, iSup (fiberOpen j) = f ⁻¹ᵁ baseOpen j

namespace FiniteAffineCoversWithBound

/-- The bound attached to one member of the affine cover of the base. -/
noncomputable def localBound (C : FiniteAffineCoversWithBound) (j : Fin C.baseCard) : ℕ :=
  Finset.univ.powerset.sup fun I ↦
    I.card + minimalAffineCoverCardinality
      ((C.f ⁻¹ᵁ C.baseOpen j) ⊓ I.inf fun i ↦ C.fiberOpen j i)

/-- The common bound obtained by taking the maximum of all the local bounds. -/
noncomputable def bound (C : FiniteAffineCoversWithBound) : ℕ :=
  Finset.univ.sup C.localBound

end FiniteAffineCoversWithBound

end DCAG.AlgebraicGeometry.AffineCoveringNumber
