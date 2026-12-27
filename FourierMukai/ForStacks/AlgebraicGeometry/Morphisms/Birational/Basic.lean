/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.Defs
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.QuadraticTransformations.ExceptionalCurveLocus

/-!
# Properties of the isomorphism locus and the exceptional locus of a morphism

## Main results

* `AlgebraicGeometry.Scheme.Hom.isGreatest_isoOpen`: $U_h$ is the largest open subset of the target
  over which `h` is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.IsExceptionalPoint.closure_subset`: an exceptional prime divisor is
  contained in the exceptional locus.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.4 (1) and
  Lemma 9.6.
* [Stacks Project, Tag 0BFP](https://stacks.math.columbia.edu/tag/0BFP)
-/

public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Y W : Scheme.{u}} (h : Y ⟶ W)

/-- $U_h$ is the largest open subset over which `h` is an isomorphism.  AxiomMath's
`Stacks.ResolutionOfSurfaces.exists_maximal_isomorphism_open` says that there is a largest one. -/
theorem isGreatest_isoOpen : IsGreatest {U : W.Opens | IsIso (h ∣_ U)} h.isoOpen := by
  obtain ⟨U, hU⟩ := Stacks.ResolutionOfSurfaces.exists_maximal_isomorphism_open h
  rwa [isoOpen, hU.isLUB.sSup_eq]

instance isIso_morphismRestrict_isoOpen : IsIso (h ∣_ h.isoOpen) := h.isGreatest_isoOpen.1

/-- A point lies in $U_h$ if and only if `h` is an isomorphism over a neighbourhood of it. -/
theorem mem_isoOpen_iff {w : W} : w ∈ h.isoOpen ↔ ∃ U : W.Opens, w ∈ U ∧ IsIso (h ∣_ U) :=
  ⟨fun hw ↦ ⟨_, hw, inferInstance⟩, fun ⟨_, hw, hU⟩ ↦ h.isGreatest_isoOpen.2 hU hw⟩

/-- A point lies in the exceptional locus if and only if its image is outside $U_h$. -/
@[simp]
theorem mem_exceptionalLocus_iff {y : Y} : y ∈ h.exceptionalLocus ↔ h y ∉ h.isoOpen := Iff.rfl

variable {h}

/-- A point of an exceptional prime divisor lies in the exceptional locus: an exceptional prime
divisor is contained in $\operatorname{Exc}(h)$, which is closed. -/
theorem IsExceptionalPoint.closure_subset {y : Y} (hy : h.IsExceptionalPoint y) :
    closure {y} ⊆ (h.exceptionalLocus : Set Y) :=
  h.exceptionalLocus.isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 hy.2)

end AlgebraicGeometry.Scheme.Hom
