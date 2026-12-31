/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/QuadraticTransformations/
ExceptionalCurveLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver

import Preliminaries.Tags.EgaSgaAttribute

/-!
# The largest open set over which a morphism is an isomorphism

## Main results

* `DCAG.ResolutionOfSurfaces.exists_maximal_isomorphism_open`: there is a largest open set over
  which a given morphism is an isomorphism.

## References

* [Stacks Project, Tag 0C5R](https://stacks.math.columbia.edu/tag/0C5R)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ResolutionOfSurfaces

/-- There is a largest open set over which a given morphism is an isomorphism. -/
@[sga "3 VIB 2.1" "special case"]
theorem exists_maximal_isomorphism_open {X Y : Scheme.{u}} (f : Y ⟶ X) :
    ∃ U : X.Opens, IsGreatest {V : X.Opens | IsIso (f ∣_ V)} U := by
  let U : X.Opens := sSup {V : X.Opens | IsIso (f ∣_ V)}
  refine ⟨U, ?_, fun V hV ↦ le_sSup hV⟩
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme)
  intro x
  obtain ⟨V, hV, hxV⟩ := TopologicalSpace.Opens.mem_sSup.mp x.2
  refine ⟨U.ι ⁻¹ᵁ V, hxV, ?_⟩
  rw [(MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V))]
  change IsIso (f ∣_ U.ι ''ᵁ U.ι ⁻¹ᵁ V)
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.mpr (le_sSup hV)]
  exact hV

end DCAG.ResolutionOfSurfaces
