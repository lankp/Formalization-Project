/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Smooth/Regular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Regular

/-!
# Regularity of schemes smooth over a field

A scheme smooth over a field is regular.

## Main results

* `AlgebraicGeometry.isRegular_of_smooth_over_field`: the statement above.

## References

* [Stacks Project, Tag 056S](https://stacks.math.columbia.edu/tag/056S)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A scheme smooth over a field is regular. -/
@[stacks 056S, ega "IV 17.15.2" "smooth ⇒ regular"]
theorem isRegular_of_smooth_over_field
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] :
    IsRegular X := by
  intro x
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ U.val := by
    rw [← Opens.mem_iSup, iSup_affineOpens_eq_top]
    trivial
  refine ⟨U, hxU, ?_⟩
  have : IsRegularRing Γ(Spec (.of k), ⊤) :=
    IsRegularRing.of_ringEquiv (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let φ := (f.appLE ⊤ U.1 (le_top : U.1 ≤ f ⁻¹ᵁ ⊤)).hom
  let : Algebra Γ(Spec (.of k), ⊤) Γ(X, U.1) := φ.toAlgebra
  have : Algebra.Smooth Γ(Spec (.of k), ⊤) Γ(X, U.1) :=
    (f.smooth_appLE (isAffineOpen_top _) U.2 le_top).toAlgebra
  exact Algebra.isRegularRing_of_smooth Γ(Spec (.of k), ⊤) Γ(X, U.1)

end AlgebraicGeometry
