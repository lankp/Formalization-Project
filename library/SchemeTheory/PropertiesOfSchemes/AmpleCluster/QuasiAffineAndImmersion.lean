/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleCluster/QuasiAffineAndImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.Basic

/-!
# Finite sets in an affine open: quasi-affine schemes and subschemes of affine schemes

## Main results

* `DCAG.AmpleCluster.exists_affineOpen_containing_finite_of_isQuasiAffine`: finitely many points of
  a quasi-affine scheme lie in an affine open ([Stacks, Tag 01ZY], part (1)).
* `DCAG.AmpleCluster.exists_affineOpen_containing_finite_of_immersion_affine`: part (2).

## References

* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.AmpleCluster

/-- A finite set of points of a quasi-affine scheme lies in an affine open ([Stacks, Tag 01ZY (1)]).
-/
@[stacks 01ZY "part (1)"]
theorem exists_affineOpen_containing_finite_of_isQuasiAffine {X : Scheme.{u}} [X.IsQuasiAffine]
    {E : Set X} (hE : E.Finite) : ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ U := by
  obtain ⟨g, haff, hEU, -⟩ :=
    exists_affine_preimage_basicOpen_of_finite X.toSpecΓ hE ⊤ (fun _ _ ↦ trivial)
  exact ⟨_, haff, hEU⟩

/-- A finite set of points of a scheme with an immersion into an affine scheme lies in an affine
open ([Stacks, Tag 01ZY (2)]). -/
@[stacks 01ZY "part (2)"]
theorem exists_affineOpen_containing_finite_of_immersion_affine {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsImmersion i] [IsAffine Y] {E : Set X} (hE : E.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ U := by
  obtain ⟨g, haff, hEV, -⟩ := exists_affine_preimage_basicOpen_of_finite
    (i.coborderRange.ι ≫ Y.isoSpec.hom) (hE.image i.liftCoborder) ⊤ (fun _ _ ↦ trivial)
  exact ⟨i.liftCoborder ⁻¹ᵁ _, haff.preimage i.liftCoborder, fun x hx ↦ hEV ⟨x, hx, rfl⟩⟩

end DCAG.AmpleCluster
