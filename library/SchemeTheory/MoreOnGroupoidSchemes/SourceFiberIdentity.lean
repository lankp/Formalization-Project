/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/SourceFiberIdentity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.MoreOnGroupoidSchemes.SliceSituation
import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood
import SchemeTheory.MoreOnMorphisms.Thickenings

/-!
# The identity of an object as a point of the source fibre

## Main definitions

* `AlgebraicGeometry.sourceFiberIdentity`: the identity of `u` as a point of `s⁻¹(u)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- The source of the identity of `u` is `u`. -/
theorem source_identity_apply {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) : G.source.left (G.identity.left u) = u := by
  simpa using congrArg (fun f : G.objects.left ⟶ G.objects.left ↦ f u)
    (identity_left_comp_source_left G)

/-- The identity of `u` as a point of `s⁻¹(u)`. -/
noncomputable def sourceFiberIdentity {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) : G.source.left.fiber u :=
  source_identity_apply G u ▸ G.source.left.asFiber (G.identity.left u)

/-- `sourceFiberIdentity` lies over the identity of `u`. -/
@[simp]
theorem fiberι_sourceFiberIdentity {S : Scheme.{u}} (G : GroupoidScheme S)
    (u : G.objects.left) :
    G.source.left.fiberι u (sourceFiberIdentity G u) = G.identity.left u :=
  DCAG.Flatness.fiberι_cast_asFiber _ _ (source_identity_apply G u)

end AlgebraicGeometry
