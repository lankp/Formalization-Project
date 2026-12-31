/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/OverAField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SitesAndSheaves.Density
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MoreOnMorphisms.FppfLocalTarget
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage

/-!
# Fibres over the spectrum of a field

## Main results

* `AlgebraicGeometry.isIso_fiberι_of_isIso_fromSpecResidueField`: if the inclusion of the residue
  field at `y` is an isomorphism, then so is the inclusion of the fibre over `y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If the inclusion `Spec κ(y) ⟶ Y` is an isomorphism, then so is the inclusion of the fibre over
`y`. -/
theorem isIso_fiberι_of_isIso_fromSpecResidueField {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y)
    (hy : IsIso (Y.fromSpecResidueField y)) : IsIso (f.fiberι y) := by
  change IsIso (pullback.fst f (Y.fromSpecResidueField y))
  infer_instance

end AlgebraicGeometry
