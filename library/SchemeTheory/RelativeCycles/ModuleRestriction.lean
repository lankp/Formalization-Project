/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/ModuleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkLinearEquiv
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap

/-!
# Multiplicities of isomorphic modules

## Main results

* `DCAG.Chow.sheafMultiplicity_eq_of_iso`: isomorphic modules have the same multiplicity at every
  point.

## References

* [Stacks Project, Tag 0H4R](https://stacks.math.columbia.edu/tag/0H4R)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

/-- Isomorphic modules have the same multiplicity at every point. -/
theorem sheafMultiplicity_eq_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) (x : X) :
    sheafMultiplicity M x = sheafMultiplicity N x :=
  let := SheafOfModules.FlatShortExact.stalkModule (X := X.toRingedSpace) M x
  let := SheafOfModules.FlatShortExact.stalkModule (X := X.toRingedSpace) N x
  congrArg (fun n : ℕ∞ ↦ (n.toNat : ℤ))
    (SheafOfModules.FlatShortExact.stalkLinearEquivOfIso e x).length_eq

/-- The map of fibres of a square whose horizontal maps are open immersions is an open immersion. -/
private instance isOpenImmersion_restrictedFiberMap {X S U V : Scheme.{u}} (f : X ⟶ S)
    (fU : U ⟶ V) (j : U ⟶ X) [IsOpenImmersion j] (i : V ⟶ S) [IsOpenImmersion i]
    (h : j ≫ f = fU ≫ i) (t : V) : IsOpenImmersion (restrictedFiberMap f fU j i h t) :=
  restrictedFiberMap_isOpenImmersion f fU j i h t

end DCAG.Chow
