/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/SupportedCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Topology.Sheaves.Stalks
import Preliminaries.Tags.StacksAttribute

/-!
# Derived objects supported on a subset

An object of the derived category of sheaves of modules on a topological space is supported on a
subset $T$ if the stalks of its cohomology sheaves vanish outside $T$.

## Main definitions

* `AlgebraicGeometry.CohomologySupportedOn`: the cohomology sheaves are supported on $T$.

## Main results

* `AlgebraicGeometry.CohomologySupportedOn.of_iso`: the condition is invariant under isomorphism.

## References

* [Stacks Project, Tag 08DA](https://stacks.math.columbia.edu/tag/08DA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The cohomology sheaves of $E$ have zero stalks outside $T$.  It is reducible so that proofs can
introduce the degree and the point. -/
noncomputable abbrev CohomologySupportedOn {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [HasDerivedCategory (SheafOfModules.{u} O)] (T : Set X)
    (E : DerivedCategory (SheafOfModules.{u} O)) : Prop :=
  ∀ (i : ℤ) (x : X), x ∉ T →
    IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor (SheafOfModules.{u} O) i).obj E).val.presheaf) x)

/-- If the cohomology sheaves of $E$ are supported on $T$ and $E \cong F$, then so are those of $F$.
-/
theorem CohomologySupportedOn.of_iso {X : TopCat.{u}}
    {O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    [HasDerivedCategory (SheafOfModules.{u} O)] {T : Set X}
    {E F : DerivedCategory (SheafOfModules.{u} O)} (hE : CohomologySupportedOn O T E) (e : E ≅ F) :
    CohomologySupportedOn O T F := fun i x hx ↦
  (hE i x hx).of_iso (((SheafOfModules.toSheaf O ⋙ sheafToPresheaf _ _ ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
      ((DerivedCategory.homologyFunctor _ i).mapIso e)).symm)

end AlgebraicGeometry

add_to_stacks 08DA AlgebraicGeometry.CohomologySupportedOn
