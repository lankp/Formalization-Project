/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Deformations/DerivedExistenceSupportedVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackSupport
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors

/-!
# Derived pullback along a morphism that misses the support

Let `g : X' ⟶ X` be a morphism of algebraic spaces and `E` an object of the derived category of
modules on `X` whose cohomology is supported on a set `Q` of points.  If the image of `g` is
disjoint from `Q`, the derived pullback of `E` along `g` is zero.

## Main results

* `AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint`: the statement above.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

/-- Let `E` be an object of the derived category of modules on `X` whose cohomology is supported on
`Q`.  The derived pullback of `E` along a morphism whose image is disjoint from `Q` is zero. -/
theorem isZero_smallEtaleDerivedModulePullback_of_disjoint {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {X' X : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    (Q : Set (points B S hS X.1)) (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : CohomologySupportedOn B S hS X.1 X.2 Q E)
    (hdisj : Disjoint (Set.range (pointsMap B S hS X'.1 g.hom)) Q) :
    IsZero ((smallEtaleDerivedModulePullback B S hS g).obj E) := by
  have h := cohomologySupportedOn_smallEtaleDerivedModulePullback g E hE
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  intro i
  exact (supportOfSheaf_eq_empty_iff_isZero B S hS X' _).1
    (Set.eq_empty_of_forall_notMem fun x hx ↦
      Set.disjoint_left.1 hdisj (Set.mem_range_self x) (h i hx))

end AlgebraicGeometry.Space

end
