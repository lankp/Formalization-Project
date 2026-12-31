/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.StalkTensor

/-!
# K-flatness on stalks

## Main definitions

* `AlgebraicGeometry.SheafOfModules.stalkComplex`: the complex of stalks at `x` of a complex of
  sheaves of modules.
* `AlgebraicGeometry.SheafOfModules.KFlatStalkwise`: a complex of sheaves of modules has K-flat
  stalks if its complex of stalks at every point is K-flat.

## References

* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

noncomputable section

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})

/-- The complex of stalks at `x` of a complex of sheaves of modules. -/
def stalkComplex (x : X)
    (K : CochainComplex (SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u,
      u} R)) ℤ) :
    CochainComplex (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R).obj x)) ℤ := by
  letI : (stalkFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).Additive :=
    stalkFunctor_additive (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x
  exact
    ((stalkFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K

/-- A complex of sheaves of modules has K-flat stalks if its complex of stalks at every point is
K-flat. -/
def KFlatStalkwise
    (K : CochainComplex (SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u,
      u} R)) ℤ) :
    Prop :=
  ∀ x : X, CochainComplex.KFlat.{u, u} (stalkComplex R x K)

end AlgebraicGeometry.SheafOfModules

end

end
