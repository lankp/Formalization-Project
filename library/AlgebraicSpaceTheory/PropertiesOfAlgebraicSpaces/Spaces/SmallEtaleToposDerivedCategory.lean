/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleToposDerivedCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SpaceDerivedCategory

/-!
# The derived category of modules on the small étale ringed topos

The derived category $D(\mathcal O_X)$ of an algebraic space $X$ is defined with the small étale
ringed site. The derived category of the modules on the small étale ringed topos is the same
category.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleToposDerivedCategory`: the derived category of the modules on
  the small étale ringed topos.
* `AlgebraicGeometry.Space.spaceToToposDerived`: the identity functor between the two forms.

## References

* [Stacks Project, Tag 08GK](https://stacks.math.columbia.edu/tag/08GK)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The abelian structure on the modules on the small étale ringed topos of $X$. It is an
abbreviation, so that it agrees with the instance. -/
abbrev toposModulesAbelian (X : AlgebraicSpaces B S hS) :
    Abelian (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  SheafOfModules.instAbelian _

/-- The standard derived category of the modules on the small étale ringed topos of $X$. It is an
abbreviation, so that it agrees with the instance. -/
abbrev toposHasDerivedCategory (X : AlgebraicSpaces B S hS) :
    @HasDerivedCategory.{u + 1} (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) _
      (toposModulesAbelian X) :=
  @HasDerivedCategory.standard _ _ (toposModulesAbelian X)

/-- The derived category of the modules on the small étale ringed topos of $X$. It is an
abbreviation, so that the triangulated structure is found. -/
abbrev smallEtaleToposDerivedCategory (X : AlgebraicSpaces B S hS) :=
  @DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) _
    (toposModulesAbelian X) (toposHasDerivedCategory X)

/-- The identity functor from $D(\mathcal O_X)$ on the small étale ringed site to $D(\mathcal O_X)$
on the small étale ringed topos. -/
def spaceToToposDerived (X : AlgebraicSpaces B S hS) :
    spaceDerivedCategory B S hS X ⥤ smallEtaleToposDerivedCategory X :=
  𝟭 _

/-- The functor `spaceToToposDerived` is the identity on objects. -/
@[simp]
theorem spaceToToposDerived_obj (X : AlgebraicSpaces B S hS) (E : spaceDerivedCategory B S hS X) :
    (spaceToToposDerived X).obj E = E :=
  rfl

/-- The functor `spaceToToposDerived` is the identity on morphisms. -/
@[simp]
theorem spaceToToposDerived_map (X : AlgebraicSpaces B S hS) {E E' : spaceDerivedCategory B S hS X}
    (φ : E ⟶ E') : (spaceToToposDerived X).map φ = φ :=
  rfl

end AlgebraicGeometry.Space
