/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/OpensSheafificationInstances.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Sheafification on the opens of a scheme

The site of opens of a scheme is essentially small. So presheaves of abelian groups on it have
sheafifications, and the weak equivalences are the locally bijective maps. Both are local instances:
a module that needs them says so by `attribute [local instance]`.

## Main results

* `DCAG.OpensSheafification.hasSheafifyOpens`: presheaves of abelian groups have sheafifications.
* `DCAG.OpensSheafification.wEqualsLocallyBijectiveOpens`: the weak equivalences are the locally
  bijective maps.
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.OpensSheafification

/-- Presheaves of abelian groups on the opens of a scheme have sheafifications. -/
noncomputable local instance hasSheafifyOpens (X : Scheme.{u}) :
    HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

/-- The weak equivalences of presheaves of abelian groups on the opens of a scheme are the locally
bijective maps. -/
noncomputable local instance wEqualsLocallyBijectiveOpens (X : Scheme.{u}) :
    (Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

end DCAG.OpensSheafification

end
