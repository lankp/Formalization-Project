/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Defs

/-!
# The support of a complex of sheaves of modules

The support of an object of the derived category of sheaves of modules on a scheme.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedSupp`: the support of an object $E$ of the derived
  category $D(X)$ of $\mathcal{O}_X$-modules on a scheme $X$: the union of the supports of its
  cohomology sheaves,
  $\operatorname{Supp}(E)=\bigcup_{j\in\mathbb{Z}}\operatorname{Supp}(\mathcal{H}^j(E))$ ([Lan26l,
  §2.2]).

## References

* [Lan26l] Lank, *Local complete intersections are derived invariant*
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

/-- The **support** of an object $E$ of the derived category $D(X)$ of $\mathcal{O}_X$-modules
on a scheme $X$: the union of the supports of its cohomology sheaves,
$\operatorname{Supp}(E)=\bigcup_{j\in\mathbb{Z}}\operatorname{Supp}(\mathcal{H}^j(E))$
([Lan26l, §2.2]). -/
def Modules.derivedSupp {X : Scheme.{u}} (E : DerivedCategory X.Modules) : Set X :=
  ⋃ j : ℤ, SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E)

end AlgebraicGeometry.Scheme
