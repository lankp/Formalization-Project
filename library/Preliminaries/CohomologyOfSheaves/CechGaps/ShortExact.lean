/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechGaps/ShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Preliminaries.CohomologyOfSheaves.AffineVanishing.Basic
public import Preliminaries.CohomologyOfSheaves.CechGaps.Decode
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Short exactness of the Čech complexes of a short exact sequence

A short complex of abelian presheaves that is short exact on every open occurring in the Čech
complexes of a family of opens gives a short exact sequence of Čech complexes: each term of a Čech
complex is a product of sections over such opens, and a product of short exact sequences of abelian
groups is short exact.

## Main results

* `DCAG.CechGaps.pi_ext`, `DCAG.CechGaps.piMap_π_apply`: the element-level API for a product
  in `AddCommGrpCat`.

## References

* [Stacks Project, Tag 01EU](https://stacks.math.columbia.edu/tag/01EU)
* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u u₂

namespace DCAG.CechGaps

section Products

variable {J : Type u} {A B : J → AddCommGrpCat.{u}}

/-- An element of a product of abelian groups is determined by its components. -/
lemma pi_ext (a b : ToType (∏ᶜ A)) (h : ∀ j, Limits.Pi.π A j a = Limits.Pi.π A j b) : a = b :=
  (Limits.Concrete.productEquiv A).injective
    (funext fun j ↦ by simpa only [Limits.Concrete.productEquiv_apply_apply] using h j)

/-- The components of `Limits.Pi.map p` applied to an element. -/
lemma piMap_π_apply (p : ∀ j, A j ⟶ B j) (a : ToType (∏ᶜ A)) (j : J) :
    Limits.Pi.π B j (Limits.Pi.map p a) = p j (Limits.Pi.π A j a) :=
  (ConcreteCategory.comp_apply _ _ a).symm.trans
    (congrArg (fun h : (∏ᶜ A) ⟶ B j ↦ ConcreteCategory.hom h a) (Limits.Pi.map_π p j) |>.trans
      (ConcreteCategory.comp_apply _ _ a))

end Products

end DCAG.CechGaps
