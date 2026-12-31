/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Sheaf/Constant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.Presheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Constant sheaves on a topological space

## Main definitions

* `constantPresheafOnSpace`: the constant presheaf with value `A`.
* `constantSheafOnSpace`: the constant sheaf with value `A`, the sheafification of the constant
  presheaf.

## References

* [Stacks Project, Tag 006W](https://stacks.math.columbia.edu/tag/006W)
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace Opposite

/-- The constant presheaf on `X` with value `A`. -/
@[ega "0 3.6.1",
  sga "3 I 3.1.3" "special case",
  sga "4 IV 13.8" "special case",
  sga "4 IV 2.7.5" "special case",
  sga "4 IV 4.3.4" "special case",
  sga "4 IX 2.0" "partial",
  sga "4 V 7.3.1.6" "special case"]
noncomputable def constantPresheafOnSpace (X : TopCat) (C : Type*) [Category C] (A : C) :
    Presheaf C X :=
  (Functor.const (Opens X)ᵒᵖ).obj A

/-- The constant sheaf on `X` with value `A`, the sheafification of the constant presheaf. -/
@[stacks 006W,
  ega "0 3.6.1" "simple sheaf",
  sga "4 IV 4.3.4" "sheaves on a space",
  sga "4 IV 11.1.5" "special case",
  sga "4 IV 2.7.5" "special case",
  sga "4 IX 2.0" "special case",
  sga "4 Vbis 4.1.0" "partial"]
noncomputable def constantSheafOnSpace (X : TopCat) (C : Type*) [Category C]
    [HasWeakSheafify (Opens.grothendieckTopology X) C] (A : C) :
    Sheaf (Opens.grothendieckTopology X) C :=
  (presheafToSheaf (Opens.grothendieckTopology X) C).obj (constantPresheafOnSpace X C A)
