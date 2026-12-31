/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/KoszulBraiding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Preliminaries.DerivedCategories.KoszulSymmetric

/-!
# The Koszul symmetry on complexes of modules

Let `R` be a commutative ring.  The tensor product of complexes of `R`-modules is symmetric: on the
summand `K^p ⊗ L^q` the braiding is the symmetry of `R`-modules times the sign `(-1)^(p q)`.  This
is `CochainComplex.symmetricCategory` for `R`-modules.

## Main definitions

* `CochainComplex.Koszul.koszulSymmetric`: the symmetric monoidal structure.

## Main results

* `CochainComplex.Koszul.koszulSymmetric_braiding_ιTensorObj`: the braiding on a summand
  `K^p ⊗ L^q`.  It determines the braiding.

## Implementation notes

The structure is not an instance: it fixes a convention for signs, and a file that uses it says so.

## References

* [Stacks Project, Tag 0FNI](https://stacks.math.columbia.edu/tag/0FNI)
* [Stacks Project, Tag 0GWR](https://stacks.math.columbia.edu/tag/0GWR)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

namespace CochainComplex.Koszul

/-- The symmetric monoidal structure on complexes of `R`-modules with the Koszul sign `(-1)^(p q)`
on the summand `K^p ⊗ L^q`. -/
@[no_expose, instance_reducible]
noncomputable def koszulSymmetric (R : Type u) [CommRing R] :
    SymmetricCategory (CochainComplex (ModuleCat R) ℤ) :=
  symmetricCategory (ModuleCat R)

/-- On the summand `K^p ⊗ L^q` the braiding of `CochainComplex.Koszul.koszulSymmetric` is the
symmetry `K^p ⊗ L^q ≅ L^q ⊗ K^p` of `R`-modules times `(-1)^(p q)`. -/
theorem koszulSymmetric_braiding_ιTensorObj
    (R : Type u) [CommRing R] (K L : CochainComplex (ModuleCat R) ℤ) (p q n : ℤ)
    (h : p + q = n) :
    HomologicalComplex.ιTensorObj K L p q n h ≫
        ((koszulSymmetric R).toBraidedCategory.braiding K L).hom.f n =
      ((p * q).negOnePow : ℤˣ) •
        ((β_ (K.X p) (L.X q)).hom ≫
          HomologicalComplex.ιTensorObj L K q p n (by simpa [add_comm] using h)) :=
  ιTensorObj_koszulBraiding K L p q n h

end CochainComplex.Koszul
