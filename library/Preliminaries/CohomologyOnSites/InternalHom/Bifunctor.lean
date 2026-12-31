/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/Bifunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality

/-!
# The internal Hom complex as a bifunctor

Let `(C, O)` be a ringed site. The internal Hom complex is a functor

`SheafHom(-, -) : K(O)ᵒᵖ ⥤ K(O) ⥤ K(O)`

on complexes of `O`-modules.

## Main definitions

* `AlgebraicGeometry.RingedSite.sheafHomComplexBifunctor`: this bifunctor.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.SheafOfModules.Tensor Opposite

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

/-- The internal Hom complex as a bifunctor, contravariant in the source and covariant in the
target. -/
def sheafHomComplexBifunctor :
    (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ ⥤
      CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ ⥤
        CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ where
  obj K :=
    { obj := fun M ↦ (sheafHomComplex X K.unop M).obj
      map := fun m ↦ homMap X (𝟙 K.unop) m
      map_id := fun M ↦ homMap_id X K.unop M
      map_comp := fun m m' ↦ by rw [homMap_comp, Category.comp_id] }
  map k :=
    { app := fun M ↦ homMap X k.unop (𝟙 M)
      naturality := fun M M' m ↦ by rw [homMap_comp, homMap_comp]; simp }
  map_id K := NatTrans.ext <| funext fun M ↦ homMap_id X K.unop M
  map_comp k k' := NatTrans.ext <| funext fun M ↦
    ((homMap_comp X k.unop k'.unop (𝟙 M) (𝟙 M)).trans (by rw [Category.comp_id]; rfl)).symm

end AlgebraicGeometry.RingedSite

end
