/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSheafHomShiftedUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomShift
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf

/-!
# The derived internal Hom out of a shift of the structure sheaf

Let `(C, O)` be a ringed site. The functor `RSheafHom(O[n], -)` is the shift by `-n`. So
`RSheafHom(P, -)` is an equivalence for every `P ≅ O[n]`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomShiftedUnitIso`: `RSheafHom(O[n], -) ≅ (-)[-n]`.

## Main results

* `AlgebraicGeometry.RingedSite.isEquivalence_derivedSheafHomBifunctor_obj_of_iso`: the equivalence.

## References

* [Stacks Project, Tag 08DH](https://stacks.math.columbia.edu/tag/08DH)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite DCAG.SheafOfModules.Tensor

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})

/-- The functor `RSheafHom(O[n], -)` is the shift by `-n`. -/
def derivedSheafHomShiftedUnitIso (n : ℤ) :
    (derivedSheafHomBifunctor X).obj (op ((derivedStructureSheaf X)⟦n⟧)) ≅
      shiftFunctor (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) (-n) :=
  NatIso.ofComponents
    (fun L ↦ derivedSheafHomSourceShiftIso X (derivedStructureSheaf X) L n ≪≫
      (shiftFunctor _ (-n)).mapIso (derivedStructureSheafHomIso X L))
    (fun {L L'} ψ ↦ by
      have h := derivedSheafHomSourceShiftIso_hom_naturality X (𝟙 (derivedStructureSheaf X)) ψ n
      simp only [CategoryTheory.Functor.map_id, op_id, NatTrans.id_app, Category.id_comp] at h
      simp only [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, h]
      simp only [Category.assoc, ← Functor.map_comp, derivedStructureSheafHomIso_naturality])

/-- If `P ≅ O[n]`, then `RSheafHom(P, -)` is an equivalence. -/
theorem isEquivalence_derivedSheafHomBifunctor_obj_of_iso
    {P : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (n : ℤ)
    (e : P ≅ (derivedStructureSheaf X)⟦n⟧) :
    ((derivedSheafHomBifunctor X).obj (op P)).IsEquivalence :=
  Functor.isEquivalence_of_iso
    ((derivedSheafHomShiftedUnitIso X n).symm ≪≫ (derivedSheafHomBifunctor X).mapIso e.op)

end AlgebraicGeometry.RingedSite

end
