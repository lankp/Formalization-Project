/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/StrictlyPerfectHomFiniteFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings; a shorter proof of the
splitting `A^{r+1} ≅ A^r ⊕ A`.
-/
module

public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes

/-!
# The two notions of a direct summand of a finite free module

Let `(C, O)` be a ringed site. A direct summand of a finite free `O`-module
(`IsDirectSummandOfFiniteFree`) is a retract of the iterated direct sum `O^r`
(`AlgebraicGeometry.RingedSite.IsFiniteFreeSummand`). So the results on `SheafHom(E, F)` for
complexes `E` of the second kind hold for strictly perfect complexes.

## Main results

* `AlgebraicGeometry.RingedSite.IsDirectSummandOfFiniteFree.isFiniteFreeSummand`
* `AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_isIso_of_isStrictlyPerfect`: for a
  strictly perfect complex `E` the class of `SheafHom(E, F)` is `RSheafHom(E, F)`.

## References

* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u d

namespace AlgebraicGeometry.RingedSite

section Biproduct

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

/-- The splitting `A^{r+1} ≅ A^r ⊕ A`. -/
def biproductFinSuccIso [HasBinaryBiproducts C] (A : C) (r : ℕ) :
    (⨁ fun _ : Fin (r + 1) ↦ A) ≅ (⨁ fun _ : Fin r ↦ A) ⊞ A where
  hom := biproduct.desc fun j ↦ Fin.lastCases biprod.inr
    (fun i ↦ biproduct.ι (fun _ : Fin r ↦ A) i ≫ biprod.inl) j
  inv := biprod.desc (biproduct.desc fun i ↦ biproduct.ι (fun _ : Fin (r + 1) ↦ A) i.castSucc)
    (biproduct.ι (fun _ : Fin (r + 1) ↦ A) (Fin.last r))
  hom_inv_id := biproduct.hom_ext' _ _ fun j ↦ by induction j using Fin.lastCases <;> simp
  inv_hom_id := by
    refine biprod.hom_ext' _ _ (biproduct.hom_ext' _ _ fun i ↦ ?_) ?_ <;> simp

/-- The sum `A^0` is zero. -/
lemma isZero_biproduct_fin_zero (A : C) : IsZero (⨁ fun _ : Fin 0 ↦ A) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i ↦ i.elim0)

end Biproduct

variable (X : RingedSite.{u, u, u})

attribute [local instance] hasFiniteBiproducts_sheafOfModules

/-- The iterated direct sum `O^r` is the direct sum over `Fin r`. -/
def unitPowerIsoBiproduct (r : ℕ) :
    unitPower X r ≅
      ⨁ fun _ : Fin r ↦ SheafOfModules.unit (ringSheaf X.O) := by
  induction r with
  | zero =>
    exact (isZero_zero _).iso
      (isZero_biproduct_fin_zero (SheafOfModules.unit (ringSheaf X.O)))
  | succ r e =>
    exact (biprod.mapIso e (Iso.refl _)).trans
      (biproductFinSuccIso
        (SheafOfModules.unit (ringSheaf X.O)) r).symm

/-- A module is a direct summand of a finite free module if and only if it is a retract of a direct
sum of copies of `O` over some `Fin r`. -/
theorem isFiniteFreeSummand_iff_retract_biproduct
    (M : SheafOfModules.{u} (ringSheaf X.O)) :
    IsFiniteFreeSummand X M ↔ ∃ r : ℕ, Nonempty (Retract M
      (⨁ fun _ : Fin r ↦ SheafOfModules.unit (ringSheaf X.O))) :=
  ⟨fun ⟨r, ⟨ρ⟩⟩ ↦ ⟨r, ⟨ρ.trans (unitPowerIsoBiproduct X r).retract⟩⟩,
    fun ⟨r, ⟨ρ⟩⟩ ↦ ⟨r, ⟨ρ.trans (unitPowerIsoBiproduct X r).symm.retract⟩⟩⟩

/-- A retract of the free module on a finite set is a direct summand of `O^r`. -/
theorem isFiniteFreeSummand_of_retract_free
    [HasWeakSheafify X.J AddCommGrpCat.{u}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M : SheafOfModules.{u} (ringSheaf X.O)} (I : Type u) [Finite I]
    (ρ : Retract M (SheafOfModules.free (R := ringSheaf X.O) I)) :
    IsFiniteFreeSummand X M := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have hfree : SheafOfModules.free (R := ringSheaf X.O) I ≅
      ⨁ fun _ : Fin r ↦ SheafOfModules.unit (ringSheaf X.O) :=
    (IsColimit.coconePointUniqueUpToIso
        (SheafOfModules.isColimitFreeCofan (R := ringSheaf X.O) I)
        (biproduct.isColimit fun _ : I ↦
          SheafOfModules.unit (ringSheaf X.O))).trans
      (biproduct.whiskerEquiv
        (f := fun _ : I ↦ SheafOfModules.unit (ringSheaf X.O))
        (g := fun _ : Fin r ↦ SheafOfModules.unit (ringSheaf X.O))
        e fun _ ↦ Iso.refl _)
  exact (isFiniteFreeSummand_iff_retract_biproduct X M).2 ⟨r, ⟨ρ.trans hfree.retract⟩⟩

/-- A direct summand of a finite free module is one in the sense of `IsFiniteFreeSummand`. -/
theorem IsDirectSummandOfFiniteFree.isFiniteFreeSummand
    [HasWeakSheafify X.J AddCommGrpCat.{u}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M : SheafOfModules.{u} (ringSheaf X.O)}
    (hM : IsDirectSummandOfFiniteFree (ringSheaf X.O) M) :
    IsFiniteFreeSummand X M := by
  obtain ⟨n, i, r, hir⟩ :=
    (isDirectSummandOfFiniteFree_iff_free (ringSheaf X.O) M).1 hM
  exact isFiniteFreeSummand_of_retract_free X (ULift.{u} (Fin n)) ⟨i, r, hir⟩

variable
  [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For a strictly perfect complex `E` the class of `SheafHom(E, F)` is `RSheafHom(E, F)`. -/
theorem strictlyPerfectHomComparison_isIso_of_isStrictlyPerfect
    [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]
    (D : DerivedInternalHom.{u, d} X)
    (E F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hE : IsStrictlyPerfect (ringSheaf X.O) E) :
    IsIso (strictlyPerfectHomComparison X D E F) :=
  strictlyPerfectHomComparison_isIso X D E F hE.bounded
    (fun i ↦ IsDirectSummandOfFiniteFree.isFiniteFreeSummand X (hE.termDirectSummand i))

end AlgebraicGeometry.RingedSite

end
