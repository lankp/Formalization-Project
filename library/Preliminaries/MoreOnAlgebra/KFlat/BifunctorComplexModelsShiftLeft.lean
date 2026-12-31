/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BifunctorComplexModelsShiftLeft.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComplexModelsShift

/-!
# The shift on the complexes that are K-flat in the first variable

The functor from the complexes that are K-flat in the first variable to the derived category
commutes with the shift.

## Main results

* `CochainComplex.KFlatBifunctor.kFlatQuotientCompιLeft_commShift`: the identification of the
  left homotopy quotient composed with the inclusion of the left K-flat objects with the inclusion
  of the left K-flat complexes composed with the homotopy quotient is shift-compatible.
* `CochainComplex.KFlatBifunctor.kFlatQuotientCompQIsoAssocLeft`: the left bridge with
  its two reassociations and the lift comparison written out.
* `CochainComplex.KFlatBifunctor.kFlatQuotientCompQIsoLeft_commShift`: the left bridge
  `kFlatQuotientLeft ⋙ kFlatQLeft ≅ kFlatComplexQLeft` is shift-compatible.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- The isomorphism between the functor from left K-flat complexes to left K-flat objects of the
homotopy category, followed by the inclusion, and the quotient functor on left K-flat complexes
commutes with the shift. -/
theorem kFlatQuotientCompιLeft_commShift :
    letI := kFlatQuotientLeftCommShift F
    NatTrans.CommShift ((kFlatObjectsLeft F).liftCompιIso
      ((kFlatComplexesLeft F).ι ⋙ HomotopyCategory.quotient A (ComplexShape.up ℤ))
      (fun K ↦ K.2)).hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]

/-- The isomorphism `kFlatQuotientCompQIsoLeft`, with its associativity isomorphisms written out. -/
def kFlatQuotientCompQIsoAssocLeft :
    kFlatQuotientLeft F ⋙ kFlatQLeft F ≅ kFlatComplexQLeft F :=
  (Functor.associator (kFlatQuotientLeft F) (kFlatObjectsLeft F).ι DerivedCategory.Qh).symm ≪≫
    Functor.isoWhiskerRight ((kFlatObjectsLeft F).liftCompιIso
        ((kFlatComplexesLeft F).ι ⋙ HomotopyCategory.quotient A (ComplexShape.up ℤ))
        (fun K ↦ K.2)) DerivedCategory.Qh ≪≫
      Functor.associator (kFlatComplexesLeft F).ι
          (HomotopyCategory.quotient A (ComplexShape.up ℤ)) DerivedCategory.Qh ≪≫
        Functor.isoWhiskerLeft (kFlatComplexesLeft F).ι (DerivedCategory.quotientCompQhIso A)

omit [HasDerivedCategory B] [HasDerivedCategory D] in
/-- The reassociated left bridge is `kFlatQuotientCompQIsoLeft`: the two associators and the lift
comparison are the identity on every object. -/
theorem kFlatQuotientCompQIsoAssocLeft_eq :
    kFlatQuotientCompQIsoAssocLeft F = kFlatQuotientCompQIsoLeft F := by
  ext K
  have h : ((kFlatObjectsLeft F).liftCompιIso
      ((kFlatComplexesLeft F).ι ⋙ HomotopyCategory.quotient A (ComplexShape.up ℤ))
      (fun K ↦ K.2)).hom.app K = 𝟙 _ := rfl
  simp [kFlatQuotientCompQIsoAssocLeft, kFlatQuotientCompQIsoLeft, h]

omit [HasDerivedCategory B] [HasDerivedCategory D] in
/-- The left bridge `kFlatQuotientLeft ⋙ kFlatQLeft ≅ kFlatComplexQLeft` is
shift-compatible.  Each of the four factors of `kFlatQuotientCompQIsoAssocLeft` is: the two
associators by `CategoryTheory.NatTrans.CommShift.associator`, the lift comparison by
`kFlatQuotientCompιLeft_commShift`, and `DerivedCategory.quotientCompQhIso` by Mathlib. -/
theorem kFlatQuotientCompQIsoLeft_commShift :
    letI := kFlatQuotientLeftCommShift F
    NatTrans.CommShift (kFlatQuotientCompQIsoLeft F).hom ℤ := by
  let := kFlatQuotientLeftCommShift F
  let := kFlatQuotientCompιLeft_commShift F
  let : NatTrans.CommShift (kFlatQuotientCompQIsoAssocLeft F).hom ℤ := by
    unfold kFlatQuotientCompQIsoAssocLeft
    dsimp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  exact NatTrans.commShift_of_eq (congrArg Iso.hom (kFlatQuotientCompQIsoAssocLeft_eq F).symm)

end CochainComplex.KFlatBifunctor

end
