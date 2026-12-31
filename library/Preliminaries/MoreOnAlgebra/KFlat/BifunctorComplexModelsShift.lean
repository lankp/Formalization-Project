/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BifunctorComplexModelsShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorShift

/-!
# The shift on K-flat complexes

The shift of a K-flat complex is K-flat.  The functor from the K-flat complexes to the K-flat
objects of the homotopy category commutes with the shift and is essentially surjective.

## Main results

* `CochainComplex.KFlatBifunctor.kFlatComplexes_isStableUnderShift` and
  `kFlatComplexesLeft_isStableUnderShift`: a shift of a K-flat cochain complex is K-flat,
  so `CategoryTheory.ObjectProperty.hasShift` puts a shift on the category of K-flat complexes.
* `CochainComplex.KFlatBifunctor.kFlatQuotientCommShift` (and the left mirror): the homotopy
  quotient from the K-flat complexes to the K-flat objects commutes with the shift.
* `CochainComplex.KFlatBifunctor.kFlatQuotient_essSurj` (and the left mirror): it is
  essentially surjective.
* `CochainComplex.KFlatBifunctor.kFlatQuotientCompQIso_commShift`: the bridge
  `kFlatQuotient ⋙ kFlatQ ≅ kFlatComplexQ` is shift-compatible.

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

/-! ### The shift on the K-flat complexes -/

/-- A shift of a K-flat cochain complex is K-flat.  This is
`kFlatObjects_isStableUnderShift` at the homotopy class of the complex, crossed back along
`HomotopyCategory.shift_quotient_obj`. -/
instance kFlatComplexes_isStableUnderShift : (kFlatComplexes F).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK ↦ by
    have h := (kFlatObjects F).le_shift n
      ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj K) hK
    rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj] at h
    exact h⟩

/-- A shift of a left K-flat cochain complex is left K-flat, the mirror in the first
variable of `F`. -/
instance kFlatComplexesLeft_isStableUnderShift : (kFlatComplexesLeft F).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun K hK ↦ by
    have h := (kFlatObjectsLeft F).le_shift n
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) hK
    rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj] at h
    exact h⟩

/-! ### The homotopy quotient from the K-flat complexes to the K-flat objects -/

/-- The homotopy quotient from the K-flat complexes to the K-flat objects commutes with the
shift.  It is `CategoryTheory.ObjectProperty.lift` of the inclusion followed by the homotopy
quotient, and `CategoryTheory.Functor.CommShift.ofComp` transports the datum of that composite
through the fully faithful inclusion of the K-flat objects.  Seated by name: the `hF`
side-condition argument of `CategoryTheory.ObjectProperty.lift` blocks the keyed match on
Mathlib's instance. -/
@[instance_reducible]
def kFlatQuotientCommShift : (kFlatQuotient F).CommShift ℤ :=
  Functor.CommShift.ofComp ((kFlatObjects F).liftCompιIso
    ((kFlatComplexes F).ι ⋙ HomotopyCategory.quotient B (ComplexShape.up ℤ))
    (fun K ↦ K.2)) ℤ

/-- The functor from the left K-flat complexes to the left K-flat objects of `K(A)` commutes with
the shift. -/
@[instance_reducible]
def kFlatQuotientLeftCommShift : (kFlatQuotientLeft F).CommShift ℤ :=
  Functor.CommShift.ofComp ((kFlatObjectsLeft F).liftCompιIso
    ((kFlatComplexesLeft F).ι ⋙ HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (fun K ↦ K.2)) ℤ

/-- The identification of the homotopy quotient composed with the inclusion of the K-flat
objects with the inclusion of the K-flat complexes composed with the homotopy quotient is
shift-compatible, by `CategoryTheory.Functor.CommShift.ofComp_compatibility`. -/
theorem kFlatQuotientCompι_commShift :
    letI := kFlatQuotientCommShift F
    NatTrans.CommShift ((kFlatObjects F).liftCompιIso
      ((kFlatComplexes F).ι ⋙ HomotopyCategory.quotient B (ComplexShape.up ℤ))
      (fun K ↦ K.2)).hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

/-- The homotopy quotient from the K-flat complexes to the K-flat objects is essentially
surjective. -/
instance kFlatQuotient_essSurj : (kFlatQuotient F).EssSurj where
  mem_essImage M := ⟨⟨M.obj.as, M.property⟩, ⟨Iso.refl _⟩⟩

/-- The functor from the left K-flat complexes to the left K-flat objects of `K(A)` is essentially
surjective. -/
instance kFlatQuotientLeft_essSurj : (kFlatQuotientLeft F).EssSurj where
  mem_essImage M := ⟨⟨M.obj.as, M.property⟩, ⟨Iso.refl _⟩⟩

/-! ### The bridge to the derived category -/

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]

/-- `kFlatQuotientCompQIso` with its two reassociations and the lift comparison written out, so
that every junction matches a factor whose shift compatibility is an instance. -/
def kFlatQuotientCompQIsoAssoc :
    kFlatQuotient F ⋙ kFlatQ F ≅ kFlatComplexQ F :=
  (Functor.associator (kFlatQuotient F) (kFlatObjects F).ι DerivedCategory.Qh).symm ≪≫
    Functor.isoWhiskerRight ((kFlatObjects F).liftCompιIso
        ((kFlatComplexes F).ι ⋙ HomotopyCategory.quotient B (ComplexShape.up ℤ))
        (fun K ↦ K.2)) DerivedCategory.Qh ≪≫
      Functor.associator (kFlatComplexes F).ι
          (HomotopyCategory.quotient B (ComplexShape.up ℤ)) DerivedCategory.Qh ≪≫
        Functor.isoWhiskerLeft (kFlatComplexes F).ι (DerivedCategory.quotientCompQhIso B)

omit [HasDerivedCategory A] [HasDerivedCategory D] in
/-- The reassociated bridge is `kFlatQuotientCompQIso`: the two associators and the lift
comparison are the identity on every object. -/
theorem kFlatQuotientCompQIsoAssoc_eq :
    kFlatQuotientCompQIsoAssoc F = kFlatQuotientCompQIso F := by
  ext K
  have h : ((kFlatObjects F).liftCompιIso
      ((kFlatComplexes F).ι ⋙ HomotopyCategory.quotient B (ComplexShape.up ℤ))
      (fun K ↦ K.2)).hom.app K = 𝟙 _ := rfl
  simp [kFlatQuotientCompQIsoAssoc, kFlatQuotientCompQIso, h]

omit [HasDerivedCategory A] [HasDerivedCategory D] in
/-- The bridge `kFlatQuotient ⋙ kFlatQ ≅ kFlatComplexQ` is shift-compatible.  Each of the
four factors of `kFlatQuotientCompQIsoAssoc` is: the two associators by
`CategoryTheory.NatTrans.CommShift.associator`, the lift comparison by
`kFlatQuotientCompι_commShift`, and `DerivedCategory.quotientCompQhIso` by Mathlib. -/
theorem kFlatQuotientCompQIso_commShift :
    letI := kFlatQuotientCommShift F
    NatTrans.CommShift (kFlatQuotientCompQIso F).hom ℤ := by
  let := kFlatQuotientCommShift F
  let := kFlatQuotientCompι_commShift F
  let : NatTrans.CommShift (kFlatQuotientCompQIsoAssoc F).hom ℤ := by
    unfold kFlatQuotientCompQIsoAssoc
    dsimp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  exact NatTrans.commShift_of_eq (congrArg Iso.hom (kFlatQuotientCompQIsoAssoc_eq F).symm)

end CochainComplex.KFlatBifunctor

end
