/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedApproximation.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedBelowApproximation.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentTriangle.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StructureSheafDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands

/-!
# Shifts and truncations of strictly perfect complexes

Shifts and stupid truncations of strictly perfect complexes are strictly perfect. Let `E` be a
complex and let `T ⟶ E` be a null homotopic morphism which is an isomorphism in degrees `r + 1` and
`r + 2`. Then the cycles of `E` in degree `r` are a retract of `Eʳ`, and so they are a direct
summand of a finite free module if `E` is strictly perfect.

## Main results

* `StrictlyPerfect.isStrictlyPerfect_shift` and `StrictlyPerfect.isStrictlyPerfect_stupidTrunc`.
* `StrictlyPerfect.isStrictlyPerfect_single`: a direct summand of a finite free module, placed in
  one degree, is strictly perfect.
* `CochainComplex.nonempty_retract_cycles_of_homotopy_zero`: the cycles as a retract.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] {T E : CochainComplex C ℤ} (ι : T ⟶ E) (r : ℤ)

/-- Let `ι : T ⟶ E` be a null homotopic morphism of complexes which is an isomorphism in degrees
`r + 1` and `r + 2`. Then the differential `Eʳ ⟶ Zʳ⁺¹(E)` has a section. -/
private theorem exists_section_toCycles (h₁ : IsIso (ι.f (r + 1))) (h₂ : IsIso (ι.f (r + 1 + 1)))
    (h : Homotopy ι 0) :
    ∃ s : E.cycles (r + 1) ⟶ E.X r, s ≫ E.toCycles r (r + 1) = 𝟙 _ := by
  refine ⟨E.iCycles (r + 1) ≫ inv (ι.f (r + 1)) ≫ h.hom (r + 1) r, ?_⟩
  have hι : ι.f (r + 1) = T.d (r + 1) (r + 1 + 1) ≫ h.hom (r + 1 + 1) (r + 1) +
      h.hom (r + 1) r ≫ E.d r (r + 1) := by
    simpa [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel (r + 1) (r + 1 + 1) by simp),
      prevD_eq h.hom (show (ComplexShape.up ℤ).Rel r (r + 1) by simp)] using h.comm (r + 1)
  have hd : inv (ι.f (r + 1)) ≫ T.d (r + 1) (r + 1 + 1) =
      E.d (r + 1) (r + 1 + 1) ≫ inv (ι.f (r + 1 + 1)) := by simp
  have hz : E.iCycles (r + 1) ≫ inv (ι.f (r + 1)) ≫ T.d (r + 1) (r + 1 + 1) = 0 := by
    rw [hd, E.iCycles_d_assoc, zero_comp]
  rw [← cancel_mono (E.iCycles (r + 1)), Category.assoc, Category.assoc, Category.assoc,
    E.toCycles_i, eq_sub_of_add_eq' hι.symm, Preadditive.comp_sub, Preadditive.comp_sub,
    IsIso.inv_hom_id, Category.comp_id, reassoc_of% hz, zero_comp, sub_zero, Category.id_comp]

/-- Let `ι : T ⟶ E` be a null homotopic morphism of complexes which is an isomorphism in degrees
`r + 1` and `r + 2`. Then the cycles of `E` in degree `r` are a retract of `Eʳ`. -/
theorem nonempty_retract_cycles_of_homotopy_zero (h₁ : IsIso (ι.f (r + 1)))
    (h₂ : IsIso (ι.f (r + 1 + 1))) (h : Homotopy ι 0) :
    Nonempty (Retract (E.cycles r) (E.X r)) := by
  obtain ⟨s, hs⟩ := exists_section_toCycles ι r h₁ h₂ h
  have hd : (𝟙 _ - E.toCycles r (r + 1) ≫ s) ≫ E.d r (r + 1) = 0 := by
    rw [← E.toCycles_i r (r + 1), Preadditive.sub_comp, Category.assoc, reassoc_of% hs,
      Category.id_comp, sub_self]
  refine ⟨⟨E.iCycles r, E.liftCycles _ (r + 1) (by simp) hd, ?_⟩⟩
  have hi : E.iCycles r ≫ E.toCycles r (r + 1) = 0 := by
    rw [← cancel_mono (E.iCycles (r + 1)), Category.assoc, E.toCycles_i, E.iCycles_d, zero_comp]
  rw [← cancel_mono (E.iCycles r), Category.assoc, E.liftCycles_i, Preadditive.comp_sub,
    reassoc_of% hi, zero_comp, sub_zero, Category.comp_id, Category.id_comp]

end CochainComplex

namespace StrictlyPerfect

universe u

variable {X : AlgebraicGeometry.RingedSpace.{u, u}} {E : CochainComplex (OXMod.{u, u} X) ℤ}

/-- A shift of a strictly perfect complex is strictly perfect. -/
theorem isStrictlyPerfect_shift (hE : IsStrictlyPerfect E) (n : ℤ) : IsStrictlyPerfect (E⟦n⟧) where
  bounded := hE.bounded.preimage (add_left_injective n).injOn
  directSummand i := hE.directSummand (i + n)

/-- A stupid truncation of a strictly perfect complex is strictly perfect. -/
theorem isStrictlyPerfect_stupidTrunc {ι : Type*} {c : ComplexShape ι} (hE : IsStrictlyPerfect E)
    (e : c.Embedding (ComplexShape.up ℤ)) [e.IsRelIff] : IsStrictlyPerfect (E.stupidTrunc e) := by
  have h (i : ℤ) : IsZero ((E.stupidTrunc e).X i) ∨ Nonempty ((E.stupidTrunc e).X i ≅ E.X i) := by
    by_cases hi : ∃ j, e.f j = i
    · obtain ⟨j, hj⟩ := hi
      exact .inr ⟨E.stupidTruncXIso e hj⟩
    · exact .inl (E.isZero_stupidTrunc_X e i (by simpa using hi))
  refine ⟨hE.bounded.subset fun i hi hz ↦ hi ?_, fun i ↦ ?_⟩
  · exact (h i).elim id fun ⟨φ⟩ ↦ hz.of_iso φ
  · exact (h i).elim isDirectSummandOfFiniteFree_of_isZero fun ⟨φ⟩ ↦
      isDirectSummandOfFiniteFree_of_iso φ (hE.directSummand i)

/-- The complex with a direct summand of a finite free module in one degree and zero elsewhere is
strictly perfect. -/
theorem isStrictlyPerfect_single {A : OXMod.{u, u} X} (hA : IsDirectSummandOfFiniteFree A) (j : ℤ) :
    IsStrictlyPerfect ((HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj A) where
  bounded := (Set.finite_singleton j).subset fun i hi ↦
    not_not.1 fun h ↦ hi (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)
  directSummand i := by
    by_cases h : i = j
    · subst h
      exact isDirectSummandOfFiniteFree_of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i A) hA
    · exact isDirectSummandOfFiniteFree_of_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)

/-- The structure sheaf is a direct summand of a finite free module. -/
theorem isDirectSummandOfFiniteFree_structureModule (X : AlgebraicGeometry.RingedSpace.{u, u}) :
    IsDirectSummandOfFiniteFree (structureModule X) :=
  (isDirectSummandOfFiniteFree_iff_retract _).2 ⟨1, ⟨⟨biproduct.ι (fun _ ↦ structureModule X) 0,
    biproduct.π (fun _ ↦ structureModule X) 0,
    biproduct.ι_π_self (fun _ : Fin 1 ↦ structureModule X) 0⟩⟩⟩

end StrictlyPerfect

end
