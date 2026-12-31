/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.CohomologyOfSchemes.ProjectiveBundle.TrivialNearFibre
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Comparison
public import SchemeTheory.Varieties.AmpleFromAffineNonvanishing.Basic
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection

/-!
# Sections of an invertible module with an inverse of the same kind

Let `P` be an invertible module on an integral scheme `X` whose global functions form a field. If
`P ⊗ j^*P` is trivial for a surjective endomorphism `j` of `X`, then a nonzero section of `P`
trivializes `P` [Mum70, p. 76, (vii)].

## Main results

* `AlgebraicGeometry.nonvanishingLocus_eq_univ_of_isTrivial_tensor`
* `AlgebraicGeometry.subsingleton_sections_of_isTrivial_tensor_pullback`
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open DCAG.SheafOfModules (schemeTensor nonvanishingLocus sectionsOfTop)

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- Let `P ⊗ Q` be trivial on an irreducible scheme whose global functions form a field. If the
loci where the sections `s` of `P` and `t` of `Q` do not vanish are open and nonempty, then `s`
vanishes nowhere. -/
theorem nonvanishingLocus_eq_univ_of_isTrivial_tensor [IrreducibleSpace X]
    (hX : IsField Γ(X, ⊤)) (P Q : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 Q]
    (h : DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatIsSheaf (schemeTensor X P Q))
    (s : Γ(P, ⊤)) (t : Γ(Q, ⊤)) (hs : (DCAG.Ample.nonvanishingLocus P s).Nonempty)
    (ht : (DCAG.Ample.nonvanishingLocus Q t).Nonempty) :
    DCAG.Ample.nonvanishingLocus P s = Set.univ := by
  have (x : X.toRingedSpace) : IsLocalRing
      (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x) :=
    X.isLocalRing x
  let ρ := DCAG.SheafOfModules.tensorSections (X := X.toRingedSpace) P Q (sectionsOfTop P s)
    (sectionsOfTop Q t)
  have hρ : nonvanishingLocus (X := X.toRingedSpace) (schemeTensor X P Q) ρ =
      DCAG.Ample.nonvanishingLocus P s ∩ DCAG.Ample.nonvanishingLocus Q t := by
    rw [← nonvanishingLocus_sectionsOfTop_eq, ← nonvanishingLocus_sectionsOfTop_eq]
    exact DCAG.SheafOfModules.nonvanishingLocus_tensorSections (X := X.toRingedSpace) P Q _ _
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter
    (DCAG.NonvanishingOpen.isOpen_nonvanishingLocus X P s)
    (DCAG.NonvanishingOpen.isOpen_nonvanishingLocus X Q t) hs ht
  have h0 := eval_top_ne_zero_of_mem_nonvanishingLocus (schemeTensor X P Q) ρ (hρ ▸ hx)
  obtain ⟨e⟩ := h
  refine Set.eq_univ_of_forall fun y ↦ (hρ.subset ?_).1
  have hy := DCAG.ProjectiveBundle.mem_nonvanishingLocus_of_iso_unit (schemeTensor X P Q) e hX
    (ρ.eval (op ⊤)) h0 y
  exact (DCAG.SheafOfModules.nonvanishingLocus_sectionsOfTop_eval _ ρ).subset
    ((nonvanishingLocus_sectionsOfTop_eq (schemeTensor X P Q) (ρ.eval (op ⊤))).superset hy)

/-- Let `P` be an invertible module on an integral scheme whose global functions form a field, and
`j` a surjective endomorphism with `P ⊗ j^*P` trivial. If `P` is not trivial, then it has no
nonzero global section. -/
theorem subsingleton_sections_of_isTrivial_tensor_pullback [IsIntegral X]
    (hX : IsField Γ(X, ⊤)) (j : X ⟶ X) [Surjective j] (P : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      ((Scheme.Modules.pullback j).obj P)]
    (hj : DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatIsSheaf
      (schemeTensor X P ((Scheme.Modules.pullback j).obj P)))
    (h : ¬ DCAG.SheafOfModules.IsTrivial X.presheaf X.ringCatIsSheaf P) :
    Subsingleton Γ(P, ⊤) := by
  refine subsingleton_of_forall_eq 0 fun s ↦ by_contra fun hs ↦ h ?_
  have hne := nonempty_nonvanishingLocus_of_ne_zero P s hs
  rw [nonvanishingLocus_sectionsOfTop_eq] at hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, rfl⟩ := j.surjective x
  refine isTrivial_of_nonvanishingLocus_eq_univ P (sectionsOfTop P s) ?_
  rw [nonvanishingLocus_sectionsOfTop_eq]
  exact nonvanishingLocus_eq_univ_of_isTrivial_tensor hX P _ hj s (pullbackGlobalSections j P s)
    ⟨_, hx⟩ ⟨y, DCAG.TwistPullbackPinned.mem_nonvanishingLocus_pullbackGlobalSections j P s hx⟩

end AlgebraicGeometry
