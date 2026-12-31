/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/RightOrthogonalAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DualOrthogonal
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyLifting
public import Preliminaries.DifferentialGradedAlgebra.Module.PropertyI
public import Preliminaries.Tags.StacksAttribute

/-!
# Modules with property (I) have no maps from acyclic modules in `K(A)`

If `I` has property (I) and `N` is acyclic, then `Hom_{K(A)}(N, I) = 0`.

## Main results

* `DifferentialGradedModule.rightOrthogonal_acyclic_productDualShifts`: the case of `∏ᵢ A^∨[kᵢ]`.
* `DifferentialGradedModule.rightOrthogonal_acyclic_of_propertyI`: the general case.

## References

* [Stacks Project, Tag 09KS](https://stacks.math.columbia.edu/tag/09KS)
-/

@[expose] public noncomputable section

open CategoryTheory DifferentialGraded MulOpposite
open scoped DirectSum

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra R}

section ProductDualShifts

variable {ι : Type u} [DecidableEq ι] (k : ι → ℤ)

/-- The left differential graded module whose dual is `∏ᵢ A^∨[kᵢ]`. -/
private abbrev base (A : DifferentialGradedAlgebra R) : LeftModule A :=
  LeftModule.directSumShifts A fun i ↦ -k i

/-- An element of `⨁ᵢ A[-kᵢ]` as a family of elements of `A`. -/
private abbrev toSum (z : (base k A).M) : ⨁ _ : ι, A.A := z

/-- The inclusion of the `i`-th summand. -/
private abbrev inc (i : ι) : A.A →+ (⨁ _ : ι, A.A) := DirectSum.of (fun _ : ι ↦ A.A) i

/-- The inclusion is `A`-linear. -/
private theorem smul_inc (a : A.A) (i : ι) (b : A.A) :
    a • inc (ι := ι) (A := A) i b = inc (ι := ι) (A := A) i (a * b) := by
  exact (DFinsupp.single_smul (ι := ι) (β := fun _ ↦ A.A) (i := i) a b).symm

/-- The inclusion is `R`-linear. -/
private theorem rsmul_inc (r : R) (i : ι) (b : A.A) :
    r • inc (ι := ι) (A := A) i b = inc (ι := ι) (A := A) i (r • b) := by
  exact (DFinsupp.single_smul (ι := ι) (β := fun _ ↦ A.A) (i := i) r b).symm

/-- The inclusion commutes with the differentials. -/
private theorem d_inc (i : ι) (a : A.A) :
    toSum k ((base k A).d (inc (ι := ι) (A := A) i a)) = inc (ι := ι) (A := A) i (A.d a) := by
  exact DFinsupp.mapRange_single (hf := fun _ ↦ map_zero A.d)

/-- The inclusion of the `i`-th summand raises the degree by `kᵢ`. -/
private theorem inc_mem (i : ι) {p : ℤ} {a : A.A} (ha : a ∈ A.grading p) :
    inc (ι := ι) (A := A) i a ∈ (base k A).grading (p + k i) := by
  rw [LeftModule.mem_directSumShifts_grading]
  intro j
  by_cases h : j = i
  · subst h
    rw [DirectSum.of_eq_same, show p + k j + -k j = p by ring]
    exact ha
  · rw [DirectSum.of_eq_of_ne _ _ _ h]
    exact zero_mem _

/-- A character of `⨁ᵢ A` that is zero on the components of `z` is zero on `z`. -/
private theorem apply_eq_zero_of_inc (l : CharacterModule (base k A).M) (z : (base k A).M)
    (h : ∀ i : ι, l (inc (ι := ι) (A := A) i (toSum k z i)) = 0) : l z = 0 := by
  classical
  exact (congrArg l (DirectSum.sum_support_of (toSum k z)).symm).trans
    ((map_sum l _ _).trans (Finset.sum_eq_zero fun i _ ↦ h i))

/-- The restriction of a character of `⨁ᵢ A` to the `i`-th summand. -/
private def projChar (i : ι) (l : CharacterModule (⨁ _ : ι, A.A)) : CharacterModule A.A :=
  l.comp (inc (A := A) i)

/-- The value of the restriction of a character. -/
private theorem projChar_apply (i : ι) (l : CharacterModule (⨁ _ : ι, A.A)) (a : A.A) :
    projChar i l a = l (inc (ι := ι) (A := A) i a) := rfl

/-- The restriction of a character of degree `n` to the `i`-th summand has degree `n + kᵢ`. -/
private theorem projChar_mem_dualPiece (i : ι) {n : ℤ}
    {l : CharacterModule (⨁ _ : ι, A.A)} (hl : l ∈ LeftModule.dualPiece (base k A) n) :
    projChar i l ∈ LeftModule.dualPiece (LeftModule.regular A) (n + k i) := by
  intro p hp a ha
  rw [projChar_apply]
  exact hl (p + k i) (by lia) _ (inc_mem k i ha)

/-- The restriction to a summand maps the graded dual to the graded dual. -/
private theorem projChar_mem_dualCarrier (i : ι) {l : CharacterModule (⨁ _ : ι, A.A)}
    (hl : l ∈ LeftModule.dualCarrier (base k A)) :
    projChar i l ∈ LeftModule.dualCarrier (LeftModule.regular A) := by
  induction hl using Submodule.iSup_induction' with
  | mem n y hy =>
      exact Submodule.mem_iSup_of_mem (n + k i) (projChar_mem_dualPiece k i hy)
  | zero =>
      rw [show projChar (A := A) i 0 = 0 from CharacterModule.ext _ fun _ ↦ rfl]
      exact Submodule.zero_mem _
  | add y z _ _ ihy ihz =>
      rw [show projChar (A := A) i (y + z) = projChar i y + projChar i z from
        CharacterModule.ext _ fun _ ↦ rfl]
      exact Submodule.add_mem _ ihy ihz

/-- The restriction to the `i`-th summand commutes with the differentials of the duals up to
`(-1)^{kᵢ}`. -/
private theorem projChar_dualD0 (i : ι) (l : CharacterModule (base k A).M) :
    projChar i (LeftModule.dualD0 (base k A) l)
      = ((k i).negOnePow : ℤ) • LeftModule.dualD0 (LeftModule.regular A) (projChar i l) := by
  refine CharacterModule.ext _ fun a ↦ ?_
  refine LeftModule.induction_homogeneous (M := LeftModule.regular A)
    (p := fun b ↦ projChar i (LeftModule.dualD0 (base k A) l) b
      = (((k i).negOnePow : ℤ) • LeftModule.dualD0 (LeftModule.regular A) (projChar i l)) b) a
    (fun p b hb ↦ ?_) (by simp) (fun b c hb hc ↦ by
      simp only [map_add, hb, hc])
  have hL : projChar i (LeftModule.dualD0 (base k A) l) b
      = ((p + k i).negOnePow : ℤ) • l (inc (ι := ι) (A := A) i (A.d b)) := by
    rw [projChar_apply,
      show LeftModule.dualD0 (base k A) l (inc (ι := ι) (A := A) i b)
          = l (LeftModule.signedDifferential (base k A) (inc (ι := ι) (A := A) i b)) from rfl,
      LeftModule.signedDifferential_apply_mem (base k A) (inc_mem k i hb), map_zsmul]
    congr 2
    exact d_inc k i b
  have hR : (((k i).negOnePow : ℤ) •
        LeftModule.dualD0 (LeftModule.regular A) (projChar i l)) b
      = (((k i).negOnePow : ℤ) * (p.negOnePow : ℤ)) • l (inc (ι := ι) (A := A) i (A.d b)) := by
    rw [show (((k i).negOnePow : ℤ) •
          LeftModule.dualD0 (LeftModule.regular A) (projChar i l)) b
        = ((k i).negOnePow : ℤ) •
          (LeftModule.dualD0 (LeftModule.regular A) (projChar i l)) b from rfl,
      show LeftModule.dualD0 (LeftModule.regular A) (projChar i l) b
          = projChar i l (LeftModule.signedDifferential (LeftModule.regular A) b) from rfl,
      LeftModule.signedDifferential_apply_mem (LeftModule.regular A) hb, projChar_apply,
      map_zsmul, map_zsmul, smul_smul]
  rw [hL, hR]
  congr 1
  rw [show p + k i = k i + p by ring, Int.negOnePow_add, Units.val_mul]

/-- The projection of `∏ᵢ A^∨[kᵢ]` onto its `i`-th factor. -/
private def proj (i : ι) : productDualShifts A k ⟶ shift (dualRegularModule A) (k i) where
  toFun :=
    { toFun := fun x ↦ ⟨projChar i (Subtype.val x), projChar_mem_dualCarrier k i x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (CharacterModule.ext _ fun _ ↦ rfl)
      map_smul' := fun r x ↦ Subtype.ext (CharacterModule.ext _ fun a ↦ by
        change (Subtype.val x) (r • inc (ι := ι) (A := A) i a)
          = (Subtype.val x) (inc (ι := ι) (A := A) i (r • a))
        rw [rsmul_inc]) }
  map_smul x a := Subtype.ext (CharacterModule.ext _ fun b ↦ by
    change (Subtype.val x) (a • inc (ι := ι) (A := A) i b)
      = (Subtype.val x) (inc (ι := ι) (A := A) i (a * b))
    rw [smul_inc])
  map_grading _ _ hx := projChar_mem_dualPiece k i (Submodule.mem_inducedGrading.mp hx)
  map_d := LinearMap.ext fun x ↦ Subtype.ext (projChar_dualD0 k i (Subtype.val x))

/-- The value of the projection. -/
private theorem proj_val (i : ι) (x : (productDualShifts A k).M) (a : A.A) :
    Subtype.val ((proj k i).toFun x) a = Subtype.val x (inc (ι := ι) (A := A) i a) := rfl

/-- If `N` is acyclic, then `Hom_{K(A)}(N, ∏ᵢ A^∨[kᵢ]) = 0`. -/
theorem rightOrthogonal_acyclic_productDualShifts (A : DifferentialGradedAlgebra R)
    {ι : Type u} (k : ι → ℤ) :
    (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj (productDualShifts A k)) := by
  classical
  refine rightOrthogonal_acyclic_of_product (proj k) ?_ ?_
    fun i ↦ rightOrthogonal_acyclic_shift_dualRegularModule A (k i)
  · intro x hx
    refine Subtype.ext (CharacterModule.ext _ fun z ↦ ?_)
    refine apply_eq_zero_of_inc k (Subtype.val x) z fun i ↦ ?_
    have h0 : Subtype.val ((proj k i).toFun x) = 0 := congrArg Subtype.val (hx i)
    exact DFunLike.congr_fun h0 (toSum k z i)
  · intro n q hq
    have hassembled : ∀ (i : ι) (a : A.A),
        (DirectSum.toAddMonoid fun j ↦ (Subtype.val (q j) : A.A →+ _))
            (inc (ι := ι) (A := A) i a) = Subtype.val (q i) a :=
      fun i a ↦
        DirectSum.toAddMonoid_of (fun j ↦ (Subtype.val (q j) : A.A →+ _)) i a
    have hmem : (DirectSum.toAddMonoid fun j ↦ (Subtype.val (q j) : A.A →+ _))
        ∈ LeftModule.dualPiece (base k A) n := by
      intro m hm z hz
      refine apply_eq_zero_of_inc k _ z fun i ↦ ?_
      have hqi : Subtype.val (q i) ∈ LeftModule.dualPiece (LeftModule.regular A) (n + k i) :=
        Submodule.mem_inducedGrading.mp (hq i)
      have hzi := (LeftModule.mem_directSumShifts_grading (fun j ↦ -k j) m z).mp hz i
      rw [show m + -k i = m - k i by ring] at hzi
      exact (hassembled i (toSum k z i)).trans (hqi (m - k i) (by lia) _ hzi)
    refine ⟨⟨DirectSum.toAddMonoid fun j ↦ (Subtype.val (q j) : A.A →+ _),
      Submodule.mem_iSup_of_mem n hmem⟩, Submodule.mem_inducedGrading.mpr hmem, fun i ↦ ?_⟩
    refine Subtype.ext (CharacterModule.ext _ fun a ↦ ?_)
    exact (proj_val k i _ a).trans (hassembled i a)

end ProductDualShifts

/-- If `I` has property (I) and `N` is acyclic, then `Hom_{K(A)}(N, I) = 0`. -/
@[stacks 09KS]
theorem rightOrthogonal_acyclic_of_propertyI {I : DifferentialGradedModule A}
    (F : PropertyIFiltration I) :
    (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj I) :=
  rightOrthogonal_acyclic_of_completeFiltration F.injective F.incl_comp
    (fun i ↦ isAdmissibleShortExact_of_ker_eq_range (F.incl i) (F.quotientMap i) (F.admissible i)
      (F.quotient_surjective i) (F.quotient_ker i))
    F.top_surjective F.separated F.complete
    fun i ↦ rightOrthogonal_acyclic_productDualShifts A (F.quotientShift i)

end DifferentialGradedModule
