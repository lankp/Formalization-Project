/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/KoszulStalkIntegerSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkIntegerBridge
public import Preliminaries.Tags.StacksAttribute

/-!
# Chain complexes in nonnegative degrees
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ChainComplexIntBridge

section Nonneg

variable {C : Type*} [Category C] [HasZeroMorphisms C] {L M : ChainComplex C ℤ}

/-- The isomorphisms of the terms of two complexes that vanish in negative degrees, from those in
nonnegative degrees. -/
noncomputable def nonnegComparison (α : ∀ n : ℕ, L.X (n : ℤ) ≅ M.X (n : ℤ))
    (hL : ∀ n : ℤ, n < 0 → IsZero (L.X n)) (hM : ∀ n : ℤ, n < 0 → IsZero (M.X n)) :
    ∀ i : ℤ, L.X i ≅ M.X i
  | (n : ℕ) => α n
  | .negSucc n => (hL _ (Int.negSucc_lt_zero n)).iso (hM _ (Int.negSucc_lt_zero n))

/-- `nonnegComparison` in degree `n ≥ 0` is the given isomorphism. -/
theorem nonnegComparison_natCast (α : ∀ n : ℕ, L.X (n : ℤ) ≅ M.X (n : ℤ))
    (hL : ∀ n : ℤ, n < 0 → IsZero (L.X n)) (hM : ∀ n : ℤ, n < 0 → IsZero (M.X n)) (n : ℕ) :
    nonnegComparison α hL hM (n : ℤ) = α n :=
  rfl

/-- Two complexes that vanish in negative degrees and agree in nonnegative degrees are isomorphic.
-/
noncomputable def isoOfNonnegComparison (α : ∀ n : ℕ, L.X (n : ℤ) ≅ M.X (n : ℤ))
    (hd : ∀ n : ℕ, (α (n + 1)).hom ≫ M.d ((n + 1 : ℕ) : ℤ) (n : ℤ) =
      L.d ((n + 1 : ℕ) : ℤ) (n : ℤ) ≫ (α n).hom)
    (hL : ∀ n : ℤ, n < 0 → IsZero (L.X n)) (hM : ∀ n : ℤ, n < 0 → IsZero (M.X n)) :
    L ≅ M :=
  HomologicalComplex.Hom.isoOfComponents (nonnegComparison α hL hM) (fun i j hij ↦ by
    rcases Int.lt_or_le j 0 with hj | hj
    · exact (hM j hj).eq_of_tgt _ _
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      obtain rfl : i = ((n + 1 : ℕ) : ℤ) := by
        rw [ComplexShape.down_Rel] at hij; lia
      rw [nonnegComparison_natCast, nonnegComparison_natCast]
      exact hd n)

end Nonneg

section NatToInt

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The differential of `natToInt K` in positive degrees is that of `K`. -/
theorem natToInt_d_natCast (K : ChainComplex C ℕ) (n : ℕ) :
    (natToInt K).d ((n + 1 : ℕ) : ℤ) (n : ℤ) =
      (natToIntXIso K (n + 1)).hom ≫ K.d (n + 1) n ≫ (natToIntXIso K n).inv := by
  have h := (K.extend ComplexShape.embeddingDownNat).restriction_d_eq
      ComplexShape.embeddingDownIntUpInt (i := ((n + 1 : ℕ) : ℤ)) (j := ((n : ℕ) : ℤ))
      (i' := -((n + 1 : ℕ) : ℤ)) (j' := -((n : ℕ) : ℤ)) rfl rfl
  rw [K.extend_d_eq ComplexShape.embeddingDownNat (i := n + 1) (j := n)
    (i' := -((n + 1 : ℕ) : ℤ)) (j' := -((n : ℕ) : ℤ)) rfl rfl] at h
  simp only [Category.assoc] at h
  simp only [natToInt, natToIntXIso, Iso.trans_hom, Iso.trans_inv, Category.assoc]
  exact h

end NatToInt

section ModuleToAb

variable {R : Type u} [Ring R]

/-- The differential of the complex of abelian groups in positive degrees is that of `K`. -/
theorem natToIntAb_d_natCast (K : ChainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    ((natToIntAbFunctor R).obj K).d ((n + 1 : ℕ) : ℤ) (n : ℤ) =
      (natToIntAbXIso K (n + 1)).hom ≫
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map (K.d (n + 1) n) ≫
          (natToIntAbXIso K n).inv := by
  have h : ((natToIntAbFunctor R).obj K).d ((n + 1 : ℕ) : ℤ) (n : ℤ) =
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
        ((natToInt K).d ((n + 1 : ℕ) : ℤ) (n : ℤ)) := rfl
  rw [h, natToInt_d_natCast]
  exact (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))

/-- A complex of abelian groups that vanishes in negative degrees and agrees with `K` in nonnegative
degrees is that of `K`. -/
noncomputable def isoNatToIntAb (L : ChainComplex AddCommGrpCat.{u} ℤ)
    (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (α : ∀ n : ℕ, L.X (n : ℤ) ≅ (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj (K.X n))
    (hd : ∀ n : ℕ, (α (n + 1)).hom ≫
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map (K.d (n + 1) n) =
      L.d ((n + 1 : ℕ) : ℤ) (n : ℤ) ≫ (α n).hom)
    (hL : ∀ n : ℤ, n < 0 → IsZero (L.X n)) :
    L ≅ (natToIntAbFunctor R).obj K :=
  isoOfNonnegComparison (fun n ↦ (α n).trans (natToIntAbXIso K n).symm)
    (fun n ↦ by
      rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, natToIntAb_d_natCast]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, hd n, Category.assoc])
    hL (fun n hn ↦ isZero_natToIntAb_X K n hn)

end ModuleToAb

end DCAG.ChainComplexIntBridge
