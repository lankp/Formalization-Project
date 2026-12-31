/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedComplexInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Preliminaries.DerivedCategories.StupidTruncation

/-!
# Induction on bounded complexes

Let `C` be an abelian category. A bounded complex is an iterated extension, split in each degree, of
its terms placed in their degrees.

## Main results

* `CochainComplex.prop_of_bounded`: a property of complexes that passes to degreewise split
  extensions holds for a bounded complex if it holds for its terms.
* `CochainComplex.prop_of_bounded_of_retract`: if moreover the terms are direct summands of the
  `Uᵐ`, then it is enough that the property holds for `U` placed in each degree.
* `DCAG.DerivedCategory.BoundedInduction.property_of_bounded_complex`: the first statement for a
  property of objects of `D(C)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.StupidTruncation HomologicalComplex ComplexShape

variable {C : Type*} [Category* C] [Abelian C]

namespace CategoryTheory.Limits

variable [HasFiniteBiproducts C] (U : C) (m : ℕ)

private lemma biproduct_desc_castSucc_lift :
    (biproduct.desc fun i : Fin m ↦ biproduct.ι (fun _ : Fin (m + 1) ↦ U) i.castSucc) ≫
      (biproduct.lift fun i ↦ biproduct.π (fun _ : Fin (m + 1) ↦ U) i.castSucc) = 𝟙 _ := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [biproduct.ι_π_ne _ (Ne.symm h),
      biproduct.ι_π_ne _ ((Fin.castSucc_injective m).ne (Ne.symm h))]

private lemma biproduct_lift_castSucc_desc :
    (biproduct.lift fun i ↦ biproduct.π (fun _ : Fin (m + 1) ↦ U) i.castSucc) ≫
        (biproduct.desc fun i : Fin m ↦ biproduct.ι (fun _ : Fin (m + 1) ↦ U) i.castSucc) +
      biproduct.π (fun _ : Fin (m + 1) ↦ U) (Fin.last m) ≫
        biproduct.ι (fun _ : Fin (m + 1) ↦ U) (Fin.last m) = 𝟙 _ := by
  rw [biproduct.lift_desc, ← biproduct.total, Fin.sum_univ_castSucc]

/-- The short complex `Uᵐ ⟶ Uᵐ⁺¹ ⟶ U`. -/
noncomputable def biproductFinSuccShortComplex : ShortComplex C where
  X₁ := ⨁ fun _ : Fin m ↦ U
  X₂ := ⨁ fun _ : Fin (m + 1) ↦ U
  X₃ := U
  f := biproduct.desc fun i ↦ biproduct.ι (fun _ : Fin (m + 1) ↦ U) i.castSucc
  g := biproduct.π (fun _ : Fin (m + 1) ↦ U) (Fin.last m)
  zero := by
    ext i
    simp [biproduct.ι_π_ne _ (Fin.castSucc_lt_last i).ne]

/-- The short complex `Uᵐ ⟶ Uᵐ⁺¹ ⟶ U` splits. -/
noncomputable def biproductFinSuccSplitting : (biproductFinSuccShortComplex U m).Splitting where
  r := biproduct.lift fun i ↦ biproduct.π (fun _ : Fin (m + 1) ↦ U) i.castSucc
  s := biproduct.ι (fun _ : Fin (m + 1) ↦ U) (Fin.last m)
  f_r := by exact biproduct_desc_castSucc_lift U m
  s_g := biproduct.ι_π_self _ _
  id := by exact biproduct_lift_castSucc_desc U m

end CategoryTheory.Limits

namespace CochainComplex

/-- If `K` is zero in degrees `< a`, then `K^{≥ a} ⟶ K` is an isomorphism. -/
private lemma isIso_ιStupidTrunc (K : CochainComplex C ℤ) (a : ℤ)
    (h : ∀ i < a, IsZero (K.X i)) : IsIso (ιStupidTrunc K (embeddingUpIntGE a)) := by
  have (i : ℤ) : IsIso ((ιStupidTrunc K (embeddingUpIntGE a)).f i) := by
    by_cases hai : a ≤ i
    · rw [ιStupidTruncGE_f K a i hai]
      infer_instance
    · exact IsZero.isIso (CochainComplex.isZero_of_isStrictlyGE _ a i (by lia)) (h i (by lia)) _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- If `K` is zero in degrees `≥ p`, then so is `K^{≥ p}`. -/
private lemma isZero_stupidTrunc (K : CochainComplex C ℤ) (p : ℤ)
    (h : ∀ i, p ≤ i → IsZero (K.X i)) : IsZero (K.stupidTrunc (embeddingUpIntGE p)) := by
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun i ↦
    IsZero.eq_of_src ?_ _ _)
  by_cases hpi : p ≤ i
  · exact (h i hpi).of_iso (stupidTruncGEXIso K p i hpi)
  · exact CochainComplex.isZero_of_isStrictlyGE _ p i (by lia)

/-- Let `P` be a property of complexes which is invariant under isomorphism, holds for zero
complexes, and holds for the middle term of a degreewise split short exact sequence if it holds for
the outer ones. If `P` holds for every term `Kⁱ[-i]` of a bounded complex `K`, then it holds for
`K`. -/
theorem prop_of_bounded (P : ObjectProperty (CochainComplex C ℤ)) [P.IsClosedUnderIsomorphisms]
    (hzero : ∀ K, IsZero K → P K)
    (hext : ∀ S : ShortComplex (CochainComplex C ℤ),
      (∀ n, (S.map (HomologicalComplex.eval C (.up ℤ) n)).Splitting) → P S.X₁ → P S.X₃ → P S.X₂)
    (K : CochainComplex C ℤ) (hK : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hsingle : ∀ i, P ((single C (.up ℤ) i).obj (K.X i))) : P K := by
  obtain ⟨b, hb⟩ := hK.bddAbove
  obtain ⟨a, ha⟩ := hK.bddBelow
  have trunc (n : ℕ) (p : ℤ) (hp : b < p + n) : P (K.stupidTrunc (embeddingUpIntGE p)) := by
    induction n generalizing p with
    | zero =>
      exact hzero _ (isZero_stupidTrunc K p fun i hi ↦
        by_contra fun h ↦ absurd (hb h) (by lia))
    | succ n ih =>
      exact hext (stupidTruncGEShortComplex K p) (stupidTruncGEShortComplexSplitting K p)
        (ih (p + 1) (by lia)) (hsingle p)
  have := isIso_ιStupidTrunc K a fun i hi ↦ by_contra fun h ↦ absurd (ha h) (by lia)
  exact P.prop_of_iso (asIso (ιStupidTrunc K (embeddingUpIntGE a)))
    (trunc ((b - a).toNat + 1) a (by lia))

/-- Let `P` be a property of complexes which passes to retracts, holds for zero complexes, and holds
for the middle term of a degreewise split short exact sequence if it holds for the outer ones. Let
`P` hold for `U` placed in each degree. Then `P` holds for the bounded complexes whose terms are
direct summands of the `Uᵐ`. -/
theorem prop_of_bounded_of_retract [HasFiniteBiproducts C]
    (P : ObjectProperty (CochainComplex C ℤ)) [P.IsStableUnderRetracts]
    (hzero : ∀ K, IsZero K → P K)
    (hext : ∀ S : ShortComplex (CochainComplex C ℤ),
      (∀ n, (S.map (HomologicalComplex.eval C (.up ℤ) n)).Splitting) → P S.X₁ → P S.X₃ → P S.X₂)
    (U : C) (hU : ∀ i, P ((single C (.up ℤ) i).obj U))
    (K : CochainComplex C ℤ) (hK : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hterm : ∀ i, ∃ m : ℕ, Nonempty (Retract (K.X i) (⨁ fun _ : Fin m ↦ U))) : P K := by
  refine prop_of_bounded P hzero hext K hK fun i ↦ ?_
  have hpow (m : ℕ) : P ((single C (.up ℤ) i).obj (⨁ fun _ : Fin m ↦ U)) := by
    induction m with
    | zero =>
      exact hzero _ (Functor.map_isZero _
        ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j ↦ j.elim0)))
    | succ m ih =>
      exact hext ((biproductFinSuccShortComplex U m).map (single C (.up ℤ) i))
        (fun n ↦ ((biproductFinSuccSplitting U m).map _).map _) ih (hU i)
  obtain ⟨m, ⟨ρ⟩⟩ := hterm i
  exact P.prop_of_retract (ρ.map _) (hpow m)

end CochainComplex

namespace DCAG.DerivedCategory.BoundedInduction

/-- Let `P` be a property of objects of `D(C)` which is invariant under isomorphism, holds for zero
objects, and holds for the middle term of a short exact sequence of complexes if it holds for the
outer ones. If `P` holds for every term `Kⁱ[i]` of a bounded complex `K`, then it holds for `K`. -/
theorem property_of_bounded_complex [HasDerivedCategory C] (P : DerivedCategory C → Prop)
    (hiso : ∀ {A B : DerivedCategory C}, (A ≅ B) → P A → P B)
    (hzero : ∀ A : DerivedCategory C, IsZero A → P A)
    (hext : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact →
      P (DerivedCategory.Q.obj S.X₁) → P (DerivedCategory.Q.obj S.X₃) →
      P (DerivedCategory.Q.obj S.X₂))
    (K : CochainComplex C ℤ) (hK : {i : ℤ | ¬ IsZero (K.X i)}.Finite)
    (hsingle : ∀ i, P ((DerivedCategory.singleFunctor C i).obj (K.X i))) :
    P (DerivedCategory.Q.obj K) := by
  let P' : ObjectProperty (CochainComplex C ℤ) := fun K ↦ P (DerivedCategory.Q.obj K)
  have : P'.IsClosedUnderIsomorphisms := ⟨fun e ↦ hiso (DerivedCategory.Q.mapIso e)⟩
  exact CochainComplex.prop_of_bounded P'
    (fun K hK ↦ hzero _ (DerivedCategory.Q.map_isZero hK))
    (fun S σ ↦ hext S (shortExact_of_degreewise_shortExact _ fun n ↦ (σ n).shortExact)) K hK hsingle

end DCAG.DerivedCategory.BoundedInduction

end
