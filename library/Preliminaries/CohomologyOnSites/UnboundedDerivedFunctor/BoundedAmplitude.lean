/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/UnboundedDerivedFunctor/BoundedAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.Exactness
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.SingleObject
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationTower
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion

/-!
# Vanishing of the cohomology of `RF(E)` from the cohomology of `E`

Let `F : A ⥤ B` be an additive functor from a Grothendieck abelian category to an abelian category,
`RF : D(A) ⥤ D(B)` its unbounded right derived functor and `E` a bounded below object of `D(A)`. If
`R^p F(H^j(E)) = 0` for `j + p > d`, then `H^n(RF(E)) = 0` for `n > d`. This is the vanishing that
the spectral sequence `R^p F(H^j(E)) ⇒ H^{p + j}(RF(E))` gives.

## Main results

* `DCAG.DerivedFunctor.isZero_homology_totalRightDerived_truncLE`: the vanishing for the truncations
  `τ_{≤ c}E`.
* `DCAG.DerivedFunctor.isZero_homology_totalRightDerived_of_isGE`: the vanishing for `E`.
* `DCAG.DerivedFunctor.isIso_homologyMap_totalRightDerived_truncGETower_succ`: if `R^p F` vanishes
  on the cohomology of `E` for `p > d`, then `H^n(RF(τ_{≥ -k-1}E)) ⟶ H^n(RF(τ_{≥ -k}E))` is an
  isomorphism for `n ≥ d - k`.

## References

* [Stacks Project, Tag 015J](https://stacks.math.columbia.edu/tag/015J)
* [Stacks Project, Tag 0D6U](https://stacks.math.columbia.edu/tag/0D6U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.DerivedFunctor

universe wG wD wE v vB u uB

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
  [EnoughInjectives A] [HasDerivedCategory.{wD} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wE} B]

/-- Let `M` be an object of `A`. If `R^p F(M) = 0` for `p = n - c`, then `H^n(RF(M[-c])) = 0`. -/
lemma isZero_homology_totalRightDerived_single (F : A ⥤ B) [F.Additive] (M : A) (c n : ℤ)
    (hM : ∀ p : ℕ, (p : ℤ) = n - c → IsZero ((F.rightDerived p).obj M)) :
    IsZero ((DerivedCategory.homologyFunctor B n).obj
      ((totalRightDerived F).obj ((DerivedCategory.singleFunctor A c).obj M))) := by
  rcases lt_or_ge n c with h | h
  · exact isZero_homology_totalRightDerived_obj F _ c n h
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ n - c by lia)
    exact (hM p hp.symm).of_iso
      (homologyTotalRightDerivedSingleShiftIso F (totalRightDerived F)
        ((homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
        (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _) M c n p hp)

omit [EnoughInjectives A] in
/-- The functor `RF` commutes with shifts and is triangulated. -/
lemma exists_isTriangulated_totalRightDerived (F : A ⥤ B) [F.Additive] :
    ∃ _ : (totalRightDerived F).CommShift ℤ, (totalRightDerived F).IsTriangulated := by
  let α := (homotopyMap F).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
  let := Functor.IsRightDerivedFunctor.commShift (totalRightDerived F) α
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ℤ
  exact ⟨inferInstance, isTriangulated_of_isRightDerivedFunctor
    (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _) (homotopyMap F) _ α⟩

omit [EnoughInjectives A] in
/-- If `H^n(RF(-))` vanishes on the first and the third object of a distinguished triangle, then it
vanishes on the second. -/
lemma isZero_homology_totalRightDerived_obj₂ (F : A ⥤ B) [F.Additive]
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (n : ℤ)
    (h₁ : IsZero ((DerivedCategory.homologyFunctor B n).obj ((totalRightDerived F).obj T.obj₁)))
    (h₃ : IsZero ((DerivedCategory.homologyFunctor B n).obj ((totalRightDerived F).obj T.obj₃))) :
    IsZero ((DerivedCategory.homologyFunctor B n).obj ((totalRightDerived F).obj T.obj₂)) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_totalRightDerived F
  exact ((DerivedCategory.homologyFunctor B n).map_distinguished_exact _
    ((totalRightDerived F).map_distinguished _ hT)).isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- Let `E` have no cohomology in degrees `< a` and let `R^p F(H^j(E)) = 0` for `j + p > d`. Then
`H^n(RF(τ_{≤ c}E)) = 0` for `n > d` and all `c`. -/
theorem isZero_homology_totalRightDerived_truncLE (F : A ⥤ B) [F.Additive] (d : ℤ)
    (E : DerivedCategory A) (a : ℤ) [E.IsGE a]
    (hE : ∀ (j : ℤ) (p : ℕ), d < j + p →
      IsZero ((F.rightDerived p).obj ((DerivedCategory.homologyFunctor A j).obj E)))
    (c n : ℤ) (hn : d < n) :
    IsZero ((DerivedCategory.homologyFunctor B n).obj
      ((totalRightDerived F).obj ((DerivedCategory.TStructure.t.truncLE c).obj E))) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_totalRightDerived F
  suffices h : ∀ N : ℕ, ∀ c : ℤ, c ≤ a - 1 + N → IsZero ((DerivedCategory.homologyFunctor B n).obj
      ((totalRightDerived F).obj ((DerivedCategory.TStructure.t.truncLE c).obj E))) from
    h (c - (a - 1)).toNat c (by lia)
  intro N
  induction N with
  | zero =>
    intro c hc
    exact Functor.map_isZero _ (Functor.map_isZero _
      (DerivedCategory.TStructure.t.isZero _ c a (by simp at hc; lia)))
  | succ N ih =>
    intro c hc
    rcases le_or_gt c (a - 1 + N) with h | h
    · exact ih c h
    · obtain rfl : c = a - 1 + N + 1 := by push_cast at hc; lia
      obtain ⟨g, δ, hT⟩ := DerivedCategory.exists_truncLESucc_triangle E (a - 1 + N)
      exact isZero_homology_totalRightDerived_obj₂ F _ hT n (ih _ le_rfl)
        (isZero_homology_totalRightDerived_single F _ _ n fun p hp ↦ hE _ p (by lia))

/-- Let `E` have no cohomology in degrees `< a` and let `R^p F(H^j(E)) = 0` for `j + p > d`. Then
`H^n(RF(E)) = 0` for `n > d`. -/
theorem isZero_homology_totalRightDerived_of_isGE (F : A ⥤ B) [F.Additive] (d : ℤ)
    (E : DerivedCategory A) (a : ℤ) [E.IsGE a]
    (hE : ∀ (j : ℤ) (p : ℕ), d < j + p →
      IsZero ((F.rightDerived p).obj ((DerivedCategory.homologyFunctor A j).obj E)))
    (n : ℤ) (hn : d < n) :
    IsZero ((DerivedCategory.homologyFunctor B n).obj ((totalRightDerived F).obj E)) :=
  isZero_homology_totalRightDerived_obj₂ F _
    (DerivedCategory.TStructure.t.triangleLEGE_distinguished n (n + 1) rfl E) n
    (isZero_homology_totalRightDerived_truncLE F d E a hE n n hn)
    (isZero_homology_totalRightDerived_obj F
      ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj E) (n + 1) n (by lia))

/-- If `R^p F(H^a(E)) = 0` for `p > d`, then `H^n(RF(τ_{≥ a}E)) ⟶ H^n(RF(τ_{≥ a + 1}E))` is an
isomorphism for `n > a + d`. -/
theorem isIso_homologyMap_totalRightDerived_natTransTruncGEOfLE (F : A ⥤ B) [F.Additive] (d : ℤ)
    (E : DerivedCategory A) (a b : ℤ) (hb : a + 1 = b)
    (hE : ∀ p : ℕ, d < p →
      IsZero ((F.rightDerived p).obj ((DerivedCategory.homologyFunctor A a).obj E)))
    (n : ℤ) (hn : a + d < n) :
    IsIso ((DerivedCategory.homologyFunctor B n).map ((totalRightDerived F).map
      ((DerivedCategory.TStructure.t.natTransTruncGEOfLE a b (by lia)).app E))) := by
  subst hb
  obtain ⟨_, _⟩ := exists_isTriangulated_totalRightDerived F
  obtain ⟨f, δ, hT⟩ := DerivedCategory.exists_truncGESucc_triangle E a
  exact DerivedCategory.isIso_homologyMap_mor₂ _ ((totalRightDerived F).map_distinguished _ hT) n
    (isZero_homology_totalRightDerived_single F _ a n fun p hp ↦ hE p (by lia))
    (isZero_homology_totalRightDerived_single F _ a (n + 1) fun p hp ↦ hE p (by lia))

/-- If `R^p F(H^j(E)) = 0` for `p > d` and all `j`, then the transition map
`H^n(RF(τ_{≥ -k-1}E)) ⟶ H^n(RF(τ_{≥ -k}E))` is an isomorphism for `n ≥ d - k`. -/
theorem isIso_homologyMap_totalRightDerived_truncGETower_succ (F : A ⥤ B) [F.Additive] (d : ℤ)
    (E : DerivedCategory A)
    (hE : ∀ (j : ℤ) (p : ℕ), d < p →
      IsZero ((F.rightDerived p).obj ((DerivedCategory.homologyFunctor A j).obj E)))
    (n : ℤ) (k : ℕ) (hn : d - k ≤ n) :
    IsIso ((DerivedCategory.homologyFunctor B n).map ((totalRightDerived F).map
      ((DCAG.DerivedLimit.truncGETower A E).map (homOfLE (Nat.le_succ k)).op))) := by
  rw [DCAG.DerivedLimit.truncGETower_map_homOfLE_succ]
  exact isIso_homologyMap_totalRightDerived_natTransTruncGEOfLE F d E _ _ (by lia) (hE _) n (by lia)

end DCAG.DerivedFunctor

end
