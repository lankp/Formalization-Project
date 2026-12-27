/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.AcyclicCohomology
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Induction on the cohomology of a bounded object

A property of objects of the derived category of an abelian category that holds for zero and is
closed under isomorphisms and extensions holds for a bounded object `K` as soon as it holds for the
cohomology objects of `K`, placed in their degrees.

## Main results

* `DerivedCategory.prop_of_prop_homology`: the induction, along the truncation triangles.

## References

* [Lan26m] P. Lank, proof of Lemma 2.15.

## Tags

derived category, truncation, dévissage
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- Let `P` be a property of objects of `D(𝒜)` that holds for zero and is closed under isomorphisms
and extensions, and let `K` be an object whose cohomology is concentrated in the `m` degrees
`a, …, a + m - 1`.  If `P` holds for every cohomology object `H^i(K)[-i]`, then `P` holds for `K`.
The proof is by induction on `m`, with the truncation triangle of the largest degree. -/
theorem prop_of_prop_homology (P : ObjectProperty (DerivedCategory A)) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂] (a : ℤ) (m : ℕ)
    (K : DerivedCategory A) (hKa : K.IsGE a) (hK : K.IsLE (a + m - 1))
    (h : ∀ i, P ((singleFunctor A i).obj ((homologyFunctor A i).obj K))) : P K := by
  induction m generalizing K with
  | zero =>
    have hK' : TStructure.t.IsLE K (a - 1) := by simpa using hK
    exact P.prop_of_isZero (TStructure.t.isZero K (a - 1) a (by lia))
  | succ m ih =>
    obtain ⟨b, hb⟩ : ∃ b : ℤ, b = a + m := ⟨_, rfl⟩
    have hKb : K.IsLE b := by
      rwa [show a + ((m + 1 : ℕ) : ℤ) - 1 = b by push_cast; lia] at hK
    refine P.ext_of_isTriangulatedClosed₂ _ (TStructure.t.triangleLTGE_distinguished b K) ?_ ?_
    · have hL : ((TStructure.t.truncLT b).obj K).IsLE (b - 1) :=
        inferInstanceAs (TStructure.t.IsLE _ (b - 1))
      refine ih ((TStructure.t.truncLT b).obj K) (inferInstanceAs (TStructure.t.IsGE _ a))
        (hb ▸ hL) fun i ↦ ?_
      rcases lt_or_ge i b with hi | hi
      · exact P.prop_of_iso ((singleFunctor A i).mapIso
          ((truncLTCompHomologyFunctorIso b i hi).app K)).symm (h i)
      · exact P.prop_of_isZero
          ((singleFunctor A i).map_isZero (isZero_of_isLE _ (b - 1) i (by lia)))
    · have : ((TStructure.t.truncGE b).obj K).IsGE b := inferInstanceAs (TStructure.t.IsGE _ b)
      have : ((TStructure.t.truncGE b).obj K).IsLE b := inferInstanceAs (TStructure.t.IsLE _ b)
      obtain ⟨e⟩ := nonempty_iso_singleFunctor_homologyFunctor ((TStructure.t.truncGE b).obj K) b
      exact P.prop_of_iso (e ≪≫ (singleFunctor A b).mapIso
        ((truncGECompHomologyFunctorIso b b le_rfl).app K).symm).symm (h b)

end DerivedCategory
