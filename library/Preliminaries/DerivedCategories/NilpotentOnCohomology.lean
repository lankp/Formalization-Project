/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SerreNatTransDevissage
public import Mathlib.CategoryTheory.Endomorphism
public import Preliminaries.DerivedCategories.AcyclicCohomology

/-!
# Endomorphisms of the identity functor which vanish on the cohomology objects

Let `θ` be an endomorphism of the identity functor of the derived category of an abelian category.
If `θ` vanishes on the cohomology objects of a bounded object `K`, placed in their degrees, then a
power of `θ` vanishes on `K`.

## Main results

* `DerivedCategory.pow_app_eq_zero_of_app_homology_eq_zero`: if the cohomology of `K` is
  concentrated in `m` consecutive degrees, then `θ ^ m` vanishes on `K`.

## References

* [Lan26m] P. Lank, proof of Lemma 2.16.

## Tags

derived category, truncation, nilpotent endomorphism
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- An endomorphism of the identity functor which vanishes on an object vanishes on every isomorphic
object. -/
private theorem app_eq_zero_of_iso (θ : 𝟭 (DerivedCategory A) ⟶ 𝟭 _) {X Y : DerivedCategory A}
    (e : X ≅ Y) (h : θ.app Y = 0) : θ.app X = 0 :=
  (cancel_mono e.hom).1 ((θ.naturality e.hom).symm.trans
    ((congrArg (e.hom ≫ ·) h).trans (comp_zero.trans zero_comp.symm)))

/-- For `K` with cohomology in degrees at most `b`, a transformation that vanishes on `H^b(K)[-b]`
vanishes on `τ_{≥ b} K`. -/
private theorem app_truncGE_eq_zero (θ : 𝟭 (DerivedCategory A) ⟶ 𝟭 _) (b : ℤ)
    (K : DerivedCategory A) [K.IsLE b]
    (h : θ.app ((singleFunctor A b).obj ((homologyFunctor A b).obj K)) = 0) :
    θ.app ((TStructure.t.truncGE b).obj K) = 0 := by
  have : ((TStructure.t.truncGE b).obj K).IsGE b :=
    inferInstanceAs (TStructure.t.IsGE _ b)
  have : ((TStructure.t.truncGE b).obj K).IsLE b :=
    inferInstanceAs (TStructure.t.IsLE _ b)
  obtain ⟨e⟩ := nonempty_iso_singleFunctor_homologyFunctor ((TStructure.t.truncGE b).obj K) b
  exact app_eq_zero_of_iso θ (e ≪≫ (singleFunctor A b).mapIso
    ((truncGECompHomologyFunctorIso b b le_rfl).app K).symm) h

/-- Let `θ` be an endomorphism of the identity functor of `D(𝒜)` and let `K` be an object whose
cohomology is concentrated in the `m` degrees `a, …, a + m - 1`.  If `θ` vanishes on every
cohomology object `H^i(K)[-i]`, then `θ ^ m` vanishes on `K`. -/
theorem pow_app_eq_zero_of_app_homology_eq_zero (θ : 𝟭 (DerivedCategory A) ⟶ 𝟭 _) (a : ℤ) (m : ℕ)
    (K : DerivedCategory A) (hKa : K.IsGE a) (hK : K.IsLE (a + m - 1))
    (h : ∀ i, θ.app ((singleFunctor A i).obj ((homologyFunctor A i).obj K)) = 0) :
    (End.asHom (End.of θ ^ m)).app K = 0 := by
  induction m generalizing K with
  | zero =>
    have hK' : TStructure.t.IsLE K (a - 1) := by simpa using hK
    exact (TStructure.t.isZero K (a - 1) a (by lia)).eq_of_src _ _
  | succ m ih =>
    obtain ⟨b, hb⟩ : ∃ b : ℤ, b = a + m := ⟨_, rfl⟩
    have hKb : K.IsLE b := by
      rwa [show a + ((m + 1 : ℕ) : ℤ) - 1 = b by push_cast; lia] at hK
    have hT := TStructure.t.triangleLTGE_distinguished b K
    let u := (TStructure.t.truncLTι b).app K
    let v := (TStructure.t.truncGEπ b).app K
    have hv := app_truncGE_eq_zero θ b K (h b)
    obtain ⟨w, hw⟩ : ∃ w : K ⟶ (TStructure.t.truncLT b).obj K, θ.app K = w ≫ u :=
      Triangle.coyoneda_exact₂ _ hT (θ.app K) ((θ.naturality v).symm.trans
        ((congrArg (v ≫ ·) hv).trans comp_zero))
    have hL : ((TStructure.t.truncLT b).obj K).IsLE (b - 1) :=
      inferInstanceAs (TStructure.t.IsLE _ (b - 1))
    have hu : (End.asHom (End.of θ ^ m)).app
        ((TStructure.t.truncLT b).obj K) = 0 := by
      refine ih _ (inferInstanceAs (TStructure.t.IsGE _ a)) (hb ▸ hL) fun i ↦ ?_
      rcases lt_or_ge i b with hi | hi
      · exact app_eq_zero_of_iso θ ((singleFunctor A i).mapIso
          ((truncLTCompHomologyFunctorIso b i hi).app K)) (h i)
      · exact ((singleFunctor A i).map_isZero (isZero_of_isLE _ (b - 1) i (by lia))).eq_of_src _ _
    calc (End.asHom (End.of θ ^ (m + 1))).app K
        = θ.app K ≫ (End.asHom (End.of θ ^ m)).app K := by
          rw [pow_succ]; rfl
      _ = w ≫ (End.asHom (End.of θ ^ m)).app _ ≫ u := by
        rw [hw, Category.assoc]; exact congrArg (w ≫ ·) ((End.asHom (End.of θ ^ m)).naturality u)
      _ = 0 := by rw [hu, zero_comp, comp_zero]

end DerivedCategory
