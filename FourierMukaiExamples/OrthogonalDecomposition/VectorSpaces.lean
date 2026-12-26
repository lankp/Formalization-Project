/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.CategoryTheory.Triangulated.OrthogonalDecomposition.Indecomposable
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import StacksFrontier.Algebra.Homology.DerivedCategory.InjectiveRepresents

/-!
# Example: the derived category of vector spaces is indecomposable

For a field $k$, the derived category $D(k)$ is an indecomposable triangulated category: the object
$k$ has only the idempotent endomorphisms $0$ and $1$, and every nonzero object has a nonzero
morphism to some $k[n]$, as $k$ is an injective $k$-module.  With the decomposition whose only
member is $D(k)$, this gives an orthogonal decomposition with indecomposable members, so
`CategoryTheory.ObjectProperty.IsOrthogonalDecomposition` and
`CategoryTheory.Pretriangulated.IsIndecomposable` are not vacuous.

## Main results

* `FourierMukai.Examples.isIndecomposable_moduleCat_field`: $D(k)$ is indecomposable.
* `FourierMukai.Examples.isOrthogonalDecomposition_top_and_isIndecomposable`: the decomposition.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Definition 6.6.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe w u

namespace FourierMukai.Examples

open DerivedCategory

variable (k : Type u) [Field k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- The object $k$ of $D(k)$, in degree zero, is indecomposable: an idempotent endomorphism is the
multiplication with an idempotent element of the field $k$. -/
theorem indecomposable_singleFunctor_field :
    Indecomposable ((singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)) := by
  have hs : Simple (ModuleCat.of k k) := inferInstance
  refine indecomposable_of_forall_isIdempotentElem (fun h ↦ Simple.not_isZero (ModuleCat.of k k)
    (.of_full_of_faithful_of_isZero (singleFunctor (ModuleCat.{u} k) 0) _ h)) fun e he ↦ ?_
  obtain ⟨f, rfl⟩ := (singleFunctor (ModuleCat.{u} k) 0).map_surjective e
  rw [← Functor.map_comp] at he
  have hf := (singleFunctor (ModuleCat.{u} k) 0).map_injective he
  by_cases h0 : f = 0
  · exact .inl (by rw [h0, Functor.map_zero])
  · have := isIso_of_hom_simple h0
    exact .inr (by rw [(cancel_epi f).1 (hf.trans (Category.comp_id f).symm),
      CategoryTheory.Functor.map_id])

/-- The derived category of the category of vector spaces over a field is an indecomposable
triangulated category. -/
theorem isIndecomposable_moduleCat_field :
    IsIndecomposable (DerivedCategory (ModuleCat.{u} k)) := by
  have hk := indecomposable_singleFunctor_field k
  refine isIndecomposable_of_exists_hom_ne_zero hk (κ := Unit) (fun _ ↦ hk)
    (fun _ ↦ ⟨𝟙 _, fun h ↦ hk.1 ((IsZero.iff_id_eq_zero _).2 h)⟩) fun F hF ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsZero ((homologyFunctor (ModuleCat.{u} k) i).obj F) := by
    by_contra! h
    have : F.IsLE 0 := (isLE_iff F 0).2 fun i _ ↦ h i
    have : F.IsGE 1 := (isGE_iff F 1).2 fun i _ ↦ h i
    exact hF (TStructure.t.isZero F 0 1 zero_lt_one)
  have : Nontrivial ((homologyFunctor (ModuleCat.{u} k) i).obj F) :=
    not_subsingleton_iff_nontrivial.1 fun h ↦ hi (ModuleCat.isZero_iff_subsingleton.2 h)
  obtain ⟨v, hv⟩ := exists_ne (0 : (homologyFunctor (ModuleCat.{u} k) i).obj F)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hv
  have := Module.injective_of_isSemisimpleRing k k
  have := Module.injective_object_of_injective_module k k
  let ψ := (homologyToSingleAddEquiv F (ModuleCat.of k k) i).symm (ModuleCat.ofHom φ)
  let e := ((singleFunctors (ModuleCat.{u} k)).shiftIso (-i) i 0 (by lia)).app (ModuleCat.of k k)
  have hψ : ψ ≠ 0 := fun h ↦ hφ <| by
    have := (AddEquiv.symm_apply_eq _).1 h
    simpa using congrArg (fun f ↦ f.hom v) this
  exact ⟨(), -i, ψ ≫ e.inv, fun h ↦ hψ ((cancel_mono e.inv).1 (h.trans zero_comp.symm))⟩

/-- The derived category of vector spaces is a triangulated subcategory of itself. -/
instance instIsTriangulatedTop :
    (⊤ : ObjectProperty (DerivedCategory (ModuleCat.{u} k))).IsTriangulated :=
  (IsOrthogonalDecomposition.of_unique (ι := Unit)).isTriangulated ()

/-- An orthogonal decomposition with indecomposable members: the one of $D(k)$ whose only member is
$D(k)$. -/
theorem isOrthogonalDecomposition_top_and_isIndecomposable :
    IsOrthogonalDecomposition
        (fun _ : Unit ↦ (⊤ : ObjectProperty (DerivedCategory (ModuleCat.{u} k)))) ∧
      ∀ _ : Unit, IsIndecomposable
        (⊤ : ObjectProperty (DerivedCategory (ModuleCat.{u} k))).FullSubcategory :=
  have := ObjectProperty.isEquivalence_ι
    (P := (⊤ : ObjectProperty (DerivedCategory (ModuleCat.{u} k)))) rfl
  ⟨.of_unique, fun _ ↦ (IsIndecomposable.iff_of_isEquivalence (ObjectProperty.ι _)).2
    (isIndecomposable_moduleCat_field k)⟩

end FourierMukai.Examples
