/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/MonoHomologyProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.Categories.EssentiallyConstant.Defs
public import Preliminaries.CohomologyOnSites.DerivedLimit.OlssonLaszloSituation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler

/-!
# The first derived limit of an eventually constant system

An inverse system of abelian groups whose transition maps are isomorphisms from some index on has
no first derived limit.  With the long exact sequence of a distinguished triangle this gives the
injectivity of the map from a derived limit to a term far out in the system.

## Main results

* `isZero_cokernel_difference_of_eventually_iso`: the cokernel of `(xₙ) ↦ (xₙ - xₙ₊₁)` vanishes.
* `mono_homology_eval_of_epi`: an epimorphism on `H^{m-1}` of the second map of a distinguished
  triangle gives a monomorphism on `H^m` of the first.

## References

* [Stacks Project, Tag 0D61](https://stacks.math.columbia.edu/tag/0D61)
* [Stacks Project, Tag 0D6L](https://stacks.math.columbia.edu/tag/0D6L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w

/-- If the transition maps of an inverse system are isomorphisms from the index `N` on, then all
transition maps to the index `N` are isomorphisms. -/
lemma isIso_map_to_of_successive_isIso {D : Type*} [Category* D] (F : ℕᵒᵖ ⥤ D) (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)).op))
    (n : ℕ) (hn : N ≤ n) : IsIso (F.map (homOfLE hn).op) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (homOfLE (le_refl N)).op = 𝟙 (Opposite.op N) from Subsingleton.elim _ _, F.map_id]
    infer_instance
  | succ n hn ih =>
    have := h n hn
    rw [show (homOfLE (Nat.le_succ_of_le hn)).op =
      (homOfLE (Nat.le_succ n)).op ≫ (homOfLE hn).op from Subsingleton.elim _ _, F.map_comp]
    infer_instance

/-- The first derived limit of an eventually constant inverse system of abelian groups vanishes. -/
lemma isZero_firstDerivedLimit_of_eventually_iso
    (F : ℕᵒᵖ ⥤ AddCommGrpCat.{w}) (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)).op)) :
    IsZero (Rlim.firstDerivedLimit F) := by
  have : HasDerivedCategory Ab.{w} := HasDerivedCategory.standard _
  have : HasDerivedCategory Rlim.InvSystemAb.{w} := HasDerivedCategory.standard _
  have : (lim : Rlim.InvSystemAb.{w} ⥤ Ab.{w}).Additive :=
    Functor.additive_of_preserves_binary_products _
  have hto : F.IsEventuallyConstantTo (Opposite.op N) := by
    intro i f
    have hi := isIso_map_to_of_successive_isIso F N h i.unop (leOfHom f.unop)
    convert hi using 1
    exact congrArg F.map (Subsingleton.elim _ _)
  have hpro : CategoryTheory.EssentiallyConstantPro.IsEssentiallyConstantPro F :=
    (CategoryTheory.EssentiallyConstantPro.isEssentiallyConstantPro_iff_op F).mpr
      (CategoryTheory.isEssentiallyConstantInverseSystem_of_isEventuallyConstantTo hto)
  have hML : (F ⋙ forget Ab.{w}).IsMittagLeffler :=
    isMittagLeffler_of_isEssentiallyConstantPro F hpro
  obtain ⟨RF, α, hRF, _⟩ := Rlim.lim_hasRightDerivedFunctor_and_computations.{w}
  have hlim :=
    (Rlim.isMittagLeffler_iff_isZero_rightDerivedLim_one_and_countable_coproduct
      F RF α hRF).mp hML
  obtain ⟨e⟩ := Rlim.firstDerivedLimit_iso_cokernel_of_isRightDerivedFunctor RF α hRF F
  exact hlim.1.of_iso e.symm

/-- For an eventually constant inverse system of abelian groups, the cokernel of the endomorphism
`(xₙ) ↦ (xₙ - xₙ₊₁)` of the product vanishes. -/
lemma isZero_cokernel_difference_of_eventually_iso
    (F : ℕᵒᵖ ⥤ AddCommGrpCat.{w}) (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_succ n)).op)) :
    IsZero (cokernel (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ F.obj ⟨n⟩) (n + 1) ≫ F.map (homOfLE (Nat.le_succ n)).op)) := by
  rw [← Rlim.delta_eq_lift]
  exact isZero_firstDerivedLimit_of_eventually_iso F N h

/-- Let `E` be an exact functor. If it takes `H^{m-1}` of the second map of a distinguished triangle
to an epimorphism, it takes `H^m` of the first map to a monomorphism. -/
theorem mono_homology_eval_of_epi {A B : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] [Category* B]
    [Abelian B] (E : A ⥤ B) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (T : Triangle (DerivedCategory A)) (hT : T ∈ distTriang _) (m : ℤ)
    [Epi (E.map ((DerivedCategory.homologyFunctor A (m - 1)).map T.mor₂))] :
    Mono (E.map ((DerivedCategory.homologyFunctor A m).map T.mor₁)) := by
  have hd : E.map (DerivedCategory.HomologySequence.δ T (m - 1) m (by lia)) = 0 := by
    apply (cancel_epi (E.map ((DerivedCategory.homologyFunctor A (m - 1)).map T.mor₂))).1
    rw [← E.map_comp, DerivedCategory.HomologySequence.comp_δ T hT (m - 1) m (by lia),
      E.map_zero, comp_zero]
  have he := (DerivedCategory.HomologySequence.exact₁ T hT (m - 1) m (by lia)).map E
  exact (ShortComplex.exact_iff_mono _ hd).1 he
