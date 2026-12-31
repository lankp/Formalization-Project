/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/
BrownRepresentabilityFromSizeBound.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/
CartesianBrownRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianEnlargement

/-!
# A generating family of quasi-coherent objects

Let `C` be a category with the chaotic topology and `O` a presheaf of commutative rings on `C`. The
category `QC(O)` has a small family of objects as Brown representability needs it: it detects
nonzero objects, and a morphism from a member to a countable direct sum factors through a direct sum
of members.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.exists_qc_generating_family`: this family.

## References

* [Stacks Project, Tag 0GZ0](https://stacks.math.columbia.edu/tag/0GZ0)
* [Stacks Project, Tag 0GYG](https://stacks.math.columbia.edu/tag/0GYG)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe w u v r

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{r}}

/-- An object of `QC(O)` is zero if and only if it is zero in `D(O)`. -/
lemma isZero_qc_iff_isZero_obj (bc : BaseChangeData.{w} O) (X : QC.{w} bc) :
    IsZero X ↔ IsZero X.obj := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  refine ⟨fun h ↦ by simpa using congrArg (ObjectProperty.ι (fun K ↦ IsQC.{w} bc K)).map h,
    fun h ↦ (ObjectProperty.ι (fun K ↦ IsQC.{w} bc K)).map_injective (by simpa using h)⟩

/-- There is a small family of objects of `QC(O)` of size at most `κ` that contains every such
object up to isomorphism. -/
theorem exists_small_qc_family_of_derivedObjectSize_le (bc : BaseChangeData.{w} O)
    (κ : Cardinal.{max u v r w}) :
    ∃ (ι : Type (max u v r w)) (E : ι → QC.{w} bc),
      (∀ i, derivedObjectSize.{w} O (E i).obj ≤ κ) ∧
        ∀ K : QC.{w} bc, derivedObjectSize.{w} O K.obj ≤ κ → ∃ i, Nonempty (E i ≅ K) := by
  obtain ⟨ι₀, E₀, hsize₀, hcov₀⟩ := exists_small_family_of_derivedObjectSize_le.{w} O κ
  refine ⟨{i : ι₀ // IsQC.{w} bc (E₀ i)}, fun i ↦ ⟨E₀ i.1, i.2⟩, fun i ↦ hsize₀ i.1, ?_⟩
  intro K hK
  obtain ⟨i, hi⟩ := hcov₀ K.obj hK
  exact ⟨⟨i, ObjectProperty.prop_of_iso (fun L ↦ IsQC.{w} bc L) hi.some.symm K.property⟩,
    ⟨ObjectProperty.isoMk (fun L ↦ IsQC.{w} bc L) hi.some⟩⟩

/-- The inclusion `QC(O) ⥤ D(O)` preserves direct sums. -/
private lemma qcι_preservesColimitsOfShape_discrete (bc : BaseChangeData.{w} O) (J : Type*)
    [HasColimitsOfShape (Discrete J) (DMod.{w} O)] :
    PreservesColimitsOfShape (Discrete J) (QCι.{w} bc) :=
  preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape _

/-! ### Small objects and direct sums in `QC(O)` -/

/-- Let `F` be fully faithful and preserve the coproducts of `K` and `E`, and let `fₙ : Eₙ ⟶ Kₙ`. A
morphism `α : X ⟶ ∐ K` factors through `∐ fₙ` if its image under `F` does. -/
private lemma exists_factorization_of_map {A B J : Type*} [Category* A] [Category* B]
    (F : A ⥤ B) [F.Full] [F.Faithful] {K E : J → A} [HasCoproduct K] [HasCoproduct E]
    [HasCoproduct fun n ↦ F.obj (K n)] [HasCoproduct fun n ↦ F.obj (E n)]
    [PreservesColimit (Discrete.functor K) F] [PreservesColimit (Discrete.functor E) F]
    (f : ∀ n, E n ⟶ K n) {X : A} (α : X ⟶ ∐ K) (β : F.obj X ⟶ ∐ fun n ↦ F.obj (E n))
    (h : F.map α ≫ (PreservesCoproduct.iso F K).hom = β ≫ Limits.Sigma.map fun n ↦ F.map (f n)) :
    ∃ γ : X ⟶ ∐ E, α = γ ≫ Limits.Sigma.map f := by
  refine ⟨F.preimage (β ≫ (PreservesCoproduct.iso F E).inv), F.map_injective ?_⟩
  have key : (PreservesCoproduct.iso F E).inv ≫ F.map (Limits.Sigma.map f) =
      (Limits.Sigma.map fun n ↦ F.map (f n)) ≫ (PreservesCoproduct.iso F K).inv := by
    refine Limits.Sigma.hom_ext _ _ fun n ↦ ?_
    simp only [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison,
      Limits.Sigma.ι_map_assoc, ← Functor.map_comp, Limits.Sigma.ι_map]
  rw [F.map_comp, F.map_preimage, Category.assoc, key, ← Category.assoc, ← h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- There is a cardinal `κ` such that every nonzero object of `QC(O)` receives a nonzero morphism
from an object of `QC(O)` of size at most `κ`, and every morphism from an object of `QC(O)` of size
at most `κ` to a countable direct sum in `QC(O)` factors through a direct sum of morphisms from such
objects. -/
theorem exists_cardinal_qc_nonzero_map_and_factorization (bc : BaseChangeData.{w} O)
    (hO : ∀ (V : Cᵒᵖ) (x y : O.obj V), x * y = y * x) :
    ∃ κ : Cardinal.{max u v r w},
      (∀ K : QC.{w} bc, ¬ IsZero K.obj →
          ∃ (E : QC.{w} bc) (f : E ⟶ K), f ≠ 0 ∧ derivedObjectSize.{w} O E.obj ≤ κ) ∧
        (∀ (E : QC.{w} bc) (K : ℕ → QC.{w} bc) (α : E ⟶ ∐ K),
          derivedObjectSize.{w} O E.obj ≤ κ →
          ∃ (E' : ℕ → QC.{w} bc) (f : ∀ n, E' n ⟶ K n) (β : E ⟶ ∐ E'),
            (∀ n, derivedObjectSize.{w} O (E' n).obj ≤ κ) ∧
              α = β ≫ Limits.Sigma.map f) := by
  obtain ⟨κ, hnonzero, hfactor⟩ :=
    exists_cardinal_small_nonzero_map_and_factorization.{w} O bc hO
  refine ⟨κ, hnonzero, fun E K α hE ↦ ?_⟩
  have := qcι_preservesColimitsOfShape_discrete.{w} bc ℕ
  have hP (K : ℕ → QC.{w} bc) : PreservesColimit (Discrete.functor K) (QCι.{w} bc) :=
    PreservesColimitsOfShape.preservesColimit
  have := hP K
  obtain ⟨E', f, β, hsize, h⟩ :=
    hfactor E K ((QCι.{w} bc).map α ≫ (PreservesCoproduct.iso (QCι.{w} bc) K).hom) hE
  have := hP E'
  obtain ⟨γ, hγ⟩ := exists_factorization_of_map (QCι.{w} bc) f α β h
  exact ⟨E', f, γ, hsize, hγ⟩

/-! ### A generating family -/

/-- There is a small family `E` of objects of `QC(O)` such that every nonzero object of `QC(O)`
receives a nonzero morphism from some `E i`, and every morphism from some `E i` to a countable
direct sum `⨁ Xₙ` factors through a direct sum of morphisms `E (jₙ) ⟶ Xₙ`. -/
theorem exists_qc_generating_family (bc : BaseChangeData.{w} O)
    (hO : ∀ (V : Cᵒᵖ) (x y : O.obj V), x * y = y * x) :
    ∃ (ι : Type (max u v r w)) (E : ι → QC.{w} bc),
      (∀ X : QC.{w} bc, ¬ IsZero X → ∃ (i : ι) (f : E i ⟶ X), f ≠ 0) ∧
        ∀ (X : ℕ → QC.{w} bc) (i : ι) (α : E i ⟶ ∐ X),
          ∃ (j : ℕ → ι) (β : ∀ n, E (j n) ⟶ X n) (γ : E i ⟶ ∐ fun n ↦ E (j n)),
            α = γ ≫ Limits.Sigma.map β := by
  classical
  obtain ⟨κ, hnonzero, hfactor⟩ :=
    exists_cardinal_qc_nonzero_map_and_factorization.{w} bc hO
  obtain ⟨ι, E, hsize, hcov⟩ := exists_small_qc_family_of_derivedObjectSize_le.{w} bc κ
  refine ⟨ι, E, ?_, ?_⟩
  · intro X hX
    obtain ⟨E₀, f₀, hf₀, hsz⟩ :=
      hnonzero X (fun hz ↦ hX ((isZero_qc_iff_isZero_obj.{w} bc X).2 hz))
    obtain ⟨i, hi⟩ := hcov E₀ hsz
    refine ⟨i, hi.some.hom ≫ f₀, fun hzero ↦ hf₀ ?_⟩
    calc f₀ = hi.some.inv ≫ hi.some.hom ≫ f₀ := by simp
      _ = 0 := by rw [hzero]; simp
  · intro X i α
    obtain ⟨E', f, β, hE'size, hfac⟩ := hfactor (E i) X α (hsize i)
    have hj : ∀ n : ℕ, ∃ k : ι, Nonempty (E k ≅ E' n) := fun n ↦ hcov (E' n) (hE'size n)
    choose j hjiso using hj
    have ee : ∀ n : ℕ, E (j n) ≅ E' n := fun n ↦ (hjiso n).some
    refine ⟨j, fun n ↦ (ee n).hom ≫ f n, β ≫ Limits.Sigma.map (fun n ↦ (ee n).inv), ?_⟩
    rw [Category.assoc, Limits.Sigma.map_comp_map]
    simp only [Iso.inv_hom_id_assoc]
    exact hfac

end DCAG.ModulesOnACategory.QuasiCoherentEquivalence

end
