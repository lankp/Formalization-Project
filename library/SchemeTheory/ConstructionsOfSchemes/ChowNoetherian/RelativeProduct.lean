/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowNoetherian/RelativeProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.SegreProdIso.Main
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace

/-!
# Finite families of immersions into relative projective spaces

Finitely many immersions of a scheme `X` into projective spaces over `S` factor through one
immersion into a closed subscheme of a single projective space over `S`, by the Segre embeddings
[Stacks, Tag 01WD].

## Main results

* `exists_chartEnvelope`, `exists_chartEnvelope_of_finite`: for a nonempty list, or a finite
  nonempty family, of immersions `j i : X ⟶ ℙ^{n i}_S` over `S` there are a closed subscheme `P` of
  a projective space over `S`, an immersion `X ⟶ P` over `S` and, for each `i`, a morphism
  `P ⟶ ℙ^{n i}_S` over `S` through which `j i` factors.

## References

* [Stacks Project, Tag 0200](https://stacks.math.columbia.edu/tag/0200)
* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u v

variable {X S : Scheme.{u}}

/-- The fibre product over `S` of two projective spaces over `S` has a closed immersion over `S`
into a projective space over `S`. -/
private theorem exists_isClosedImmersion_pullback_projectiveSpace (n m : ℕ) (S : Scheme.{u}) :
    ∃ (N : ℕ)
      (e : pullback (ProjectiveSpace n S ↘ S) (ProjectiveSpace m S ↘ S) ⟶ ProjectiveSpace N S),
      IsClosedImmersion e ∧ e ≫ (ProjectiveSpace N S ↘ S) =
        pullback.fst (ProjectiveSpace n S ↘ S) (ProjectiveSpace m S ↘ S) ≫
          (ProjectiveSpace n S ↘ S) :=
  ⟨n * m + n + m, DCAG.AlgebraicGeometry.SegreProdIso.exists_segreEmbedding n m S⟩

/-- If `Q` is a closed subscheme of `P` over `S`, then `Y ×_S Q` is a closed subscheme of `Y ×_S P`
over `Y`. -/
private theorem exists_isClosedImmersion_pullback {Y P Q : Scheme.{u}} (p : Y ⟶ S) {q : Q ⟶ S}
    {d : P ⟶ S} {c : Q ⟶ P} [IsClosedImmersion c] (hcq : c ≫ d = q) :
    ∃ k : pullback p q ⟶ pullback p d,
      IsClosedImmersion k ∧ k ≫ pullback.fst p d = pullback.fst p q :=
  have hbig : IsPullback (pullback.snd p q)
      (pullback.map p q p d (𝟙 Y) c (𝟙 S) (by simp) (by simp [hcq]) ≫ pullback.fst p d)
      (c ≫ d) p := by
    simpa [hcq] using (IsPullback.of_hasPullback p q).flip
  ⟨_, MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (hbig.of_bot (by simp) (IsPullback.of_hasPullback p d).flip) ‹IsClosedImmersion c›,
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)⟩

/-- Let `j i : X ⟶ ℙ^{n i}_S` be immersions over `S`. For a nonempty list of indices there are a
closed subscheme `P` of a projective space over `S`, an immersion `X ⟶ P` over `S` and, for each `i`
in the list, a morphism `P ⟶ ℙ^{n i}_S` over `S` through which `j i` factors. -/
theorem exists_chartEnvelope {f : X ⟶ S} {I : Type v} (n : I → ℕ)
    (j : ∀ i, X ⟶ ProjectiveSpace (n i) S) (hj : ∀ i, IsImmersion (j i))
    (hcomm : ∀ i, j i ≫ (ProjectiveSpace (n i) S ↘ S) = f) :
    ∀ l : List I, l ≠ [] →
      ∃ (P : Scheme.{u}) (q : P ⟶ S) (N : ℕ) (c : P ⟶ ProjectiveSpace N S) (a : X ⟶ P),
        IsClosedImmersion c ∧ c ≫ (ProjectiveSpace N S ↘ S) = q ∧
          IsImmersion a ∧ a ≫ q = f ∧
          ∀ i ∈ l, ∃ ri : P ⟶ ProjectiveSpace (n i) S,
            ri ≫ (ProjectiveSpace (n i) S ↘ S) = q ∧ a ≫ ri = j i := by
  intro l
  induction l with
  | nil => simp
  | cons i₀ rest ih =>
      intro _
      cases rest with
      | nil =>
          refine ⟨ProjectiveSpace (n i₀) S, ProjectiveSpace (n i₀) S ↘ S, n i₀, 𝟙 _, j i₀,
            inferInstance, Category.id_comp _, hj i₀, hcomm i₀, fun i hi ↦ ?_⟩
          obtain rfl : i = i₀ := by simpa using hi
          exact ⟨𝟙 _, Category.id_comp _, Category.comp_id _⟩
      | cons i₁ tail =>
          obtain ⟨P, q, N, c, a, hc, hcq, -, haq, hr⟩ := ih (List.cons_ne_nil _ _)
          let p : ProjectiveSpace (n i₀) S ⟶ S := ProjectiveSpace (n i₀) S ↘ S
          let a' : X ⟶ pullback p q := pullback.lift (j i₀) a ((hcomm i₀).trans haq.symm)
          have ha'fst : a' ≫ pullback.fst p q = j i₀ := pullback.lift_fst _ _ _
          have ha'snd : a' ≫ pullback.snd p q = a := pullback.lift_snd _ _ _
          obtain ⟨k, _, hkfst⟩ := exists_isClosedImmersion_pullback p hcq
          obtain ⟨M, e, _, hebase⟩ := exists_isClosedImmersion_pullback_projectiveSpace (n i₀) N S
          refine ⟨pullback p q, pullback.fst p q ≫ p, M, k ≫ e, a', inferInstance,
            ?_, ?_, ?_, ?_⟩
          · rw [Category.assoc, hebase, ← Category.assoc, hkfst]
          · have : IsImmersion (a' ≫ pullback.fst p q) := ha'fst ▸ hj i₀
            exact IsImmersion.of_comp a' (pullback.fst p q)
          · rw [← Category.assoc, ha'fst, hcomm i₀]
          · rintro i (_ | ⟨_, h⟩)
            · exact ⟨pullback.fst p q, rfl, ha'fst⟩
            · obtain ⟨ri, hri, hari⟩ := hr i h
              exact ⟨pullback.snd p q ≫ ri, by rw [Category.assoc, hri, pullback.condition],
                by rw [← Category.assoc, ha'snd, hari]⟩

/-- Let `j i : X ⟶ ℙ^{n i}_S` be a finite nonempty family of immersions over `S`. There are a closed
subscheme `P` of a projective space over `S`, an immersion `X ⟶ P` over `S` and, for each `i`, a
morphism `P ⟶ ℙ^{n i}_S` over `S` through which `j i` factors. -/
theorem exists_chartEnvelope_of_finite {f : X ⟶ S} {I : Type v}
    [Finite I] [Nonempty I] (n : I → ℕ) (j : ∀ i, X ⟶ ProjectiveSpace (n i) S)
    (hj : ∀ i, IsImmersion (j i)) (hcomm : ∀ i, j i ≫ (ProjectiveSpace (n i) S ↘ S) = f) :
    ∃ (P : Scheme.{u}) (q : P ⟶ S) (N : ℕ) (c : P ⟶ ProjectiveSpace N S) (a : X ⟶ P),
      IsClosedImmersion c ∧ c ≫ (ProjectiveSpace N S ↘ S) = q ∧
        IsImmersion a ∧ a ≫ q = f ∧
        ∀ i, ∃ ri : P ⟶ ProjectiveSpace (n i) S,
          ri ≫ (ProjectiveSpace (n i) S ↘ S) = q ∧ a ≫ ri = j i := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have hne : (Finset.univ : Finset I).toList ≠ [] := by
    simp [Finset.toList_eq_nil, Finset.univ_nonempty.ne_empty]
  obtain ⟨P, q, N, c, a, hc, hcq, ha, haq, hr⟩ := exists_chartEnvelope n j hj hcomm _ hne
  exact ⟨P, q, N, c, a, hc, hcq, ha, haq, fun i ↦ hr i (by simp)⟩

end AlgebraicGeometry
