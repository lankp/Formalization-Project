/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/PerfectApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Approximation of an object of the derived category

A morphism `α : P ⟶ E` of the derived category of an abelian category approximates `E` from `m` if
`H^i(α)` is an isomorphism for `i > m` and an epimorphism for `i = m`.

## Main definitions

* `DerivedCategory.ApproximatesFrom`: this condition.

## Main results

* `DerivedCategory.approximatesFrom_iff_isZero_homology_obj₃`: the condition holds if and only if
  the cohomology of the cone of `α` is zero in the degrees `≥ m`.
* `DerivedCategory.exists_approximatesFrom_of_triangle`: let `P ⟶ E ⟶ E' ⟶ P⟦1⟧` be a distinguished
  triangle and `P' ⟶ E'` a morphism that approximates `E'` from `m`. Then there are a distinguished
  triangle `P ⟶ P'' ⟶ P' ⟶ P⟦1⟧` and a morphism `P'' ⟶ E` that approximates `E` from `m`.
* `DerivedCategory.exists_approximatesFrom_of_step`: the approximation by an induction on the degree
  above which the cohomology is zero.

## References

* [Stacks Project, Tag 08EM](https://stacks.math.columbia.edu/tag/08EM)
* [Stacks Project, Tag 08EQ](https://stacks.math.columbia.edu/tag/08EQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The morphism `α : P ⟶ E` approximates `E` from `m`: the map `H^i(α)` is an isomorphism for
`i > m` and an epimorphism for `i = m`. -/
def ApproximatesFrom {P E : DerivedCategory C} (α : P ⟶ E) (m : ℤ) : Prop :=
  (∀ i : ℤ, m < i → IsIso ((homologyFunctor C i).map α)) ∧
    Epi ((homologyFunctor C m).map α)

namespace HomologySequence

/-- Let `X ⟶ Y ⟶ Z` be part of a distinguished triangle. If `H^i(X) ⟶ H^i(Y)` is an epimorphism and
`H^i(Z) ⟶ H^{i+1}(X)` is zero, then `H^i(Z)` is zero. -/
private theorem isZero_homology_obj₃_of_δ_eq_zero_of_epi (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang _) (i : ℤ) (hδ : HomologySequence.δ T i (i + 1) rfl = 0)
    (hmor₁ : Epi ((homologyFunctor C i).map T.mor₁)) :
    IsZero ((homologyFunctor C i).obj T.obj₃) :=
  have : Epi (0 : (homologyFunctor C i).obj T.obj₂ ⟶ (homologyFunctor C i).obj T.obj₃) :=
    (HomologySequence.epi_homologyMap_mor₁_iff T hT i).1 hmor₁ ▸
      (HomologySequence.epi_homologyMap_mor₂_iff T hT i (i + 1) rfl).2 hδ
  IsZero.of_epi_zero ((homologyFunctor C i).obj T.obj₂) _

/-- Let `X ⟶ Y ⟶ Z` be part of a distinguished triangle. If the cohomology of `X` and `Y` is zero in
the degrees `> t` and `H^t(X) ⟶ H^t(Y)` is an epimorphism, then the cohomology of `Z` is zero in the
degrees `≥ t`. -/
theorem isZero_homology_obj₃_of_epi_top (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang _) (t : ℤ)
    (h₁ : ∀ i : ℤ, t < i → IsZero ((homologyFunctor C i).obj T.obj₁))
    (h₂ : ∀ i : ℤ, t < i → IsZero ((homologyFunctor C i).obj T.obj₂))
    (hepi : Epi ((homologyFunctor C t).map T.mor₁)) :
    ∀ i : ℤ, t ≤ i → IsZero ((homologyFunctor C i).obj T.obj₃) := by
  intro i hi
  refine isZero_homology_obj₃_of_δ_eq_zero_of_epi T hT i ((h₁ (i + 1) (by lia)).eq_of_tgt _ _) ?_
  rcases eq_or_lt_of_le hi with h | h
  · exact h ▸ hepi
  · exact ⟨fun g₁ g₂ _ ↦ (h₂ i h).eq_of_src g₁ g₂⟩

end HomologySequence

/-- Let `P ⟶ E ⟶ Q` be part of a distinguished triangle. The morphism `P ⟶ E` approximates `E` from
`m` if and only if the cohomology of `Q` is zero in the degrees `≥ m`. -/
theorem approximatesFrom_iff_isZero_homology_obj₃ (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang _) (m : ℤ) :
    ApproximatesFrom T.mor₁ m ↔
      ∀ i : ℤ, m ≤ i → IsZero ((homologyFunctor C i).obj T.obj₃) := by
  constructor
  · rintro ⟨hiso, hepi⟩ i hi
    have hmono : Mono ((homologyFunctor C (i + 1)).map T.mor₁) := by
      have := hiso (i + 1) (by lia)
      infer_instance
    refine HomologySequence.isZero_homology_obj₃_of_δ_eq_zero_of_epi T hT i
      ((HomologySequence.mono_homologyMap_mor₁_iff T hT i (i + 1) rfl).1 hmono) ?_
    rcases eq_or_lt_of_le hi with h | h
    · exact h ▸ hepi
    · have := hiso i h
      infer_instance
  · intro hvan
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hepi : Epi ((homologyFunctor C i).map T.mor₁) :=
        (HomologySequence.epi_homologyMap_mor₁_iff T hT i).2
          ((hvan i hi.le).eq_of_tgt _ _)
      have hmono : Mono ((homologyFunctor C i).map T.mor₁) :=
        (HomologySequence.mono_homologyMap_mor₁_iff T hT (i - 1) i (by lia)).2
          ((hvan (i - 1) (by lia)).eq_of_src _ _)
      exact isIso_of_mono_of_epi _
    · exact (HomologySequence.epi_homologyMap_mor₁_iff T hT m).2
        ((hvan m le_rfl).eq_of_tgt _ _)

/-- The isomorphism `H^i(X⟦1⟧) ≅ H^{i+1}(X)`, natural in `X`. -/
noncomputable def homologyShiftIso (i : ℤ) :
    shiftFunctor (DerivedCategory C) (1 : ℤ) ⋙ homologyFunctor C i ≅
      homologyFunctor C (i + 1) :=
  (homologyFunctor C 0).shiftIso 1 i (i + 1) (by lia)

/-- The object `H^i(X⟦1⟧)` is zero if and only if `H^{i+1}(X)` is. -/
theorem isZero_homology_shift_iff (X : DerivedCategory C) (i : ℤ) :
    IsZero ((homologyFunctor C i).obj (X⟦(1 : ℤ)⟧)) ↔
      IsZero ((homologyFunctor C (i + 1)).obj X) :=
  ⟨fun h ↦ h.of_iso ((homologyShiftIso i).app X).symm,
    fun h ↦ h.of_iso ((homologyShiftIso i).app X)⟩

/-- If the maps `H^i(f)` and `H^{i+k}(g)` are isomorphic for all `i`, then `f` approximates from `m`
if and only if `g` approximates from `m + k`. -/
private theorem approximatesFrom_iff_of_arrow_iso {P E P' E' : DerivedCategory C} {f : P ⟶ E}
    {g : P' ⟶ E'} {k : ℤ} (e : ∀ i j : ℤ, i + k = j → Nonempty (Arrow.mk
      ((homologyFunctor C i).map f) ≅ Arrow.mk ((homologyFunctor C j).map g))) (m : ℤ) :
    ApproximatesFrom f m ↔ ApproximatesFrom g (m + k) := by
  have h (i j : ℤ) (hij : i + k = j) :
      IsIso ((homologyFunctor C i).map f) ↔ IsIso ((homologyFunctor C j).map g) :=
    (MorphismProperty.isomorphisms C).arrow_mk_iso_iff (e i j hij).some
  refine and_congr ⟨fun H i hi ↦ ?_, fun H i hi ↦ (h i _ rfl).2 (H _ (by lia))⟩
    ((MorphismProperty.epimorphisms C).arrow_mk_iso_iff (e m _ rfl).some)
  exact (h (i - k) i (by lia)).1 (H _ (by lia))

/-- The shift `f⟦1⟧` approximates from `m` if and only if `f` approximates from `m + 1`. -/
theorem approximatesFrom_shift_one_iff {P E : DerivedCategory C} (f : P ⟶ E) (m : ℤ) :
    ApproximatesFrom (f⟦(1 : ℤ)⟧') m ↔ ApproximatesFrom f (m + 1) :=
  approximatesFrom_iff_of_arrow_iso (by
    rintro i _ rfl
    exact ⟨Arrow.isoOfNatIso (homologyShiftIso i) (Arrow.mk f)⟩) m

/-- The composite of an isomorphism with `f` approximates from `m` if and only if `f` does. -/
theorem approximatesFrom_iso_comp_iff {P P' E : DerivedCategory C} (e : P' ≅ P) (f : P ⟶ E)
    (m : ℤ) : ApproximatesFrom (e.hom ≫ f) m ↔ ApproximatesFrom f m := by
  simpa using approximatesFrom_iff_of_arrow_iso (f := e.hom ≫ f) (g := f) (k := 0) (by
    intro i j hij
    obtain rfl : i = j := by lia
    exact ⟨(homologyFunctor C i).mapArrow.mapIso
      (Arrow.isoMk (f := .mk (e.hom ≫ f)) (g := .mk f) e (Iso.refl _))⟩) m

/-- The composite of `f` with an isomorphism approximates from `m` if and only if `f` does. -/
theorem approximatesFrom_comp_iso_iff {P E E' : DerivedCategory C} (f : P ⟶ E) (e : E ≅ E')
    (m : ℤ) : ApproximatesFrom (f ≫ e.hom) m ↔ ApproximatesFrom f m := by
  simpa using approximatesFrom_iff_of_arrow_iso (f := f ≫ e.hom) (g := f) (k := 0) (by
    intro i j hij
    obtain rfl : i = j := by lia
    exact ⟨(homologyFunctor C i).mapArrow.mapIso
      (Arrow.isoMk (f := .mk (f ≫ e.hom)) (g := .mk f) (Iso.refl _) e.symm)⟩) m

/-- Let `P ⟶ E ⟶ E' ⟶ P⟦1⟧` be a distinguished triangle, and let `α : P' ⟶ E'` approximate `E'` from
`m`. There are a distinguished triangle `P ⟶ P'' ⟶ P' ⟶ P⟦1⟧` and a morphism `P'' ⟶ E` that
approximates `E` from `m`. -/
theorem exists_approximatesFrom_of_triangle [IsTriangulated (DerivedCategory C)]
    (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) (m : ℤ)
    {P' : DerivedCategory C} (α : P' ⟶ T.obj₃) (hα : ApproximatesFrom α m) :
    ∃ (P'' : DerivedCategory C) (u : T.obj₁ ⟶ P'') (v : P'' ⟶ P'),
      Triangle.mk u v (α ≫ T.mor₃) ∈ distTriang (DerivedCategory C) ∧
        ∃ φ : P'' ⟶ T.obj₂, ApproximatesFrom φ m := by
  obtain ⟨Cα, v₁₂, w₁₂, h₁₂⟩ := distinguished_cocone_triangle α
  obtain ⟨P'', u, v, h₁₃'⟩ := distinguished_cocone_triangle₂ (α ≫ T.mor₃)
  have h₂₃ : Triangle.mk T.mor₃ (-T.mor₁⟦(1 : ℤ)⟧') (-T.mor₂⟦(1 : ℤ)⟧') ∈
      distTriang (DerivedCategory C) := rot_of_distTriang _ (rot_of_distTriang _ hT)
  have h₁₃ : Triangle.mk (α ≫ T.mor₃) (-u⟦(1 : ℤ)⟧') (-v⟦(1 : ℤ)⟧') ∈
      distTriang (DerivedCategory C) := rot_of_distTriang _ (rot_of_distTriang _ h₁₃')
  have oct := someOctahedron (u₁₂ := α) (u₂₃ := T.mor₃) rfl h₁₂ h₂₃ h₁₃
  have hshift : ApproximatesFrom oct.m₃ (m - 1) :=
    (approximatesFrom_iff_isZero_homology_obj₃ _ (rot_of_distTriang _ oct.mem) _).2 fun i hi ↦
      (isZero_homology_shift_iff Cα i).2 ((approximatesFrom_iff_isZero_homology_obj₃
        (Triangle.mk α v₁₂ w₁₂) h₁₂ m).1 hα (i + 1) (by lia))
  refine ⟨P'', u, v, h₁₃', (shiftFunctor (DerivedCategory C) (1 : ℤ)).preimage oct.m₃, ?_⟩
  rw [← sub_add_cancel m 1, ← approximatesFrom_shift_one_iff, Functor.map_preimage]
  exact hshift

/-- If the cohomology of `P` and `E` is zero in the degrees `≥ m`, then every morphism `P ⟶ E`
approximates `E` from `m`. -/
theorem approximatesFrom_of_isZero {P E : DerivedCategory C} (α : P ⟶ E) (m : ℤ)
    (hP : ∀ i : ℤ, m ≤ i → IsZero ((homologyFunctor C i).obj P))
    (hE : ∀ i : ℤ, m ≤ i → IsZero ((homologyFunctor C i).obj E)) :
    ApproximatesFrom α m :=
  ⟨fun i hi ↦ ⟨⟨0, (hP i hi.le).eq_of_src _ _, (hE i hi.le).eq_of_tgt _ _⟩⟩,
    ⟨fun g₁ g₂ _ ↦ (hE m le_rfl).eq_of_src g₁ g₂⟩⟩

/-- Let `Q` and `R` be properties of objects such that

* in a distinguished triangle whose outer objects have `R`, the middle one has `R`;
* in a distinguished triangle whose first object has `R` and whose second has `Q`, the third has
  `Q`;
* for every `E` with `Q` and cohomology zero above some `t ≥ m` there is a morphism `P ⟶ E` that is
  an epimorphism on `H^t`, where `P` has `R` and cohomology zero above `t`.

Then for every `E` with `Q` whose cohomology is bounded above there is a morphism `P ⟶ E` that
approximates `E` from `m`, where `P` has `R`. -/
theorem exists_approximatesFrom_of_step [IsTriangulated (DerivedCategory C)]
    (Q R : DerivedCategory C → Prop) (m : ℤ)
    (hR : ∀ (A B D : DerivedCategory C) (u : A ⟶ B) (v : B ⟶ D) (w : D ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang (DerivedCategory C) → R A → R D → R B)
    (hQ : ∀ T : Triangle (DerivedCategory C), T ∈ distTriang (DerivedCategory C) →
      R T.obj₁ → Q T.obj₂ → Q T.obj₃)
    (hstep : ∀ (E : DerivedCategory C), Q E → ∀ t : ℤ, m ≤ t →
      (∀ i : ℤ, t < i → IsZero ((homologyFunctor C i).obj E)) →
      ∃ P : DerivedCategory C, R P ∧
        (∀ i : ℤ, t < i → IsZero ((homologyFunctor C i).obj P)) ∧
        ∃ α : P ⟶ E, Epi ((homologyFunctor C t).map α))
    (E : DerivedCategory C) (hE : Q E) (t : ℤ)
    (hvan : ∀ i : ℤ, t < i → IsZero ((homologyFunctor C i).obj E)) :
    ∃ P : DerivedCategory C, R P ∧ ∃ α : P ⟶ E, ApproximatesFrom α m := by
  suffices H : ∀ (n : ℕ) (F : DerivedCategory C), Q F →
      (∀ i : ℤ, m + n < i → IsZero ((homologyFunctor C i).obj F)) →
      ∃ P : DerivedCategory C, R P ∧ ∃ α : P ⟶ F, ApproximatesFrom α m from
    H (t - m).toNat E hE fun i hi ↦ hvan i (by lia)
  intro n
  induction n with
  | zero =>
    intro F hF hvanF
    obtain ⟨P, hP, hPvan, α, hα⟩ := hstep F hF m le_rfl fun i hi ↦ hvanF i (by lia)
    exact ⟨P, hP, α, fun i hi ↦
      ⟨⟨0, (hPvan i hi).eq_of_src _ _, (hvanF i (by lia)).eq_of_tgt _ _⟩⟩, hα⟩
  | succ n ih =>
    intro F hF hvanF
    obtain ⟨P, hP, hPvan, α, hα⟩ := hstep F hF (m + (n + 1 : ℕ)) (by lia) hvanF
    obtain ⟨F', g, h, hT⟩ := distinguished_cocone_triangle α
    have hF' := HomologySequence.isZero_homology_obj₃_of_epi_top (Triangle.mk α g h) hT _
      hPvan hvanF hα
    obtain ⟨P', hP', α', hα'⟩ := ih F' (hQ (Triangle.mk α g h) hT hP hF) fun i hi ↦
      hF' i (by lia)
    obtain ⟨P'', u, v, hT'', φ, hφ⟩ :=
      exists_approximatesFrom_of_triangle (Triangle.mk α g h) hT m α' hα'
    exact ⟨P'', hR _ _ _ u v _ hT'' hP hP', φ, hφ⟩

end DerivedCategory
