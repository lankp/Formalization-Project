/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/DoubleComplex/Convergence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.InducedFiltration
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.PageComplex
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.StablePage
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.Convergence
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages

/-!
# Spectral sequences of double complexes: the second filtration and convergence

The theorem `exists_iso_pages_totalFiltration₂` identifying the first three pages of the spectral
sequence of the second filtration, and the convergence of both spectral sequences for a double
complex with finite diagonals (`isBounded_and_converges_totalFiltration₁`, `...₂`).
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [K.HasTotal (ComplexShape.up ℤ)]

section Convergence

variable {K}

private lemma totalProjector_eq_id (P : ℤ → ℤ → Prop) [∀ i j, Decidable (P i j)] (n : ℤ)
    (hP : ∀ i j, i + j = n → ¬ IsZero ((K.X i).X j) → P i j) :
    K.totalProjector P n = 𝟙 _ := by
  refine HomologicalComplex₂.total.hom_ext _ fun i j h => ?_
  rw [ι_totalProjector, Category.comp_id]
  split_ifs with hij
  · rfl
  · exact ((not_not.mp fun hz => hij (hP i j h hz)).eq_of_src _ _).symm

private lemma totalProjector_eq_zero (P : ℤ → ℤ → Prop) [∀ i j, Decidable (P i j)] (n : ℤ)
    (hP : ∀ i j, i + j = n → ¬ IsZero ((K.X i).X j) → ¬ P i j) :
    K.totalProjector P n = 0 := by
  refine HomologicalComplex₂.total.hom_ext _ fun i j h => ?_
  rw [ι_totalProjector, comp_zero]
  split_ifs with hij
  · exact (not_not.mp fun hz => hP i j h hz hij).eq_of_src _ _
  · rfl

/-- The filtration by a weight is finite in each degree as soon as the weights of the nonzero
summands of each `Tot^n` are bounded. -/
private lemma isDegreewiseFinite_totalFiltration (w : ℤ → ℤ → ℤ)
    (h₁ : ∀ i j, w i j ≤ w (i + 1) j) (h₂ : ∀ i j, w i j ≤ w i (j + 1))
    (hw : ∀ n, ∃ a b : ℤ, ∀ i j, i + j = n → ¬ IsZero ((K.X i).X j) → a ≤ w i j ∧ w i j < b) :
    (K.totalFiltration w h₁ h₂).filtration.IsDegreewiseFinite := by
  intro n
  obtain ⟨a, b, hab⟩ := hw n
  refine ⟨a, b, ?_, ?_⟩
  · have hfac := (imageSubobject_arrow_comp (K.totalProjector (fun i j => a ≤ w i j) n)).trans
      (totalProjector_eq_id _ n fun i j h hz => (hab i j h hz).1)
    have : Epi (imageSubobject (K.totalProjector (fun i j => a ≤ w i j) n)).arrow :=
      epi_of_epi_fac hfac
    exact isIso_of_mono_of_epi (imageSubobject (K.totalProjector (fun i j => a ≤ w i j) n)).arrow
  · have hz : IsZero (imageSubobject (K.totalProjector (fun i j => b ≤ w i j) n) : C) :=
      IsZero.of_mono_eq_zero _ (zero_of_epi_comp _ ((imageSubobject_arrow_comp _).trans
        (totalProjector_eq_zero _ n fun i j h hz => not_le.mpr (hab i j h hz).2)))
    exact hz

/-- If each antidiagonal has finitely many positions satisfying `P`, any function of the position
is bounded on those. -/
private lemma exists_bounds_of_finite (P : ℤ → ℤ → Prop)
    (hK : ∀ n : ℤ, {pq : ℤ × ℤ | pq.1 + pq.2 = n ∧ P pq.1 pq.2}.Finite)
    (f : ℤ × ℤ → ℤ) (n : ℤ) :
    ∃ a b : ℤ, ∀ i j, i + j = n → P i j → a ≤ f (i, j) ∧ f (i, j) < b := by
  obtain ⟨a, ha⟩ := ((hK n).image f).bddBelow
  obtain ⟨b, hb⟩ := ((hK n).image f).bddAbove
  exact ⟨a, b + 1, fun i j h hz => ⟨ha ⟨(i, j), ⟨h, hz⟩, rfl⟩,
    Int.lt_add_one_iff.mpr (hb ⟨(i, j), ⟨h, hz⟩, rfl⟩)⟩⟩

variable (K)

/-- **The first filtration of a diagonally finite double complex is degreewise finite.**  If every
antidiagonal of `K^{•,•}` has only finitely many nonzero terms then the filtration
`F_I^p Tot^n = ⨁_{i + j = n, i ≥ p} K^{i,j}` of `Tot(K^{•,•})` reaches `⊤` and `⊥` in each degree.

This is the hypothesis of [Stacks, Tag 012W] and of every convergence statement built on it, so
it is stated separately from `isBounded_and_converges_totalFiltration₁` for consumers which hold
the spectral sequence of `Tot(K^{•,•})` in some other presentation. -/
public lemma isDegreewiseFinite_totalFiltration₁
    (hK : ∀ n : ℤ, {pq : ℤ × ℤ | pq.1 + pq.2 = n ∧ ¬ IsZero ((K.X pq.1).X pq.2)}.Finite) :
    K.totalFiltration₁.filtration.IsDegreewiseFinite := by
  exact isDegreewiseFinite_totalFiltration _ _ _ (exists_bounds_of_finite _ hK Prod.fst)

/-- **Stacks 0132, the first filtration.** If every diagonal of the double complex `K^{•,•}` has
only finitely many nonzero terms, then the spectral sequence `E` of `Tot(K^{•,•})` filtered by the
first coordinate, presented as in `CochainComplex.isBounded_and_converges_of_isDegreewiseFinite`, is
bounded, the filtration it induces on each `H^n(Tot(K^{•,•}))` is finite, `E` converges to
`H^*(Tot(K^{•,•}))`, and a weak Serre subcategory containing one whole page of `E` contains every
`H^n(Tot(K^{•,•}))`. -/
@[stacks 0132]
public theorem isBounded_and_converges_totalFiltration₁
    (hK : ∀ n : ℤ, {pq : ℤ × ℤ | pq.1 + pq.2 = n ∧ ¬ IsZero ((K.X pq.1).X pq.2)}.Finite)
    (F : ∀ (_p n : ℤ), Subobject (K.totalFiltration₁.X.X n))
    (hF : ∀ p n : ℤ, F p n = Subobject.mk ((K.totalFiltration₁.filtration.ι.app (op p)).f n))
    (Z : ∀ (_r _p n : ℤ), Subobject (K.totalFiltration₁.X.X n))
    (hZ : ∀ r p n : ℤ, Z r p n =
      F p n ⊓ (Subobject.pullback (K.totalFiltration₁.X.d n (n + 1))).obj (F (p + r) (n + 1)))
    (D : ∀ (_r _p n : ℤ), Subobject (K.totalFiltration₁.X.X n))
    (hD : ∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
      (Subobject.«exists» (K.totalFiltration₁.X.d (n - 1) n)).obj (Z (r - 1) (p - r + 1) (n - 1)))
    (FH : ∀ (n _p : ℤ), Subobject (K.totalFiltration₁.X.homology n))
    (hFH : ∀ n p : ℤ, FH n p =
      imageSubobject
        (HomologicalComplex.homologyMap (K.totalFiltration₁.filtration.ι.app (op p)) n))
    (E : CohomologicalSpectralSequence C 0)
    (hE : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (_ : n = p + q), (E.page r hr).X (p, q) ≅
      cokernel (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n))) :
    (∀ n : ℤ, {p : ℤ | ¬ IsZero ((E.page 0 le_rfl).X (p, n - p))}.Finite) ∧
    (∀ n : ℤ, ∃ a b : ℤ, a ≤ b ∧ FH n a = ⊤ ∧ FH n b = ⊥) ∧
    (∀ p q : ℤ, ∃ b : ℤ, ∀ (r : ℤ) (hr : 0 ≤ r), b ≤ r →
      (E.page r hr).d (p, q) (p + r, q - r + 1) = 0) ∧
    (∀ p n : ℤ,
      IsGLB (Set.range fun r : ℕ =>
          F p n ⊓ (Subobject.pullback (K.totalFiltration₁.X.d n (n + 1))).obj (F (p + r) (n + 1))
            ⊔ F (p + 1) n)
        (kernelSubobject (K.totalFiltration₁.X.d n (n + 1)) ⊓ F p n ⊔ F (p + 1) n) ∧
      IsLUB (Set.range fun r : ℕ =>
          F p n ⊓ (Subobject.«exists» (K.totalFiltration₁.X.d (n - 1) n)).obj (F (p - r) (n - 1))
            ⊔ F (p + 1) n)
        (imageSubobject (K.totalFiltration₁.X.d (n - 1) n) ⊓ F p n ⊔ F (p + 1) n)) ∧
    (∀ (P : ObjectProperty C) [P.IsWeakSerreClass] (r : ℤ) (hr : 0 ≤ r),
      (∀ p q : ℤ, P ((E.page r hr).X (p, q))) → ∀ n : ℤ, P (K.totalFiltration₁.X.homology n)) :=
  CochainComplex.isBounded_and_converges_of_isDegreewiseFinite _
    (K.isDegreewiseFinite_totalFiltration₁ hK) F hF Z hZ D hD FH hFH E hE

end Convergence

end HomologicalComplex₂
