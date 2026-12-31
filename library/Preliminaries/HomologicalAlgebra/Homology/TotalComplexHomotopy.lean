/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/Algebra/Homology/TotalComplexHomotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.TotalComplex

/-!
# Homotopies on total complexes

## Main definitions

* `HomologicalComplex₂.totalMapHomotopy₂`: a homotopy between two morphisms of double complexes,
  as complexes of rows, gives a homotopy on the total complexes.

## References

* [Stacks Project, Tag 0G6A](https://stacks.math.columbia.edu/tag/0G6A)
-/

@[expose] public section

open CategoryTheory Category Limits

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Preadditive C] {I₁ I₂ I₁₂ : Type*}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  {K L : HomologicalComplex₂ C c₁ c₂} {f g : K ⟶ L}

section second

variable (h₂ : Homotopy ((flipFunctor C c₁ c₂).map f) ((flipFunctor C c₁ c₂).map g))
  (c₁₂ : ComplexShape I₁₂) [DecidableEq I₁₂] [TotalComplexShape c₁ c₂ c₁₂]
  [K.HasTotal c₁₂] [L.HasTotal c₁₂]

namespace totalMapHomotopy

/-- The component `K^{i₁,i₂} ⟶ L^{i₁,i₂'}` of a homotopy between two morphisms of the flipped
double complexes. -/
def rowHom (i₂ i₂' : I₂) (i₁ : I₁) : (K.X i₁).X i₂ ⟶ (L.X i₁).X i₂' := (h₂.hom i₂ i₂').f i₁

attribute [local implicit_reducible] HomologicalComplex₂.flipFunctor HomologicalComplex₂.flip

/-- The component from `i₂` to `i₂'` is zero unless `i₂'` precedes `i₂`. -/
lemma rowHom_zero (i₂ i₂' : I₂) (i₁ : I₁) (hi : ¬ c₂.Rel i₂' i₂) : rowHom h₂ i₂ i₂' i₁ = 0 := by
  dsimp only [rowHom]
  rw [h₂.zero _ _ hi, HomologicalComplex.zero_f]

/-- The components of the homotopy commute with the first differentials. -/
@[reassoc]
lemma rowHom_comm (i₂ i₂' : I₂) (i₁ i₁' : I₁) :
    rowHom h₂ i₂ i₂' i₁ ≫ (L.d i₁ i₁').f i₂' = (K.d i₁ i₁').f i₂ ≫ rowHom h₂ i₂ i₂' i₁' :=
  (h₂.hom i₂ i₂').comm i₁ i₁'

/-- The homotopy relation `f = d₂ ≫ h + h ≫ d₂ + g` at `(i₁, i₂)`. -/
lemma rowHom_comm' (i₁ : I₁) (i₂ : I₂) :
    (f.f i₁).f i₂ = (K.X i₁).d i₂ (c₂.next i₂) ≫ rowHom h₂ (c₂.next i₂) i₂ i₁ +
      rowHom h₂ i₂ (c₂.prev i₂) i₁ ≫ (L.X i₁).d (c₂.prev i₂) i₂ + (g.f i₁).f i₂ :=
  congrArg (fun ψ ↦ ψ.f i₁) (h₂.comm i₂)

/-- The homotopy on the total complexes: on the summand `(i₁, i₂)` it is the component of the
given homotopy with the sign `ε₂`. -/
noncomputable def hom₂ (j j' : I₁₂) : (K.total c₁₂).X j ⟶ (L.total c₁₂).X j' :=
  K.totalDesc (fun i₁ i₂ _ ↦ ComplexShape.ε₂ c₁ c₂ c₁₂ (i₁, c₂.prev i₂) •
    rowHom h₂ i₂ (c₂.prev i₂) i₁ ≫ L.ιTotalOrZero c₁₂ i₁ (c₂.prev i₂) j')

/-- The homotopy on the total complexes on the summand `(i₁, i₂')`. -/
@[reassoc]
lemma ιTotal_hom₂ (i₁ : I₁) (i₂ i₂' : I₂) (j j' : I₁₂)
    (hj : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂') = j) (h' : c₂.prev i₂' = i₂) :
    K.ιTotal c₁₂ i₁ i₂' j hj ≫ hom₂ h₂ c₁₂ j j' =
      ComplexShape.ε₂ c₁ c₂ c₁₂ (i₁, i₂) • rowHom h₂ i₂' i₂ i₁ ≫ L.ιTotalOrZero c₁₂ i₁ i₂ j' := by
  subst h'
  simp [hom₂]

/-- The homotopy on the total complexes is zero from degree `j` to `j'` unless `j'` precedes `j`. -/
lemma zero₂ (j j' : I₁₂) (hj : ¬ c₁₂.Rel j' j) : hom₂ h₂ c₁₂ j j' = 0 := by
  ext i₁ i₂ h'
  dsimp [hom₂]
  rw [comp_zero, ι_totalDesc]
  by_cases h₃ : c₂.Rel (c₂.prev i₂) i₂
  · rw [ιTotalOrZero_eq_zero, comp_zero, smul_zero]
    intro h₄
    apply hj
    rw [← h', ← h₄]
    exact ComplexShape.rel_π₂ _ _ _ h₃
  · rw [rowHom_zero _ _ _ _ h₃, zero_comp, smul_zero]

/-- The homotopy on the total complexes anticommutes with the first differentials. -/
lemma comm₂_aux {i₂ i₂' : I₂} (hi₂ : c₂.Rel i₂ i₂') {i₁ i₁' : I₁} (hi₁ : c₁.Rel i₁ i₁') (j : I₁₂)
    (hj : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂') = j) :
    ComplexShape.ε₂ c₁ c₂ c₁₂ (i₁, i₂) • rowHom h₂ i₂' i₂ i₁ ≫ L.d₁ c₁₂ i₁ i₂ j =
      -K.d₁ c₁₂ i₁ i₂' (c₁₂.next j) ≫ hom₂ h₂ c₁₂ (c₁₂.next j) j := by
  have hj' : ComplexShape.π c₁ c₂ c₁₂ ⟨i₁', i₂⟩ = j := by
    rw [← hj, ← ComplexShape.next_π₁ c₂ c₁₂ hi₁ i₂, ComplexShape.next_π₂ c₁ c₁₂ i₁ hi₂]
  rw [L.d₁_eq _ hi₁ _ _ hj', K.d₁_eq _ hi₁ _ _ (by
    rw [← c₁₂.next_eq' (ComplexShape.rel_π₁ c₂ c₁₂ hi₁ i₂'), hj]),
    Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
    ιTotal_hom₂ _ _ _ _ _ _ _ _ (c₂.prev_eq' hi₂), ιTotalOrZero_eq _ _ _ _ _ hj',
    Linear.comp_units_smul, smul_smul, smul_smul, mul_comm (ComplexShape.ε₂ c₁ c₂ c₁₂ (i₁, i₂)),
    ComplexShape.ε₁_ε₂ c₁₂ hi₁ hi₂, neg_mul, mul_comm, Units.neg_smul, neg_inj,
    smul_left_cancel_iff, ← Category.assoc, ← Category.assoc, rowHom_comm]

/-- The first differential followed by the homotopy on the total complexes is zero on a summand
`(i₁, i₂)` such that nothing precedes `i₂`. -/
lemma d₁_comp_hom₂_of_not_rel {i₁ : I₁} {i₂ : I₂} (hi : ¬ c₂.Rel (c₂.prev i₂) i₂) (j : I₁₂)
    (hj : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = j) :
    K.d₁ c₁₂ i₁ i₂ (c₁₂.next j) ≫ hom₂ h₂ c₁₂ (c₁₂.next j) j = 0 := by
  by_cases h₁ : c₁.Rel i₁ (c₁.next i₁)
  · by_cases h : c₁₂.Rel j (c₁₂.next j)
    · simp [K.d₁_eq _ h₁ _ _ (by rw [← ComplexShape.next_π₁ c₂ c₁₂ h₁ i₂, hj]),
        ιTotal_hom₂ _ _ _ _ _ _ _ _ rfl, rowHom_zero _ _ _ _ hi]
    · rw [zero₂ _ _ _ _ h, comp_zero]
  · rw [K.d₁_eq_zero _ _ _ _ h₁, zero_comp]

/-- The homotopy relation on the total complexes. -/
lemma comm₂ (j : I₁₂) :
    (total.map f c₁₂).f j =
      (K.total c₁₂).d j (c₁₂.next j) ≫ hom₂ h₂ c₁₂ (c₁₂.next j) j +
        hom₂ h₂ c₁₂ j (c₁₂.prev j) ≫ (L.total c₁₂).d (c₁₂.prev j) j + (total.map g c₁₂).f j := by
  ext i₁ i₂ hij
  simp only [ιTotal_map, rowHom_comm' h₂ i₁ i₂, Preadditive.add_comp, Category.assoc, total_d,
    Preadditive.comp_add, ι_D₁_assoc, ι_D₂_assoc, add_left_inj]
  have : ∀ {X Y : C} (a b c d e f : X ⟶ Y), a = d → b = f → e = -c →
      a + b = c + d + (e + f) := by rintro X Y a b c _ _ _ rfl rfl rfl; abel
  apply this
  · by_cases h₃ : c₂.Rel i₂ (c₂.next i₂)
    · rw [K.d₂_eq _ _ h₃ _ (by rw [← hij, ComplexShape.next_π₂ c₁ c₁₂ i₁ h₃]),
        Linear.units_smul_comp, Category.assoc, ιTotal_hom₂ _ _ _ i₂ _ _ _ _ (c₂.prev_eq' h₃),
        Linear.comp_units_smul, smul_smul, Int.units_mul_self, one_smul,
        ιTotalOrZero_eq _ _ _ _ _ hij]
    · rw [(K.X i₁).shape _ _ h₃, zero_comp, K.d₂_eq_zero _ _ _ _ h₃, zero_comp]
  · rw [ιTotal_hom₂_assoc _ _ _ _ _ _ _ _ rfl]
    by_cases h₃ : c₂.Rel (c₂.prev i₂) i₂
    · simp [ιTotalOrZero_eq _ _ _ _ _ (by rw [← ComplexShape.prev_π₂ c₁ c₁₂ i₁ h₃, hij]),
        L.d₂_eq _ _ h₃ _ hij, smul_smul]
    · simp [rowHom_zero _ _ _ _ h₃]
  · rw [ιTotal_hom₂_assoc _ _ _ _ _ _ _ _ rfl]
    by_cases h₃ : c₂.Rel (c₂.prev i₂) i₂
    · rw [Linear.units_smul_comp, Category.assoc,
        ιTotalOrZero_eq _ _ _ _ _ (by rw [← ComplexShape.prev_π₂ c₁ c₁₂ i₁ h₃, hij]), ι_D₁]
      by_cases h₄ : c₁.Rel i₁ (c₁.next i₁)
      · exact comm₂_aux h₂ c₁₂ h₃ h₄ j hij
      · simp [L.d₁_eq_zero _ _ _ _ h₄, K.d₁_eq_zero _ _ _ _ h₄]
    · rw [rowHom_zero _ _ _ _ h₃, zero_comp, smul_zero, zero_comp,
        d₁_comp_hom₂_of_not_rel h₂ c₁₂ h₃ j hij, neg_zero]

end totalMapHomotopy

open totalMapHomotopy in
/-- A homotopy between two morphisms of double complexes, regarded as complexes of rows, gives a
homotopy between the morphisms of total complexes. -/
@[implicit_reducible, stacks 0G6A "point 2: `Tot` of maps homotopic as complexes of rows are
  homotopic; any shapes"]
noncomputable def totalMapHomotopy₂ : Homotopy (total.map f c₁₂) (total.map g c₁₂) where
  hom := hom₂ h₂ c₁₂
  zero := zero₂ h₂ c₁₂
  comm := comm₂ h₂ c₁₂

end second

end HomologicalComplex₂
