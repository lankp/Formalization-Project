/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.KProjectiveCoproducts
public import FourierMukai.ForMathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Split telescopes and sequential colimits of K-projective complexes

For a sequential system `A : ℕ ⥤ C` in a preadditive category with countable coproducts and a
cocone `c` on it, the telescope is the short complex
`∐ A ⟶ ∐ A ⟶ c.pt` whose first map is `1 - shift` and whose second map is induced by the legs
of `c`.  If `c` is a colimit and the successor maps of `A` have chosen retractions, the telescope
is split, explicitly and without any exactness of colimits.

Applied degreewise to a sequential system of cochain complexes over an abelian category, this
shows that the colimit of a sequence of K-projective complexes whose successor maps are
degreewise split monomorphisms is K-projective: the telescope is a degreewise split short exact
sequence, hence a distinguished triangle in the homotopy category, and K-projective complexes
form a triangulated subcategory.  No AB4, AB5, Mittag-Leffler or `lim¹` hypothesis is needed.

## Main definitions

* `CategoryTheory.Limits.Telescope.shortComplex`: the telescope of a sequential system and a
  cocone on it.
* `CategoryTheory.Limits.Telescope.splitting`: its splitting when the cocone is a colimit and
  the successor maps have retractions.
* `CochainComplex.Telescope.shortComplex`: the telescope of a sequential system of cochain
  complexes, formed degreewise.

## Main results

* `CategoryTheory.ShortComplex.isKProjective_X₃_of_degreewiseSplit`: in a degreewise split short
  complex of cochain complexes, the third term is K-projective if the first two are.
* `CochainComplex.isKProjective_of_isColimit_of_degreewiseSplit`,
  `CochainComplex.isKProjective_colimit_of_splitMono`: sequential colimits of K-projective
  complexes along degreewise split monomorphisms are K-projective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace CategoryTheory.Limits

/-- A category with countable coproducts and coequalizers has sequential colimits. -/
lemma hasColimitsOfShape_nat_of_hasCoproductsOfShape_nat (C : Type*) [Category C]
    [HasCoequalizers C] [HasCoproductsOfShape ℕ C] : HasColimitsOfShape ℕ C := by
  have : Infinite (Σ p : ℕ × ℕ, p.1 ⟶ p.2) :=
    Infinite.of_injective (fun n : ℕ ↦ ⟨(n, n), 𝟙 n⟩) fun _ _ h ↦ congrArg (fun x ↦ x.1.1) h
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Σ p : ℕ × ℕ, p.1 ⟶ p.2)
  have : HasCoproductsOfShape (Σ p : ℕ × ℕ, p.1 ⟶ p.2) C :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence e)
  exact ⟨fun F ↦ hasColimit_of_coequalizer_and_coproduct F⟩

end CategoryTheory.Limits

namespace CategoryTheory.Limits.Telescope

section Preadditive

variable {C : Type*} [Category C] [Preadditive C]
variable [HasCoproductsOfShape ℕ C]

/-- The successor transition in a sequential direct system. -/
def step (A : ℕ ⥤ C) (n : ℕ) : A.obj n ⟶ A.obj (n + 1) :=
  A.map (homOfLE (Nat.le_add_right n 1))

omit [Preadditive C] [HasCoproductsOfShape ℕ C] in
/-- The value of a sequential system `A` on the inequality $n\le n+1$ is its transition morphism
$A_n\to A_{n+1}$. -/
lemma map_homOfLE_eq_step (A : ℕ ⥤ C) (n : ℕ) :
    A.map (homOfLE (Nat.le_add_right n 1)) = step A n :=
  rfl

omit [Preadditive C] [HasCoproductsOfShape ℕ C] in
/-- The legs of a cocone on a sequential system are compatible with the transition morphisms: the
composite $A_n\to A_{n+1}\to c$ is the leg $A_n\to c$. -/
@[reassoc (attr := simp)]
lemma step_comp_ι_app (A : ℕ ⥤ C) (c : Cocone A) (n : ℕ) :
    step A n ≫ c.ι.app (n + 1) = c.ι.app n :=
  c.w _

/-- The coproduct injection at stage `n`. -/
abbrev inj (A : ℕ ⥤ C) (n : ℕ) : A.obj n ⟶ ∐ A.obj :=
  Sigma.ι A.obj n

/-- The shift endomorphism of the direct sum of all stages. -/
def shift (A : ℕ ⥤ C) : (∐ A.obj) ⟶ (∐ A.obj) :=
  Sigma.desc (fun n ↦ step A n ≫ inj A (n + 1))

omit [Preadditive C] in
/-- On the summand $A_n$ of $\coprod_nA_n$, the shift is the transition morphism $A_n\to A_{n+1}$
followed by the inclusion of $A_{n+1}$. -/
@[simp, reassoc]
lemma inj_shift (A : ℕ ⥤ C) (n : ℕ) :
    inj A n ≫ shift A = step A n ≫ inj A (n + 1) :=
  Sigma.ι_comp_desc _ n

/-- The telescope differential `1 - shift`. -/
def difference (A : ℕ ⥤ C) : (∐ A.obj) ⟶ (∐ A.obj) :=
  𝟙 _ - shift A

/-- On the summand $A_n$ of $\coprod_nA_n$, the map `1 - shift` is the inclusion of $A_n$ minus the
composite of the transition morphism $A_n\to A_{n+1}$ and the inclusion of $A_{n+1}$. -/
@[simp, reassoc]
lemma inj_difference (A : ℕ ⥤ C) (n : ℕ) :
    inj A n ≫ difference A = inj A n - step A n ≫ inj A (n + 1) := by
  simp [difference]

/-- The canonical map from the direct sum of stages to a cocone. -/
def desc (A : ℕ ⥤ C) (c : Cocone A) : (∐ A.obj) ⟶ c.pt :=
  Sigma.desc (fun n ↦ c.ι.app n)

omit [Preadditive C] in
/-- The map from $\coprod_nA_n$ to the vertex of a cocone restricts to the leg of the cocone on each
summand $A_n$. -/
@[simp, reassoc]
lemma inj_desc (A : ℕ ⥤ C) (c : Cocone A) (n : ℕ) :
    inj A n ≫ desc A c = c.ι.app n :=
  Sigma.ι_comp_desc _ n

/-- For a cocone `c` on a sequential system `A`, the composite of `1 - shift` on $\coprod_nA_n$ with
the map to the vertex of `c` is zero. -/
@[simp, reassoc]
lemma difference_desc (A : ℕ ⥤ C) (c : Cocone A) :
    difference A ≫ desc A c = 0 := by
  apply Sigma.hom_ext
  intro n
  rw [inj_difference_assoc]
  simp only [Preadditive.sub_comp, Category.assoc, inj_desc, step_comp_ι_app, sub_self, comp_zero]

/-- The telescope short complex attached to a cocone on a sequential system. -/
def shortComplex (A : ℕ ⥤ C) (c : Cocone A) :
    ShortComplex C :=
  ShortComplex.mk (difference A) (desc A c)
    (difference_desc A c)

/-- Recursive corrections used to split the telescope. -/
def correction (A : ℕ ⥤ C) (q : ∀ n, A.obj (n + 1) ⟶ A.obj n) :
    ∀ n, A.obj n ⟶ (∐ A.obj)
  | 0 => 0
  | n + 1 => q n ≫ (correction A q n + inj A n)

/-- Let $q_n$ be retractions of the transition morphisms $A_n\to A_{n+1}$. The composite of
$A_n\to A_{n+1}$ with the correction $A_{n+1}\to\coprod_nA_n$ is the correction of $A_n$ plus the
inclusion of $A_n$. -/
@[reassoc]
lemma step_correction (A : ℕ ⥤ C) (q : ∀ n, A.obj (n + 1) ⟶ A.obj n)
    (hq : ∀ n, step A n ≫ q n = 𝟙 _) (n : ℕ) :
    step A n ≫ correction A q (n + 1) = correction A q n + inj A n := by
  rw [correction, ← Category.assoc, hq, Category.id_comp]

/-- Components of the section of the telescope projection. -/
def sectionComponent (A : ℕ ⥤ C) (q : ∀ n, A.obj (n + 1) ⟶ A.obj n) (n : ℕ) :
    A.obj n ⟶ (∐ A.obj) :=
  inj A n + correction A q n ≫ difference A

/-- If the transition morphisms of `A` have retractions $q_n$, the corrected inclusions
$A_n\to\coprod_nA_n$ are compatible with the transition morphisms. -/
lemma step_sectionComponent (A : ℕ ⥤ C) (q : ∀ n, A.obj (n + 1) ⟶ A.obj n)
    (hq : ∀ n, step A n ≫ q n = 𝟙 _) (n : ℕ) :
    step A n ≫ sectionComponent A q (n + 1) = sectionComponent A q n := by
  rw [sectionComponent, sectionComponent, Preadditive.comp_add,
    step_correction_assoc A q hq]
  simp only [Preadditive.add_comp, inj_difference]
  abel

/-- The compatible family of corrected coproduct injections, as a cocone. -/
def sectionCocone (A : ℕ ⥤ C) (q : ∀ n, A.obj (n + 1) ⟶ A.obj n)
    (hq : ∀ n, step A n ≫ q n = 𝟙 _) : Cocone A :=
  Cocone.mk (∐ A.obj) (NatTrans.ofSequence (sectionComponent A q) (fun n ↦ by
    simpa [map_homOfLE_eq_step] using step_sectionComponent A q hq n))

/-- The section of the canonical map from the telescope to the colimit. -/
def section_ (A : ℕ ⥤ C) (c : Cocone A) (hc : IsColimit c)
    (q : ∀ n, A.obj (n + 1) ⟶ A.obj n) (hq : ∀ n, step A n ≫ q n = 𝟙 _) :
    c.pt ⟶ (∐ A.obj) :=
  hc.desc (sectionCocone A q hq)

/-- For a colimit cocone `c` on `A` and retractions of the transition morphisms, the section
$c\to\coprod_nA_n$ restricts to the corrected inclusion on each $A_n$. -/
@[simp, reassoc]
lemma ι_section_ (A : ℕ ⥤ C) (c : Cocone A) (hc : IsColimit c)
    (q : ∀ n, A.obj (n + 1) ⟶ A.obj n) (hq : ∀ n, step A n ≫ q n = 𝟙 _) (n : ℕ) :
    c.ι.app n ≫ section_ A c hc q hq = sectionComponent A q n :=
  hc.fac (sectionCocone A q hq) n

/-- For a colimit cocone `c` on `A` and retractions of the transition morphisms, the composite of
the section $c\to\coprod_nA_n$ with the map $\coprod_nA_n\to c$ is the identity. -/
@[simp, reassoc]
lemma section_desc (A : ℕ ⥤ C) (c : Cocone A) (hc : IsColimit c)
    (q : ∀ n, A.obj (n + 1) ⟶ A.obj n) (hq : ∀ n, step A n ≫ q n = 𝟙 _) :
    section_ A c hc q hq ≫ desc A c = 𝟙 _ := by
  apply hc.hom_ext
  intro n
  rw [ι_section__assoc, Category.comp_id,
    sectionComponent, Preadditive.add_comp]
  simp only [Category.assoc, difference_desc, comp_zero,
    add_zero, inj_desc]

end Preadditive

section ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D]
variable [HasCoproductsOfShape ℕ D]

/-- The retraction of the telescope differential, with coproduct components
given by the negatives of the recursive corrections. -/
def retraction (A : ℕ ⥤ D) (q : ∀ n, A.obj (n + 1) ⟶ A.obj n) :
    (∐ A.obj) ⟶ (∐ A.obj) :=
  Sigma.desc (fun n ↦ -correction A q n)

omit [HasZeroObject D] in
/-- On the summand $A_n$, the retraction of `1 - shift` is the negative of the correction
$A_n\to\coprod_nA_n$. -/
@[simp, reassoc]
lemma inj_retraction (A : ℕ ⥤ D) (q : ∀ n, A.obj (n + 1) ⟶ A.obj n)
    (n : ℕ) :
    inj A n ≫ retraction A q = -correction A q n :=
  Sigma.ι_comp_desc _ n

omit [HasZeroObject D] in
/-- If the transition morphisms of `A` have retractions, the endomorphism `1 - shift` of
$\coprod_nA_n$ is a split monomorphism: its composite with the retraction is the identity. -/
@[simp, reassoc]
lemma difference_retraction (A : ℕ ⥤ D)
    (q : ∀ n, A.obj (n + 1) ⟶ A.obj n) (hq : ∀ n, step A n ≫ q n = 𝟙 _) :
    difference A ≫ retraction A q = 𝟙 _ := by
  apply Sigma.hom_ext
  intro n
  rw [inj_difference_assoc]
  simp only [Preadditive.sub_comp, Category.assoc, inj_retraction,
    Preadditive.comp_neg, step_correction A q hq, Category.comp_id]
  abel

omit [HasZeroObject D] in
/-- For a colimit cocone `c` on `A` and retractions of the transition morphisms, the identity of
$\coprod_nA_n$ is the sum of the retraction followed by `1 - shift` and the map to `c` followed by
its section. -/
lemma retraction_add_section (A : ℕ ⥤ D) (c : Cocone A)
    (hc : IsColimit c) (q : ∀ n, A.obj (n + 1) ⟶ A.obj n)
    (hq : ∀ n, step A n ≫ q n = 𝟙 _) :
    retraction A q ≫ difference A +
        desc A c ≫ section_ A c hc q hq = 𝟙 _ := by
  apply Sigma.hom_ext
  intro n
  simp only [Preadditive.comp_add, inj_retraction_assoc,
    inj_desc_assoc, ι_section_, Category.comp_id,
    Preadditive.neg_comp, sectionComponent]
  abel

/-- A sequential system with chosen retractions of its successor maps has a
canonically split telescope. In particular the telescope is a short exact
sequence, without assuming AB5 or any `lim¹` statement. -/
def splitting (A : ℕ ⥤ D) (c : Cocone A) (hc : IsColimit c)
    (q : ∀ n, A.obj (n + 1) ⟶ A.obj n) (hq : ∀ n, step A n ≫ q n = 𝟙 _) :
    (shortComplex A c).Splitting where
  r := retraction A q
  s := section_ A c hc q hq
  f_r := difference_retraction A q hq
  s_g := section_desc A c hc q hq
  id := retraction_add_section A c hc q hq

end ZeroObject

end CategoryTheory.Limits.Telescope

namespace CochainComplex.Telescope

variable {E : Type*} [Category E] [Abelian E]
variable [HasCoproductsOfShape ℕ E]

/-- The sequential system of terms in a fixed cochain degree.  An abbreviation, so that the lemmas
on a composite with `HomologicalComplex.eval` apply. -/
abbrev stages (P : ℕ ⥤ CochainComplex E ℤ) (i : ℤ) : ℕ ⥤ E :=
  P ⋙ HomologicalComplex.eval E (.up ℤ) i

omit [HasCoproductsOfShape ℕ E] in
/-- The successor transition of the terms in degree `i` is the term in degree `i` of the successor
transition. -/
lemma step_stages (P : ℕ ⥤ CochainComplex E ℤ) (i : ℤ) (n : ℕ) :
    Limits.Telescope.step (stages P i) n = (Limits.Telescope.step P n).f i :=
  rfl

/-- The explicit countable coproduct of a sequence of cochain complexes,
with terms literally given by `Sigma` coproducts.  An abbreviation, so that a map out of such a
coproduct composes with the differentials in rewriting. -/
abbrev coproduct (P : ℕ ⥤ CochainComplex E ℤ) : CochainComplex E ℤ where
  X i := ∐ (stages P i).obj
  d i j := Sigma.desc (fun n ↦ (P.obj n).d i j ≫
    Limits.Telescope.inj (stages P j) n)
  shape i j h := by
    apply Sigma.hom_ext
    intro n
    rw [Sigma.ι_comp_desc, (P.obj n).shape _ _ h]
    simp
  d_comp_d' i j k _ _ := by
    apply Sigma.hom_ext
    intro n
    rw [← Category.assoc, Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc,
      ← Category.assoc, (P.obj n).d_comp_d, zero_comp, comp_zero]

/-- The differential of the coproduct of a sequence of complexes $P_k$ restricts to the differential
of $P_k$ on each summand. -/
@[reassoc]
lemma coproduct_ι_d (P : ℕ ⥤ CochainComplex E ℤ)
    (k : ℕ) (i j : ℤ) :
    Limits.Telescope.inj (stages P i) k ≫ (coproduct P).d i j =
      (P.obj k).d i j ≫ Limits.Telescope.inj (stages P j) k := by
  exact Sigma.ι_comp_desc _ k

/-- The chain-map injection of one stage into `CochainComplex.Telescope.coproduct`. -/
def coproductInj (P : ℕ ⥤ CochainComplex E ℤ) (k : ℕ) :
    P.obj k ⟶ coproduct P where
  f i := Limits.Telescope.inj (stages P i) k
  comm' _ _ _ := coproduct_ι_d P k _ _

/-- The explicit coproduct cocone of a sequence of complexes. -/
def coproductCofan (P : ℕ ⥤ CochainComplex E ℤ) :
    Cofan (fun n ↦ P.obj n) :=
  Cofan.mk (coproduct P) (coproductInj P)

/-- The explicit coproduct cocone is colimiting. -/
def isColimitCoproductCofan (P : ℕ ⥤ CochainComplex E ℤ) :
    IsColimit (coproductCofan P) := by
  let desc : ∀ t : Cofan (fun n ↦ P.obj n), coproduct P ⟶ t.pt := fun t ↦
    { f := fun i ↦ Sigma.desc (fun n ↦ (t.inj n).f i)
      comm' := fun i j _ ↦ by
        apply Sigma.hom_ext
        intro n
        rw [← Category.assoc, Sigma.ι_comp_desc, coproduct_ι_d_assoc, Sigma.ι_comp_desc]
        exact (t.inj n).comm i j }
  refine Cofan.IsColimit.mk _ desc ?_ ?_
  · intro t n
    ext i
    exact Sigma.ι_comp_desc _ n
  · intro t m hm
    ext i
    apply Sigma.hom_ext
    intro n
    have h := congrArg (fun f ↦ f.f i) (hm n)
    exact h.trans (Sigma.ι_comp_desc (fun n ↦ (t.inj n).f i) n).symm

/-- The shift endomorphism of the coproduct complex, defined degreewise by
`CategoryTheory.Limits.Telescope.shift`. -/
def shift (P : ℕ ⥤ CochainComplex E ℤ) :
    coproduct P ⟶ coproduct P where
  f i := Limits.Telescope.shift (stages P i)
  comm' i j _ := by
    apply Sigma.hom_ext
    intro k
    rw [Limits.Telescope.inj_shift_assoc, coproduct_ι_d, coproduct_ι_d_assoc,
      Limits.Telescope.inj_shift, step_stages, step_stages]
    simp only [← Category.assoc, (Limits.Telescope.step P k).comm]

/-- The isomorphism between Mathlib's chosen coproduct complex and the native
`Sigma` coproduct complex used here. -/
def coproductIso (P : ℕ ⥤ CochainComplex E ℤ) :
    (CochainComplex.coproductCocone (fun n ↦ P.obj n)).pt ≅
      coproduct P :=
  IsColimit.coconePointUniqueUpToIso
    (CochainComplex.isColimitCoproductCocone (fun n ↦ P.obj n))
    (isColimitCoproductCofan P)

/-- The native `Sigma` coproduct of K-projective complexes is K-projective. -/
lemma isKProjective_coproduct (P : ℕ ⥤ CochainComplex E ℤ)
    [∀ n, (P.obj n).IsKProjective] :
    (coproduct P).IsKProjective :=
  CochainComplex.isKProjective_of_iso (coproductIso P)

/-- The telescope difference `1 - shift` on the coproduct complex. -/
def difference (P : ℕ ⥤ CochainComplex E ℤ) :
    coproduct P ⟶ coproduct P :=
  𝟙 _ - shift P

/-- In degree `i` the endomorphism `1 - shift` of the coproduct of a sequence of complexes is the
endomorphism `1 - shift` for the terms of degree `i`. -/
lemma difference_f (P : ℕ ⥤ CochainComplex E ℤ) (i : ℤ) :
    (difference P).f i = Limits.Telescope.difference (stages P i) :=
  rfl

/-- The chain-map projection from the coproduct complex to a cocone. -/
def desc (P : ℕ ⥤ CochainComplex E ℤ) (c : Cocone P) :
    coproduct P ⟶ c.pt where
  f i := Limits.Telescope.desc (stages P i) ((HomologicalComplex.eval E (.up ℤ) i).mapCocone c)
  comm' i j _ := by
    apply Sigma.hom_ext
    intro n
    rw [Limits.Telescope.inj_desc_assoc, coproduct_ι_d_assoc,
      Limits.Telescope.inj_desc]
    exact (c.ι.app n).comm i j

/-- In degree `i` the morphism from the coproduct of a sequence of complexes to the vertex of a
cocone is the map given by the terms of degree `i` of the cocone. -/
lemma desc_f (P : ℕ ⥤ CochainComplex E ℤ) (c : Cocone P) (i : ℤ) :
    (desc P c).f i =
      Limits.Telescope.desc (stages P i) ((HomologicalComplex.eval E (.up ℤ) i).mapCocone c) :=
  rfl

/-- For a cocone `c` on a sequence of cochain complexes, the composite of `1 - shift` on their
coproduct with the morphism to the vertex of `c` is zero. -/
lemma difference_desc (P : ℕ ⥤ CochainComplex E ℤ)
    (c : Cocone P) :
    difference P ≫ desc P c = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  rw [HomologicalComplex.comp_f, difference_f, desc_f]
  exact Limits.Telescope.difference_desc (stages P i) _

/-- The telescope short complex of a sequential system of complexes. -/
def shortComplex (P : ℕ ⥤ CochainComplex E ℤ) (c : Cocone P) :
    ShortComplex (CochainComplex E ℤ) :=
  ShortComplex.mk (difference P) (desc P c)
    (difference_desc P c)

/-- The degreewise splittings of the complex telescope. -/
def splitting (P : ℕ ⥤ CochainComplex E ℤ) (c : Cocone P) (hc : IsColimit c)
    (q : ∀ n i, (P.obj (n + 1)).X i ⟶ (P.obj n).X i)
    (hq : ∀ n i, (Limits.Telescope.step P n).f i ≫ q n i = 𝟙 _) (i : ℤ) :
    ((shortComplex P c).map
      (HomologicalComplex.eval E (.up ℤ) i)).Splitting :=
  haveI := hasColimitsOfShape_nat_of_hasCoproductsOfShape_nat E
  Limits.Telescope.splitting (stages P i) _
    (isColimitOfPreserves (HomologicalComplex.eval E (.up ℤ) i) hc) (q · i) (hq · i)

end CochainComplex.Telescope

namespace CategoryTheory.ShortComplex

variable {E : Type*} [Category E] [Abelian E]

/-- The two-out-of-three closure step for degreewise-split short complexes. -/
lemma isKProjective_X₃_of_degreewiseSplit
    (S : ShortComplex (CochainComplex E ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval E (.up ℤ) n)).Splitting)
    [S.X₁.IsKProjective] [S.X₂.IsKProjective] :
    S.X₃.IsKProjective := by
  rw [← HomotopyCategory.quotient_obj_mem_kProjective_iff]
  apply HomotopyCategory.kProjective.ext_of_isTriangulatedClosed₃
    (CochainComplex.trianglehOfDegreewiseSplit S σ)
  · rw [HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit]
    exact ⟨S, σ, ⟨Iso.refl _⟩⟩
  · exact (HomotopyCategory.quotient_obj_mem_kProjective_iff S.X₁).2 inferInstance
  · exact (HomotopyCategory.quotient_obj_mem_kProjective_iff S.X₂).2 inferInstance

end CategoryTheory.ShortComplex

namespace CochainComplex

variable {E : Type*} [Category E] [Abelian E]

/-- Let `P` be a sequence of K-projective complexes whose successor maps have retractions in each
degree.  Then its colimit is K-projective. -/
theorem isKProjective_of_isColimit_of_degreewiseSplit [HasCoproductsOfShape ℕ E]
    (P : ℕ ⥤ CochainComplex E ℤ) (c : Cocone P) (hc : IsColimit c)
    [∀ n, (P.obj n).IsKProjective]
    (q : ∀ n i, (P.obj (n + 1)).X i ⟶ (P.obj n).X i)
    (hq : ∀ n i, (Limits.Telescope.step P n).f i ≫ q n i = 𝟙 _) :
    c.pt.IsKProjective := by
  let : (CochainComplex.Telescope.coproduct P).IsKProjective :=
    CochainComplex.Telescope.isKProjective_coproduct P
  let : (CochainComplex.Telescope.shortComplex P c).X₁.IsKProjective := by
    change (CochainComplex.Telescope.coproduct P).IsKProjective
    infer_instance
  let : (CochainComplex.Telescope.shortComplex P c).X₂.IsKProjective := by
    change (CochainComplex.Telescope.coproduct P).IsKProjective
    infer_instance
  exact ShortComplex.isKProjective_X₃_of_degreewiseSplit (CochainComplex.Telescope.shortComplex P c)
    (CochainComplex.Telescope.splitting P c hc q hq)

/-- The colimit of a sequential system of K-projective complexes whose successor maps are
degreewise split monomorphisms is K-projective. -/
theorem isKProjective_of_isColimit_of_splitMono [HasCoproductsOfShape ℕ E]
    (P : ℕ ⥤ CochainComplex E ℤ) (c : Cocone P) (hc : IsColimit c)
    [∀ n, (P.obj n).IsKProjective]
    (s : ∀ n i, SplitMono ((Limits.Telescope.step P n).f i)) :
    c.pt.IsKProjective :=
  isKProjective_of_isColimit_of_degreewiseSplit P c hc
    (fun n i ↦ (s n i).retraction) (fun n i ↦ (s n i).id)

/-- The colimit of a sequential system of K-projective complexes whose successor maps are
degreewise split monomorphisms is K-projective (the chosen colimit). -/
theorem isKProjective_colimit_of_splitMono [HasColimitsOfShape ℕ E] [HasCoproductsOfShape ℕ E]
    (P : ℕ ⥤ CochainComplex E ℤ) [∀ n, (P.obj n).IsKProjective]
    (s : ∀ n i, SplitMono ((Limits.Telescope.step P n).f i)) :
    (colimit P).IsKProjective :=
  isKProjective_of_isColimit_of_splitMono P (colimit.cocone P) (colimit.isColimit P) s

end CochainComplex

end
