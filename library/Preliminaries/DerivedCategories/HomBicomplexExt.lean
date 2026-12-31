/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomBicomplexExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.HomBicomplex
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Hom bicomplex and the Hom complex

Let `K` and `I` be complexes in an abelian category. The Hom bicomplex
`CochainComplex.homBicomplex K I` has the terms `Hom(K⁻ᵃ, Iᵇ)`. If only finitely many terms on each
diagonal are nonzero, then its total complex is isomorphic to `CochainComplex.HomComplex K I`. This
holds if `K` is bounded.

## Main definitions

* `CochainComplex.HomBicomplex.sign`: the sign by which the differentials differ.
* `CochainComplex.HomBicomplex.HasVanishingSummands`: the terms on a diagonal are zero outside of a
  finite set.
* `CochainComplex.HomBicomplex.totalToHomComplex`: the morphism from the total complex to the Hom
  complex.
* `CochainComplex.HomBicomplex.totalIsoHomComplexOfSupport`: the isomorphism.

## Implementation notes

On the term `(a, b)` the differential of the total complex is `d₁ + (-1)ᵃ d₂`, and the one of the
Hom complex is `d_I ∘ z + (-1)ⁿ⁺¹ z ∘ d_K` for `n = a + b`. The sign `σ` therefore has to satisfy
`σ(a, b + 1) = (-1)ᵃ σ(a, b)` and `σ(a + 1, b) = (-1)ᵃ⁺ᵇ⁺¹ σ(a, b)`. Up to a constant, the solution
is the exponent `a b + a (a + 1) / 2`.

The terms of the Hom bicomplex are `K.X (-a) ⟶ I.X b` by definition only. The morphisms `summandTo`
and `summandFrom` are stated with the terms of the bicomplex.

## References

* [Stacks Project, Tag 012Z](https://stacks.math.columbia.edu/tag/012Z)
* [Stacks Project, Tag 07AA](https://stacks.math.columbia.edu/tag/07AA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CochainComplex

namespace HomBicomplex

/-- The sign with exponent `a (a + 1) / 2`. -/
def triangularSign (a : ℤ) : ℤˣ := (a * (a + 1) / 2).negOnePow

/-- The triangular numbers satisfy `(a + 1) (a + 2) / 2 = a (a + 1) / 2 + (a + 1)` for integers
`a`. -/
lemma triangular_succ (a : ℤ) : (a + 1) * (a + 1 + 1) / 2 = a * (a + 1) / 2 + (a + 1) := by
  have h2 : a * (a + 1) / 2 * 2 = a * (a + 1) :=
    Int.ediv_mul_cancel (Int.even_mul_succ_self a).two_dvd
  have key : (a + 1) * (a + 1 + 1) = (a * (a + 1) / 2 + (a + 1)) * 2 := by linear_combination -h2
  rw [key, Int.mul_ediv_cancel _ (by norm_num)]

/-- The change of `triangularSign` from `a` to `a + 1`. -/
lemma triangularSign_succ (a : ℤ) :
    triangularSign (a + 1) = (a + 1).negOnePow * triangularSign a := by
  rw [triangularSign, triangularSign, triangular_succ, Int.negOnePow_add, mul_comm]

/-- The sign with exponent `a b + a (a + 1) / 2`. -/
def sign (a b : ℤ) : ℤˣ := (a * b).negOnePow * triangularSign a

/-- The change of `sign` from `b` to `b + 1`. -/
lemma sign_succ_right (a b : ℤ) : sign a (b + 1) = a.negOnePow * sign a b := by
  rw [sign, sign, show a * (b + 1) = a * b + a by ring, Int.negOnePow_add]
  ac_rfl

/-- The change of `sign` from `a` to `a + 1`. -/
lemma sign_succ_left (a b : ℤ) : sign (a + 1) b = (a + b + 1).negOnePow * sign a b := by
  simp only [sign, triangularSign_succ, show (a + 1) * b = a * b + b by ring, Int.negOnePow_add]
  ac_rfl

variable {C : Type u} [Category.{v} C] [Abelian C] (K I : CochainComplex C ℤ)

open HomComplex

/-- The cochain `Cochain.single f n` is additive in `f`. -/
lemma single_add {p q : ℤ} (f g : K.X p ⟶ I.X q) (n : ℤ) :
    Cochain.single (f + g) n = Cochain.single f n + Cochain.single g n := by
  ext p' q' h
  by_cases hp : p' = p
  · subst hp
    by_cases hq : q' = q
    · subst hq; simp
    · simp [Cochain.single_v_eq_zero' _ _ _ _ _ hq]
  · simp [Cochain.single_v_eq_zero _ _ _ _ _ hp]

/-- The map `f ↦ Cochain.single f n` as a homomorphism of groups. -/
def singleAddHom {p q : ℤ} (n : ℤ) : (K.X p ⟶ I.X q) →+ Cochain K I n where
  toFun f := Cochain.single f n
  map_zero' := Cochain.single_zero K I p q n
  map_add' f g := single_add K I f g n

/-- The map `f ↦ Cochain.single f n` commutes with signs. -/
lemma single_units_smul {p q : ℤ} (u : ℤˣ) (f : K.X p ⟶ I.X q) (n : ℤ) :
    Cochain.single (u • f) n = u • Cochain.single f n := by
  rw [Units.smul_def, Units.smul_def]
  exact (singleAddHom K I n).map_zsmul (u : ℤ) f

/-- The value of a cochain at a pair of degrees as a homomorphism of groups. -/
def vAddHom (p q n : ℤ) (h : p + n = q) : Cochain K I n →+ (K.X p ⟶ I.X q) where
  toFun z := z.v p q h
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inclusion of the term `(a, b)` of the Hom bicomplex into the Hom complex, with the sign
`sign a b`. -/
def signedSingleAddHom (a b n : ℤ) : (K.X (-a) ⟶ I.X b) →+ Cochain K I n where
  toFun φ := sign a b • Cochain.single φ n
  map_zero' := by rw [Cochain.single_zero, smul_zero]
  map_add' φ ψ := by rw [single_add, smul_add]

/-- The projection of the Hom complex to the term `(p, n - p)` of the Hom bicomplex, with the
sign. -/
def signedEvalAddHom (p n : ℤ) : Cochain K I n →+ (K.X (-p) ⟶ I.X (n - p)) where
  toFun z := (sign p (n - p))⁻¹ • z.v (-p) (n - p) (by ring)
  map_zero' := by simp
  map_add' z w := by rw [Cochain.add_v, smul_add]

/-- The composite of the inclusion of a term and the projection to it is the identity. -/
lemma signedEvalAddHom_signedSingleAddHom (p n : ℤ) (φ : K.X (-p) ⟶ I.X (n - p)) :
    signedEvalAddHom K I p n (signedSingleAddHom K I p (n - p) n φ) = φ := by
  change (sign p (n - p))⁻¹ • (sign p (n - p) • Cochain.single φ n).v (-p) (n - p) (by ring) = φ
  rw [Cochain.units_smul_v, Cochain.single_v, smul_smul, inv_mul_cancel, one_smul]

/-- The composite of the inclusion of a term and the projection to a different one is zero. -/
lemma signedEvalAddHom_signedSingleAddHom_of_ne (p s n : ℤ) (hps : s ≠ p)
    (φ : K.X (-p) ⟶ I.X (n - p)) :
    signedEvalAddHom K I s n (signedSingleAddHom K I p (n - p) n φ) = 0 := by
  change (sign s (n - s))⁻¹ • (sign p (n - p) • Cochain.single φ n).v (-s) (n - s) (by ring) = 0
  rw [Cochain.units_smul_v,
    Cochain.single_v_eq_zero φ n (-s) (n - s) (by ring) (by lia), smul_zero, smul_zero]

/-- The composite of the projection to a term and its inclusion maps a cochain to its component. -/
lemma signedSingleAddHom_signedEvalAddHom (p n : ℤ) (z : Cochain K I n) :
    signedSingleAddHom K I p (n - p) n (signedEvalAddHom K I p n z) =
      Cochain.single (z.v (-p) (n - p) (by ring)) n := by
  change sign p (n - p) • Cochain.single ((sign p (n - p))⁻¹ • _) n = _
  rw [single_units_smul, smul_smul, mul_inv_cancel, one_smul]

/-- The inclusion of the term `(a, b)` of the Hom bicomplex into the Hom complex, as a morphism of
abelian groups. -/
noncomputable def summandTo (a b n : ℤ) :
    ((homBicomplex K I).X a).X b ⟶ (HomComplex K I).X n :=
  AddCommGrpCat.ofHom (signedSingleAddHom K I a b n)

/-- The projection of the Hom complex to the term `(p, n - p)` of the Hom bicomplex, as a morphism
of abelian groups. -/
noncomputable def summandFrom (p n : ℤ) :
    (HomComplex K I).X n ⟶ ((homBicomplex K I).X p).X (n - p) :=
  AddCommGrpCat.ofHom (signedEvalAddHom K I p n)

/-- The composite of the inclusion of a term and the projection to it is the identity. -/
lemma summandTo_summandFrom (p n : ℤ) :
    summandTo K I p (n - p) n ≫ summandFrom K I p n =
      𝟙 (((homBicomplex K I).X p).X (n - p)) := by
  ext φ
  exact signedEvalAddHom_signedSingleAddHom K I p n φ

/-- The composite of the inclusion of a term and the projection to a different one is zero. -/
lemma summandTo_summandFrom_of_ne (p s n : ℤ) (hps : s ≠ p) :
    summandTo K I p (n - p) n ≫ summandFrom K I s n = 0 := by
  ext φ
  exact signedEvalAddHom_signedSingleAddHom_of_ne K I p s n hps φ

/-- The inclusions of the terms are compatible with the differentials: the differential of the Hom
complex maps `φ : K⁻ᵃ ⟶ Iᵇ` to the sum of the images of `d_K ≫ φ` and `(-1)ᵃ (φ ≫ d_I)`. -/
lemma signedSingleAddHom_comm (a b n : ℤ) (hab : a + b = n) (φ : K.X (-a) ⟶ I.X b) :
    δ n (n + 1) (sign a b • Cochain.single φ n)
      = sign (a + 1) b • Cochain.single (K.d (-(a + 1)) (-a) ≫ φ) (n + 1)
        + a.negOnePow • (sign a (b + 1) • Cochain.single (φ ≫ I.d b (b + 1)) (n + 1)) := by
  rw [δ_units_smul, Cochain.δ_single φ n (n + 1) rfl (-(a + 1)) (b + 1) (by ring) rfl,
    sign_succ_left, sign_succ_right, smul_add, smul_smul, smul_smul,
    hab, ← mul_assoc, Int.units_mul_self, one_mul,
    mul_comm (sign a b) ((n + 1).negOnePow),
    add_comm (sign a b • Cochain.single (φ ≫ I.d b (b + 1)) (n + 1))]

/-- The value of a finite sum of morphisms of abelian groups. -/
lemma finsetSum_apply {M N : AddCommGrpCat.{v}} {J : Type*} (s : Finset J) (f : J → (M ⟶ N))
    (x : M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  have h : (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := map_sum AddCommGrpCat.homAddEquiv f s
  change (∑ i ∈ s, f i).hom x = _
  rw [h, AddMonoidHom.finsetSum_apply]

/-- The value of a finite sum of cochains at a pair of degrees. -/
lemma sum_v {J : Type*} (s : Finset J) (n : ℤ) (f : J → Cochain K I n) (p q : ℤ)
    (h : p + n = q) : (∑ i ∈ s, f i).v p q h = ∑ i ∈ s, (f i).v p q h :=
  map_sum (vAddHom K I p q n h) f s

/-- The terms `Hom(K⁻ᵖ, Iⁿ⁻ᵖ)` of the diagonal of degree `n` are zero for `p` outside of the finite
set `s`. -/
def HasVanishingSummands (s : Finset ℤ) (n : ℤ) : Prop :=
  ∀ p ∉ s, ∀ f : K.X (-p) ⟶ I.X (n - p), f = 0

/-- If `K⁻ᵖ = 0` for `p` outside of `s`, then the terms outside of `s` are zero in every degree. -/
lemma hasVanishingSummands_of_isZero_left {s : Finset ℤ}
    (hK : ∀ p ∉ s, IsZero (K.X (-p))) (n : ℤ) : HasVanishingSummands K I s n :=
  fun p hp f ↦ (hK p hp).eq_of_src f 0

/-- If the terms outside of `s` are zero, then the term `(p, n - p)` of the Hom bicomplex is a zero
object for `p` outside of `s`. -/
lemma isZero_summand_of_hasVanishingSummands {s : Finset ℤ} {n : ℤ}
    (hs : HasVanishingSummands K I s n) {p : ℤ} (hp : p ∉ s) :
    IsZero (((homBicomplex K I).X p).X (n - p)) := by
  have : Subsingleton (((homBicomplex K I).X p).X (n - p)) :=
    ⟨fun a b ↦ (hs p hp a).trans (hs p hp b).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- If the terms outside of `s` are zero, then a cochain is the sum of its components in `s`. -/
lemma sum_single_v_eq_of_hasVanishingSummands {s : Finset ℤ} {n : ℤ}
    (hs : HasVanishingSummands K I s n) (z : Cochain K I n) :
    ∑ p ∈ s, Cochain.single (z.v (-p) (n - p) (by ring)) n = z := by
  refine Cochain.ext _ _ fun p' q' h ↦ ?_
  obtain ⟨p, rfl⟩ : ∃ p, p' = -p := ⟨-p', by ring⟩
  obtain rfl : q' = n - p := by lia
  rw [sum_v, Finset.sum_eq_single p
    (fun t _ _ ↦ Cochain.single_v_eq_zero _ n (-p) (n - p) h (by lia))
    (fun hp ↦ by rw [Cochain.single_v]; exact hs p hp _), Cochain.single_v]

/-- The composite of the projection to a term and its inclusion maps a cochain to its component. -/
lemma summandFrom_summandTo_apply (p n : ℤ) (z : Cochain K I n) :
    (summandFrom K I p n ≫ summandTo K I p (n - p) n) z =
      Cochain.single (z.v (-p) (n - p) (by ring)) n :=
  signedSingleAddHom_signedEvalAddHom K I p n z

variable [(homBicomplex K I).HasTotal (ComplexShape.up ℤ)]

/-- The morphism from the total complex of the Hom bicomplex to the Hom complex in degree `n`. -/
noncomputable def totalToHomComplexX (n : ℤ) :
    ((homBicomplex K I).total (ComplexShape.up ℤ)).X n ⟶ (HomComplex K I).X n :=
  (homBicomplex K I).totalDesc (fun a b _ ↦ summandTo K I a b n)

/-- The morphism `totalToHomComplexX` is the inclusion `summandTo` on every term. -/
@[reassoc]
lemma ιTotal_totalToHomComplexX (a b n : ℤ)
    (hab : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = n) :
    (homBicomplex K I).ιTotal (ComplexShape.up ℤ) a b n hab ≫ totalToHomComplexX K I n =
      summandTo K I a b n :=
  HomologicalComplex₂.ι_totalDesc _ _ a b hab

/-- The morphisms `totalToHomComplexX` are compatible with the differentials. -/
lemma totalToHomComplexX_comm (n : ℤ) :
    totalToHomComplexX K I n ≫ (HomComplex K I).d n (n + 1) =
      ((homBicomplex K I).total (ComplexShape.up ℤ)).d n (n + 1) ≫
        totalToHomComplexX K I (n + 1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro a b hab
  simp only [ComplexShape.π_def] at hab
  rw [← Category.assoc, ιTotal_totalToHomComplexX, ← Category.assoc,
    HomologicalComplex₂.ιTotal_d_up_ℤ (homBicomplex K I) a b n hab,
    Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc,
    ιTotal_totalToHomComplexX, ιTotal_totalToHomComplexX]
  ext φ
  exact signedSingleAddHom_comm K I a b n hab φ

/-- The morphism from the total complex of the Hom bicomplex to the Hom complex. -/
noncomputable def totalToHomComplex :
    (homBicomplex K I).total (ComplexShape.up ℤ) ⟶ HomComplex K I where
  f := totalToHomComplexX K I
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    exact totalToHomComplexX_comm K I n

/-- The components of `totalToHomComplex`. -/
@[simp]
lemma totalToHomComplex_f (n : ℤ) :
    (totalToHomComplex K I).f n = totalToHomComplexX K I n :=
  rfl

/-- The morphism from the Hom complex to the total complex of the Hom bicomplex in degree `n` given
by the terms in the finite set `s`. -/
noncomputable def homComplexXToTotalOfSupport (s : Finset ℤ) (n : ℤ) :
    (HomComplex K I).X n ⟶ ((homBicomplex K I).total (ComplexShape.up ℤ)).X n :=
  ∑ p ∈ s, summandFrom K I p n ≫
    (homBicomplex K I).ιTotal (ComplexShape.up ℤ) p (n - p) n (by simp [ComplexShape.π_def])

/-- If the terms outside of `s` are zero, then `homComplexXToTotalOfSupport` is a left inverse of
`totalToHomComplexX`. -/
lemma totalToHomComplexX_homComplexXToTotalOfSupport {s : Finset ℤ} {n : ℤ}
    (hs : HasVanishingSummands K I s n) :
    totalToHomComplexX K I n ≫ homComplexXToTotalOfSupport K I s n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  simp only [ComplexShape.π_def] at hpq
  obtain rfl : q = n - p := by lia
  rw [← Category.assoc, ιTotal_totalToHomComplexX, Category.comp_id]
  rw [homComplexXToTotalOfSupport, Preadditive.comp_sum, Finset.sum_eq_single p
    (fun t _ htp ↦ by
      rw [← Category.assoc, summandTo_summandFrom_of_ne K I p t n htp, Limits.zero_comp])
    (fun hp ↦ (isZero_summand_of_hasVanishingSummands K I hs hp).eq_of_src _ _),
    ← Category.assoc, summandTo_summandFrom, Category.id_comp]

/-- If the terms outside of `s` are zero, then `homComplexXToTotalOfSupport` is a right inverse of
`totalToHomComplexX`. -/
lemma homComplexXToTotalOfSupport_totalToHomComplexX {s : Finset ℤ} {n : ℤ}
    (hs : HasVanishingSummands K I s n) :
    homComplexXToTotalOfSupport K I s n ≫ totalToHomComplexX K I n = 𝟙 _ := by
  have hsum : homComplexXToTotalOfSupport K I s n ≫ totalToHomComplexX K I n
      = ∑ p ∈ s, summandFrom K I p n ≫ summandTo K I p (n - p) n := by
    rw [homComplexXToTotalOfSupport, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Category.assoc, ιTotal_totalToHomComplexX]
  rw [hsum]
  refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  rw [ConcreteCategory.id_apply, finsetSum_apply,
    Finset.sum_congr rfl fun p _ ↦ summandFrom_summandTo_apply K I p n z]
  exact sum_single_v_eq_of_hasVanishingSummands K I hs z

/-- If the terms outside of a finite set are zero, then the total complex of the Hom bicomplex is
isomorphic to the Hom complex. -/
noncomputable def totalIsoHomComplexOfSupport (s : Finset ℤ)
    (hs : ∀ n, HasVanishingSummands K I s n) :
    (homBicomplex K I).total (ComplexShape.up ℤ) ≅ HomComplex K I :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := totalToHomComplexX K I n
        inv := homComplexXToTotalOfSupport K I s n
        hom_inv_id := totalToHomComplexX_homComplexXToTotalOfSupport K I (hs n)
        inv_hom_id := homComplexXToTotalOfSupport_totalToHomComplexX K I (hs n) })
    (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      exact totalToHomComplexX_comm K I i)

/-- The isomorphism `totalIsoHomComplexOfSupport` is given by `totalToHomComplex`. -/
@[simp]
lemma totalIsoHomComplexOfSupport_hom (s : Finset ℤ)
    (hs : ∀ n, HasVanishingSummands K I s n) :
    (totalIsoHomComplexOfSupport K I s hs).hom = totalToHomComplex K I :=
  rfl

end HomBicomplex

end CochainComplex
