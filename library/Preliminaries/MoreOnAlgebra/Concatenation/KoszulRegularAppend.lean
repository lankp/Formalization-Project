/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/Concatenation/KoszulRegularAppend.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.SpreadToStandardOpen
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.RegularIsQuasiRegular
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.MoreOnAlgebra.Append
public import Preliminaries.MoreOnAlgebra.Augmentation
public import Preliminaries.MoreOnAlgebra.FlatBaseChange

/-!
# Concatenating Koszul-regular sequences

Let `A` be a commutative ring, `f₁, …, f_n ∈ A` and `I = (f₁, …, f_n)`.  If `f₁, …, f_n` is
Koszul-regular in `A` and the images of `g₁, …, g_m` are Koszul-regular in `A/I`, then
`f₁, …, f_n, g₁, …, g_m` is Koszul-regular in `A`.

## Main results

* `Koszul.koszul_regular_append` (Stacks Tag 0669, Lemma 15.30.7): if `f₁, …, f_n` is
  Koszul-regular in `A` and `ḡ₁, …, ḡ_m` is Koszul-regular in `A/I`, then the concatenation
  `f₁, …, f_n, g₁, …, g_m` is Koszul-regular in `A`.

## References

* [Stacks Project, Tag 0669](https://stacks.math.columbia.edu/tag/0669)
* [Stacks Project, Tag 068M](https://stacks.math.columbia.edu/tag/068M)
* [Stacks Project, Tag 0667](https://stacks.math.columbia.edu/tag/0667)
* [Stacks Project, Tag 066A](https://stacks.math.columbia.edu/tag/066A)
* [Stacks Project, Tag 0664](https://stacks.math.columbia.edu/tag/0664)
* [Stacks Project, Tag 0133](https://stacks.math.columbia.edu/tag/0133)
-/

@[expose] public section

namespace Koszul

universe u

open CategoryTheory CategoryTheory.Limits

/-! ## Shared infrastructure -/

/-! ### Vanishing of the Koszul complex above its length -/

/-! ### Reversing a bounded chain bicomplex -/

section Reindex

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]

/-- The double complex `Z` with each column turned into a cochain complex in degrees at most `b`:
the term of homological degree `q` stands in degree `b - q`. -/
private noncomputable abbrev reverseColumns
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (b : ℤ) :=
  (((ComplexShape.embeddingUpIntLE b).extendFunctor C).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj Z

/-- The first-quadrant double complex `Z` as a double cochain complex: the term at `(p, q)` stands
at `(-p, b - q)`. -/
private noncomputable abbrev reverseDouble
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (b : ℤ) :
    HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (reverseColumns Z b).extend ComplexShape.embeddingDownNat

/-- The term of the reversed double complex at `(-p, b - q)` is the term of `Z` at `(p, q)`. -/
private noncomputable def reverseDoubleXIso
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (p q : ℕ) {p' q' : ℤ} (hp : -(p : ℤ) = p') (hq : b - q = q') :
    ((reverseDouble Z b).X p').X q' ≅ (Z.X p).X q :=
  (HomologicalComplex.eval C (ComplexShape.up ℤ) q').mapIso
    ((reverseColumns Z b).extendXIso ComplexShape.embeddingDownNat hp) ≪≫
      (Z.X p).extendXIso (ComplexShape.embeddingUpIntLE b) hq

/-- The map from the total complex of `Z` in degree `n` to that of the reversed double complex in
degree `b - n`, the identity on each summand. -/
private noncomputable def reverseTotalMap
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (n : ℕ) :
    (Z.total (ComplexShape.down ℕ)).X n ⟶
      ((reverseDouble Z b).total (ComplexShape.up ℤ)).X (b - n) :=
  Z.totalDesc fun p q h ↦ (reverseDoubleXIso Z b p q rfl rfl).inv ≫
    (reverseDouble Z b).ιTotal (ComplexShape.up ℤ) (-(p : ℤ)) (b - q) (b - n)
      (by change -(p : ℤ) + (b - q) = b - n; change p + q = n at h; lia)

private theorem ι_reverseTotalMap
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (p q n : ℕ) (h : p + q = n) :
    Z.ιTotal (ComplexShape.down ℕ) p q n h ≫ reverseTotalMap Z b n =
      (reverseDoubleXIso Z b p q rfl rfl).inv ≫
        (reverseDouble Z b).ιTotal (ComplexShape.up ℤ) (-(p : ℤ)) (b - q) (b - n)
          (by change -(p : ℤ) + (b - q) = b - n; lia) := by
  apply HomologicalComplex₂.ι_totalDesc

omit [HasCountableCoproducts C] in
private theorem reverseDouble_isZero_X_of_pos
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b p : ℤ) (hp : 0 < p) : IsZero ((reverseDouble Z b).X p) :=
  (reverseColumns Z b).isZero_extend_X ComplexShape.embeddingDownNat p
    (fun i ↦ by change -(i : ℤ) ≠ p; lia)

/-- The reversed double complex vanishes in every entry over a positive first degree. -/
private theorem reverseDouble_isZero_XX_of_pos {D : Type*} [Category* D] [Abelian D]
    (Z : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b p q : ℤ) (hp : 0 < p) : IsZero (((reverseDouble Z b).X p).X q) :=
  Functor.map_isZero (HomologicalComplex.eval D (ComplexShape.up ℤ) q)
    (reverseDouble_isZero_X_of_pos Z b p hp)

/-- Reindexing a nonpositive `p : ℤ` through `ComplexShape.embeddingDownNat` is the identity. -/
private theorem embeddingDownNat_f_toNat_neg (p : ℤ) (hp : p ≤ 0) :
    ComplexShape.embeddingDownNat.f (-p).toNat = p := by
  change -((-p).toNat : ℤ) = p
  lia

omit [HasCountableCoproducts C] in
private theorem reverseDouble_isZero_XX_of_lt
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b p q : ℤ) (hq : b < q) : IsZero (((reverseDouble Z b).X p).X q) := by
  by_cases hp : p ≤ 0
  · exact ((Z.X (-p).toNat).isZero_extend_X (ComplexShape.embeddingUpIntLE b) q
      (fun j ↦ by change b - (j : ℤ) ≠ q; lia)).of_iso
        ((HomologicalComplex.eval C (ComplexShape.up ℤ) q).mapIso
          ((reverseColumns Z b).extendXIso ComplexShape.embeddingDownNat
            (embeddingDownNat_f_toNat_neg p hp)))
  · exact reverseDouble_isZero_XX_of_pos Z b p q (by lia)

/-- The map from the total complex of the reversed double complex in degree `b - n` to that of `Z`
in degree `n`, the identity on each summand. -/
private noncomputable def reverseTotalInv
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (n : ℕ) :
    ((reverseDouble Z b).total (ComplexShape.up ℤ)).X (b - n) ⟶
      (Z.total (ComplexShape.down ℕ)).X n :=
  (reverseDouble Z b).totalDesc fun p q h ↦
    if hp : p ≤ 0 then
      if hq : q ≤ b then
        (reverseDoubleXIso Z b (-p).toNat (b - q).toNat
          (by lia) (by lia)).hom ≫
            Z.ιTotal (ComplexShape.down ℕ) (-p).toNat (b - q).toNat n
              (by change p + q = b - n at h; change _ + _ = n; lia)
      else (reverseDouble_isZero_XX_of_lt Z b p q (by lia)).to_ _
    else (reverseDouble_isZero_XX_of_pos Z b p q (by lia)).to_ _

private theorem ι_reverseTotalInv
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (p q n : ℕ) (h : p + q = n) :
    (reverseDouble Z b).ιTotal (ComplexShape.up ℤ) (-(p : ℤ)) (b - q) (b - n)
        (by change -(p : ℤ) + (b - q) = b - n; lia) ≫ reverseTotalInv Z b n =
      (reverseDoubleXIso Z b p q rfl rfl).hom ≫
        Z.ιTotal (ComplexShape.down ℕ) p q n h := by
  rw [reverseTotalInv, HomologicalComplex₂.ι_totalDesc]
  simp only [neg_nonpos.mpr (Int.natCast_nonneg p), sub_le_self _ (Int.natCast_nonneg q),
    ↓reduceDIte]
  congr! <;> simp

/-- The total complex of `Z` in degree `n` is that of the reversed double complex in degree `b - n`.
-/
private noncomputable def reverseTotalXIso
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (n : ℕ) :
    (Z.total (ComplexShape.down ℕ)).X n ≅
      ((reverseDouble Z b).total (ComplexShape.up ℤ)).X (b - n) where
  hom := reverseTotalMap Z b n
  inv := reverseTotalInv Z b n
  hom_inv_id := by
    apply HomologicalComplex₂.total.hom_ext (ComplexShape.down ℕ)
    intro p q h
    change p + q = n at h
    rw [← Category.assoc, ι_reverseTotalMap Z b p q n h, Category.assoc,
      ι_reverseTotalInv Z b p q n h]
    simp
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext (ComplexShape.up ℤ)
    intro p q h
    by_cases hp : p ≤ 0
    · by_cases hq : q ≤ b
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, -(i : ℤ) = p := ⟨(-p).toNat, by lia⟩
        obtain ⟨j, hj⟩ : ∃ j : ℕ, b - j = q := ⟨(b - q).toNat, by lia⟩
        subst p q
        have hij : i + j = n := by change -(i : ℤ) + (b - j) = b - n at h; lia
        rw [← Category.assoc, ι_reverseTotalInv Z b i j n hij, Category.assoc,
          ι_reverseTotalMap]
        simp
      · exact (reverseDouble_isZero_XX_of_lt Z b p q (by lia)).eq_of_src _ _
    · exact (reverseDouble_isZero_XX_of_pos Z b p q (by lia)).eq_of_src _ _

omit [HasCountableCoproducts C] in
private theorem reverseDoubleXIso_inv_d₁
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (p p' q : ℕ) :
    (reverseDoubleXIso Z b p q rfl rfl).inv ≫
        ((reverseDouble Z b).d (-(p : ℤ)) (-(p' : ℤ))).f (b - q) =
      (Z.d p p').f q ≫ (reverseDoubleXIso Z b p' q rfl rfl).inv := by
  have h₁ : ((reverseColumns Z b).extendXIso ComplexShape.embeddingDownNat (i := p) rfl).inv ≫
        ((reverseColumns Z b).extend ComplexShape.embeddingDownNat).d _ _ =
      (reverseColumns Z b).d p p' ≫
        ((reverseColumns Z b).extendXIso ComplexShape.embeddingDownNat (i := p') rfl).inv := by
    rw [extend_d_eq (reverseColumns Z b) ComplexShape.embeddingDownNat rfl rfl,
      Iso.inv_hom_id_assoc]
  have h₂ : ((Z.X p).extendXIso (ComplexShape.embeddingUpIntLE b) (i := q) rfl).inv ≫
        (extendMap (Z.d p p') (ComplexShape.embeddingUpIntLE b)).f _ =
      (Z.d p p').f q ≫
        ((Z.X p').extendXIso (ComplexShape.embeddingUpIntLE b) (i := q) rfl).inv := by
    rw [extendMap_f (Z.d p p') (ComplexShape.embeddingUpIntLE b) rfl, Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (congrArg (Hom.f · (b - q)) h₁)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _)))

omit [HasCountableCoproducts C] in
private theorem reverseDoubleXIso_inv_d₂
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (p q q' : ℕ) :
    (reverseDoubleXIso Z b p q rfl rfl).inv ≫
        ((reverseDouble Z b).X (-(p : ℤ))).d (b - q) (b - q') =
      (Z.X p).d q q' ≫ (reverseDoubleXIso Z b p q' rfl rfl).inv := by
  have h : ((Z.X p).extendXIso (ComplexShape.embeddingUpIntLE b) (i := q) rfl).inv ≫
        ((Z.X p).extend (ComplexShape.embeddingUpIntLE b)).d _ _ =
      (Z.X p).d q q' ≫
        ((Z.X p).extendXIso (ComplexShape.embeddingUpIntLE b) (i := q') rfl).inv := by
    rw [extend_d_eq (Z.X p) (ComplexShape.embeddingUpIntLE b) rfl rfl, Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (((reverseColumns Z b).extendXIso
      ComplexShape.embeddingDownNat (i := p) rfl).inv.comm (b - q) (b - q'))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _)))

private theorem reverseTotalMap_d₁
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (p q n : ℕ) (h : p + q = n + 1) :
    (reverseDoubleXIso Z b p q rfl rfl).inv ≫
        (reverseDouble Z b).d₁ (ComplexShape.up ℤ) (-(p : ℤ)) (b - q) (b - n) =
      Z.d₁ (ComplexShape.down ℕ) p q n ≫ reverseTotalMap Z b n := by
  cases p with
  | zero =>
    rw [HomologicalComplex₂.d₁_eq_zero Z _ 0 q n (by simp)]
    have hd : ((reverseDouble Z b).d (-((0 : ℕ) : ℤ)) 1).f (b - q) = 0 :=
      (reverseDouble_isZero_XX_of_pos Z b 1 (b - q) (by lia)).eq_of_tgt _ _
    rw [HomologicalComplex₂.d₁_eq' _ _
      (show (ComplexShape.up ℤ).Rel (-((0 : ℕ) : ℤ)) 1 from rfl), hd]
    simp
  | succ p =>
    have hp : (ComplexShape.up ℤ).Rel (-((p + 1 : ℕ) : ℤ)) (-(p : ℤ)) := by
      change -((p + 1 : ℕ) : ℤ) + 1 = -(p : ℤ)
      lia
    rw [HomologicalComplex₂.d₁_eq _ _ hp _ _ (by change _ + _ = _; lia),
      HomologicalComplex₂.d₁_eq Z _ (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl)
        q n (by change p + q = n; lia)]
    change _ ≫ ((1 : ℤˣ) • _) = ((1 : ℤˣ) • _) ≫ _
    simp only [one_smul]
    rw [← Category.assoc, reverseDoubleXIso_inv_d₁, Category.assoc, Category.assoc,
      ι_reverseTotalMap Z b p q n (by lia)]

private theorem reverseTotalMap_d₂
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (p q n : ℕ) (h : p + q = n + 1) :
    (reverseDoubleXIso Z b p q rfl rfl).inv ≫
        (reverseDouble Z b).d₂ (ComplexShape.up ℤ) (-(p : ℤ)) (b - q) (b - n) =
      Z.d₂ (ComplexShape.down ℕ) p q n ≫ reverseTotalMap Z b n := by
  cases q with
  | zero =>
    rw [HomologicalComplex₂.d₂_eq_zero Z _ p 0 n (by simp)]
    have hd : ((reverseDouble Z b).X (-(p : ℤ))).d (b - (0 : ℕ)) (b - (0 : ℕ) + 1) = 0 :=
      (reverseDouble_isZero_XX_of_lt Z b (-(p : ℤ)) (b - (0 : ℕ) + 1) (by lia)).eq_of_tgt _ _
    rw [HomologicalComplex₂.d₂_eq' _ _ _
      (show (ComplexShape.up ℤ).Rel (b - (0 : ℕ)) (b - (0 : ℕ) + 1) from rfl), hd]
    simp
  | succ q =>
    have hq : (ComplexShape.up ℤ).Rel (b - ((q + 1 : ℕ) : ℤ)) (b - q) := by
      change b - ((q + 1 : ℕ) : ℤ) + 1 = b - q
      lia
    rw [HomologicalComplex₂.d₂_eq _ _ _ hq _ (by change _ + _ = _; lia),
      HomologicalComplex₂.d₂_eq Z _ p
        (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl) n (by change p + q = n; lia)]
    have hs : ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) (-(p : ℤ), b - ((q + 1 : ℕ) : ℤ)) =
        ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ) (p, q + 1) := by
      change (-(p : ℤ)).negOnePow = (-1 : ℤˣ) ^ p
      rw [Int.negOnePow_neg]
      exact Units.ext (Int.coe_negOnePow_natCast p)
    rw [hs, Linear.comp_units_smul, Linear.units_smul_comp]
    congr 1
    rw [← Category.assoc, reverseDoubleXIso_inv_d₂, Category.assoc, Category.assoc,
      ι_reverseTotalMap Z b p q n (by lia)]

/-- The total complex of `Z` is that of the reversed double complex, restricted to the degrees at
most `b`. -/
private noncomputable def reverseTotalIso
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (b : ℤ) :
    Z.total (ComplexShape.down ℕ) ≅
      ((reverseDouble Z b).total (ComplexShape.up ℤ)).restriction
        (ComplexShape.embeddingUpIntLE b) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ reverseTotalXIso Z b n) (by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    apply HomologicalComplex₂.total.hom_ext (ComplexShape.down ℕ)
    intro p q h
    change p + q = j + 1 at h
    change _ ≫ reverseTotalMap Z b (j + 1) ≫ _ = _ ≫ _ ≫ reverseTotalMap Z b j
    refine ((Category.assoc _ _ _).symm.trans (ι_reverseTotalMap Z b p q (j + 1) h =≫ _)).trans ?_
    refine ((_ ≫= HomologicalComplex₂.total_d _ _ _ _).trans
      ((Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·)
        ((Category.assoc _ _ _).trans ((_ ≫= HomologicalComplex₂.ι_D₁ _ _ _ _ _ _ _).trans
          (reverseTotalMap_d₁ Z b p q j h)))
        ((Category.assoc _ _ _).trans ((_ ≫= HomologicalComplex₂.ι_D₂ _ _ _ _ _ _ _).trans
          (reverseTotalMap_d₂ Z b p q j h)))))).trans ?_
    exact (((Category.assoc _ _ _).symm.trans (((_ ≫= HomologicalComplex₂.total_d _ _ _ _).trans
      ((Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·)
        (HomologicalComplex₂.ι_D₁ _ _ _ _ _ _ _) (HomologicalComplex₂.ι_D₂ _ _ _ _ _ _ _))))
          =≫ _)).trans (Preadditive.add_comp _ _ _ _ _ _)).symm)

/-- For `i ≠ 0`, the homology of the total complex of `Z` in degree `i` is that of the total complex
of the reversed double complex in degree `b - i`. -/
private noncomputable def reverseTotalHomologyIso
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (b : ℤ) (i : ℕ) (hi : i ≠ 0) :
    (Z.total (ComplexShape.down ℕ)).homology i ≅
      ((reverseDouble Z b).total (ComplexShape.up ℤ)).homology (b - i) :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) i).mapIso
    (reverseTotalIso Z b) ≪≫
      ((reverseDouble Z b).total (ComplexShape.up ℤ)).restrictionHomologyIso
        (ComplexShape.embeddingUpIntLE b) (i + 1) i (i - 1)
        (by apply ComplexShape.prev_eq'; rfl)
        (by apply ComplexShape.next_eq'; change i - 1 + 1 = i; lia)
        rfl rfl rfl
        (by apply ComplexShape.prev_eq'; change b - ((i + 1 : ℕ) : ℤ) + 1 = b - i; lia)
        (by apply ComplexShape.next_eq'; change b - i + 1 = b - ((i - 1 : ℕ) : ℤ); lia)

/-- The map of reversed double complexes induced by a map of double complexes. -/
private noncomputable abbrev reverseDoubleMap
    {Z Z' : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (f : Z ⟶ Z') (b : ℤ) : reverseDouble Z b ⟶ reverseDouble Z' b :=
  extendMap ((((ComplexShape.embeddingUpIntLE b).extendFunctor C).mapHomologicalComplex
    (ComplexShape.down ℕ)).map f) ComplexShape.embeddingDownNat

omit [HasCountableCoproducts C] in
private theorem quasiIso_iso_hom_comp_comp_iso_inv {ι : Type*} {c : ComplexShape ι}
    {K K' L L' : HomologicalComplex C c} (e : K ≅ K') (e' : L ≅ L') {g : K' ⟶ L'}
    (h : QuasiIso g) : QuasiIso (e.hom ≫ g ≫ e'.inv) := inferInstance

omit [HasCountableCoproducts C] in
private theorem reverseDoubleMap_quasiIso
    {Z Z' : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (f : Z ⟶ Z') (b p : ℤ) (hf : ∀ i, QuasiIso (f.f i)) :
    QuasiIso ((reverseDoubleMap f b).f p) := by
  by_cases hp : p ≤ 0
  · rw [reverseDoubleMap, extendMap_f _ _ (embeddingDownNat_f_toNat_neg p hp)]
    have h : QuasiIso (extendMap (f.f (-p).toNat) (ComplexShape.embeddingUpIntLE b)) :=
      (quasiIso_extendMap_iff _ _).mpr (hf _)
    exact quasiIso_iso_hom_comp_comp_iso_inv _ _ h
  · have hZ := reverseDouble_isZero_X_of_pos Z b p (by lia)
    have hZ' := reverseDouble_isZero_X_of_pos Z' b p (by lia)
    have : IsIso ((reverseDoubleMap f b).f p) := hZ.isIso hZ' _
    infer_instance

omit [HasCountableCoproducts C] in
private theorem reverseDouble_isZero_XX_of_neg
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (b : ℕ)
    (hZ : ∀ p q : ℕ, b < q → IsZero ((Z.X p).X q))
    (p q : ℤ) (hq : q < 0) : IsZero (((reverseDouble Z b).X p).X q) := by
  by_cases hp : p ≤ 0
  · exact (hZ (-p).toNat ((b : ℤ) - q).toNat (by lia)).of_iso
      (reverseDoubleXIso Z b (-p).toNat ((b : ℤ) - q).toNat (by lia) (by lia))
  · exact reverseDouble_isZero_XX_of_pos Z b p q (by lia)

omit [HasCountableCoproducts C] in
private theorem reverseDouble_isZero_X_of_lt
    (Z : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (a b : ℕ)
    (hZ : ∀ p : ℕ, a < p → IsZero (Z.X p))
    (p : ℤ) (hp : p < -(a : ℤ)) : IsZero ((reverseDouble Z b).X p) := by
  exact (Functor.map_isZero ((ComplexShape.embeddingUpIntLE b).extendFunctor C)
    (hZ (-p).toNat (by lia))).of_iso
      ((reverseColumns Z b).extendXIso ComplexShape.embeddingDownNat
        (embeddingDownNat_f_toNat_neg p (by lia)))

/-- Stacks Tag 0133 for bounded chain bicomplexes. A columnwise quasi-isomorphism of
bounded chain bicomplexes induces an isomorphism on total homology in positive degrees. -/
private noncomputable def totalHomologyIsoOfColumnQuasiIso
    {Z Z' : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (f : Z ⟶ Z') (a b : ℕ)
    (hp : ∀ p : ℕ, a < p → IsZero (Z.X p))
    (hq : ∀ p q : ℕ, b < q → IsZero ((Z.X p).X q))
    (hp' : ∀ p : ℕ, a < p → IsZero (Z'.X p))
    (hq' : ∀ p q : ℕ, b < q → IsZero ((Z'.X p).X q))
    (hf : ∀ p, QuasiIso (f.f p)) (i : ℕ) (hi : i ≠ 0) :
    (Z.total (ComplexShape.down ℕ)).homology i ≅
      (Z'.total (ComplexShape.down ℕ)).homology i := by
  have : QuasiIso (HomologicalComplex₂.total.map (reverseDoubleMap f b) (ComplexShape.up ℤ)) :=
    DCAG.TotalComplexQuasiIso.quasiIso_total_map (reverseDoubleMap f b) (-(a : ℤ))
      (reverseDouble_isZero_XX_of_neg Z b hq) (reverseDouble_isZero_X_of_lt Z a b hp)
      (reverseDouble_isZero_XX_of_neg Z' b hq') (reverseDouble_isZero_X_of_lt Z' a b hp')
      (fun p ↦ reverseDoubleMap_quasiIso f b p hf)
  exact reverseTotalHomologyIso Z b i hi ≪≫
    asIso (homologyMap (HomologicalComplex₂.total.map (reverseDoubleMap f b)
      (ComplexShape.up ℤ)) ((b : ℤ) - i)) ≪≫
    (reverseTotalHomologyIso Z' b i hi).symm

/-- A columnwise quasi-isomorphism of bounded chain bicomplexes preserves vanishing
of positive total homology. -/
private theorem isZero_total_homology_of_column_quasiIso
    {Z Z' : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (f : Z ⟶ Z') (a b : ℕ)
    (hp : ∀ p : ℕ, a < p → IsZero (Z.X p))
    (hq : ∀ p q : ℕ, b < q → IsZero ((Z.X p).X q))
    (hp' : ∀ p : ℕ, a < p → IsZero (Z'.X p))
    (hq' : ∀ p q : ℕ, b < q → IsZero ((Z'.X p).X q))
    (hf : ∀ p, QuasiIso (f.f p)) (i : ℕ) (hi : i ≠ 0)
    (h : IsZero ((Z.total (ComplexShape.down ℕ)).homology i)) :
    IsZero ((Z'.total (ComplexShape.down ℕ)).homology i) :=
  h.of_iso (totalHomologyIsoOfColumnQuasiIso f a b hp hq hp' hq' hf i hi).symm

/-- A columnwise quasi-isomorphism of bounded chain bicomplexes reflects vanishing of positive
total homology from the target to the source. -/
private theorem isZero_total_homology_of_column_quasiIso'
    {Z Z' : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (f : Z ⟶ Z') (a b : ℕ)
    (hp : ∀ p : ℕ, a < p → IsZero (Z.X p))
    (hq : ∀ p q : ℕ, b < q → IsZero ((Z.X p).X q))
    (hp' : ∀ p : ℕ, a < p → IsZero (Z'.X p))
    (hq' : ∀ p q : ℕ, b < q → IsZero ((Z'.X p).X q))
    (hf : ∀ p, QuasiIso (f.f p)) (i : ℕ) (hi : i ≠ 0)
    (h : IsZero ((Z'.total (ComplexShape.down ℕ)).homology i)) :
    IsZero ((Z.total (ComplexShape.down ℕ)).homology i) :=
  h.of_iso (totalHomologyIsoOfColumnQuasiIso f a b hp hq hp' hq' hf i hi)

end Reindex

/-! ### The graded symmetry of `ComplexShape.down ℕ` -/

/-- The symmetry of the total complex of chain complexes, with the sign `(-1) ^ (p q)`. -/
@[instance_reducible] private def chainTotalSymmetry :
    TotalComplexShapeSymmetry (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    rintro p p' h q
    change p' + 1 = p at h
    subst p
    change (-1 : ℤˣ) ^ ((p' + 1) * q) * 1 = (-1 : ℤˣ) ^ q * (-1 : ℤˣ) ^ (p' * q)
    rw [add_mul, one_mul, pow_add, mul_one, mul_comm]
  σ_ε₂ := by
    rintro p q q' h
    change q' + 1 = q at h
    subst q
    change (-1 : ℤˣ) ^ (p * (q' + 1)) * (-1 : ℤˣ) ^ p = 1 * (-1 : ℤˣ) ^ (p * q')
    rw [mul_add, mul_one, pow_add, mul_assoc, Int.units_mul_self, mul_one, one_mul]

/-! ## Joining Koszul-regular sequences (Tag 0669) -/

section Append

open scoped TensorProduct

private theorem koszul_exactAt_of_regular {A : Type*} [CommRing A] {n : ℕ}
    {f : Fin n → A} (hf : Koszul.IsKoszulRegular f) (i : ℕ) (hi : i ≠ 0) :
    (Koszul.seqComplex f).ExactAt i := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact hf i hi

/-- If the images of the elements in `S` form a Koszul-regular sequence, then the Koszul complex
with coefficients in `S` is exact in positive degrees. -/
private theorem exactAt_seqComplexTensor_of_isKoszulRegular_map {A S : Type*} [CommRing A]
    [CommRing S] [Algebra A S] {n : ℕ} {f : Fin n → A}
    (hf : Koszul.IsKoszulRegular (fun j ↦ algebraMap A S (f j)))
    {e : (k : ℕ) → (⋀[A]^k (Fin n → A)) ⊗[A] S ≃ₗ[A] ⋀[S]^k (Fin n → S)}
    (comm : ∀ (k : ℕ) (x : (⋀[A]^(k + 1) (Fin n → A)) ⊗[A] S),
      e k (LinearMap.rTensor S (Koszul.d (Koszul.seqDual f) k) x) =
        Koszul.d (Koszul.seqDual fun j ↦ algebraMap A S (f j)) k (e (k + 1) x)) {k : ℕ} :
    (seqComplexTensor f S).ExactAt (k + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 1 + 1) (k + 1) k
    (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker]
  have hex := koszul_exactAt_of_regular hf (k + 1) (by lia)
  rw [HomologicalComplex.exactAt_iff' _ (k + 1 + 1) (k + 1) k
    (by simp) (by simp),
    CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] at hex ⊢
  simp only [Koszul.seqComplex_d] at hex
  simp only [Koszul.seqComplexTensor_d]
  change LinearMap.range
      (Koszul.d (Koszul.seqDual (fun j ↦ algebraMap A S (f j))) (k + 1)) =
    LinearMap.ker (Koszul.d (Koszul.seqDual (fun j ↦ algebraMap A S (f j))) k) at hex
  change LinearMap.range (LinearMap.rTensor S (Koszul.d (Koszul.seqDual f) (k + 1))) =
    LinearMap.ker (LinearMap.rTensor S (Koszul.d (Koszul.seqDual f) k))
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    apply (e k).injective
    rw [comm, comm, show e k 0 = 0 from (e k).map_zero]
    exact LinearMap.congr_fun (Koszul.d_comp_d _ k) (e (k + 1 + 1) x)
  · intro x hx
    have hx' : e (k + 1) x ∈ LinearMap.ker
        (Koszul.d (Koszul.seqDual (fun j ↦ algebraMap A S (f j))) k) := by
      rw [LinearMap.mem_ker, ← comm, LinearMap.mem_ker.mp hx,
        show e k 0 = 0 from (e k).map_zero]
    obtain ⟨y, hy⟩ := hex.symm ▸ hx'
    refine ⟨(e (k + 1 + 1)).symm y, ?_⟩
    apply (e (k + 1)).injective
    rw [comm, LinearEquiv.apply_symm_apply, hy]

private theorem koszul_regularOn_of_baseChange_regular {A S : Type*}
    [CommRing A] [CommRing S] [Algebra A S] {n : ℕ} (f : Fin n → A)
    (hf : Koszul.IsKoszulRegular (fun j ↦ algebraMap A S (f j))) :
    Koszul.IsKoszulRegularOn f S := by
  choose β hβ using fun k ↦
    KoszulC.extPow_baseChange_natEquiv (R := A) (S := S) (r := n) k
  let e (k : ℕ) : ((⋀[A]^k (Fin n → A)) ⊗[A] S) ≃ₗ[A]
      (⋀[S]^k (Fin n → S)) :=
    (TensorProduct.comm A _ _).trans ((β k).restrictScalars A)
  have he (k : ℕ) (x : (⋀[A]^k (Fin n → A))) (s : S) :
      e k (x ⊗ₜ[A] s) = s • β k (1 ⊗ₜ[A] x) := by
    change β k (s ⊗ₜ[A] x) = _
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have comm (k : ℕ) (x : ((⋀[A]^(k + 1) (Fin n → A)) ⊗[A] S)) :
      e k (LinearMap.rTensor S (Koszul.d (Koszul.seqDual f) k) x) =
        Koszul.d (Koszul.seqDual (fun j ↦ algebraMap A S (f j))) k (e (k + 1) x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x s =>
      rw [LinearMap.rTensor_tmul, he, he, map_smul,
        KoszulC.d_baseChange_comm f β hβ k x]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro i hi
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by lia⟩
  exact exactAt_seqComplexTensor_of_isKoszulRegular_map hf comm

open MonoidalCategory in
/-- The tensor product of `K` with a module in degree zero has the term `K.X n ⊗ M` in degree `n`.
-/
private noncomputable def tensorSingleXIso {A : Type*} [CommRing A]
    (K : ChainComplex (ModuleCat A) ℕ) (M : ModuleCat A) (n : ℕ) :
    (HomologicalComplex.tensorObj K
      ((HomologicalComplex.single (ModuleCat A) (.down ℕ) 0).obj M)).X n ≅
        K.X n ⊗ M := by
  let S := (HomologicalComplex.single (ModuleCat A) (.down ℕ) 0).obj M
  let π : ∀ p q : ℕ, p + q = n →
      (MonoidalCategory.tensorObj (K.X p) (S.X q) ⟶
        MonoidalCategory.tensorObj (K.X n) M) :=
    fun p q h ↦ if hq : q = 0 then by
      subst q
      obtain rfl : p = n := by lia
      exact 𝟙 _
    else 0
  refine
    { hom := HomologicalComplex.mapBifunctorDesc π
      inv := HomologicalComplex.ιTensorObj K S n 0 n (Nat.add_zero n)
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    refine ((Category.assoc _ _ _).symm.trans
      (HomologicalComplex.ι_mapBifunctorDesc _ _ _ _ =≫ _)).trans ?_
    by_cases hq : q = 0
    · subst q
      obtain rfl : p = n := h
      simp only [π, dite_eq_left, Category.comp_id]
      exact Category.id_comp _
    · have hz := (tensorLeft (K.X p)).map_isZero
        (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 M q hq)
      exact hz.eq_of_src _ _
  · change HomologicalComplex.ιMapBifunctor K S (curriedTensor (ModuleCat A))
      (.down ℕ) n 0 n (Nat.add_zero n) ≫ HomologicalComplex.mapBifunctorDesc π = _
    exact (HomologicalComplex.ι_mapBifunctorDesc ..).trans (dite_eq_left rfl)

open MonoidalCategory in
/-- Tensoring the terms of `K` with `M` is the tensor product of `K` with the complex `M` in degree
zero. -/
private noncomputable def tensorSingleIso {A : Type*} [CommRing A]
    (K : ChainComplex (ModuleCat A) ℕ) (M : ModuleCat A) :
    ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K ≅
      HomologicalComplex.tensorObj K
        ((HomologicalComplex.single (ModuleCat A) (.down ℕ) 0).obj M) := by
  let S := (HomologicalComplex.single (ModuleCat A) (.down ℕ) 0).obj M
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (tensorSingleXIso K M n).symm) ?_
  intro i j hij
  change HomologicalComplex.ιTensorObj K S i 0 i (Nat.add_zero i) ≫
    (HomologicalComplex.tensorObj K S).d i j =
      (tensorRight M).map (K.d i j) ≫
        HomologicalComplex.ιTensorObj K S j 0 j (Nat.add_zero j)
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ i 0 j (by simp), add_zero,
    HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ hij 0 j (Nat.add_zero j)]
  exact one_smul _ _

open MonoidalCategory in
/-- The Koszul complex with coefficients in `M` is the Koszul complex with each term tensored with
`M`. -/
private noncomputable def koszulTensorFunctorIso {A : Type*} [CommRing A]
    {n : ℕ} (f : Fin n → A) (M : ModuleCat A) :
    Koszul.seqComplexTensor f M ≅
      ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj (Koszul.seqComplex f) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) ?_
  intro i j hij
  obtain rfl : i = j + 1 := hij.symm
  simp only [Iso.refl_hom,
    Functor.mapHomologicalComplex_obj_d, Koszul.seqComplexTensor_d, Koszul.seqComplex_d]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

open MonoidalCategory in
private theorem koszul_tensor_single_regular {A S : Type u}
    [CommRing A] [CommRing S] [Algebra A S] {n : ℕ} (f : Fin n → A)
    (hf : Koszul.IsKoszulRegular (fun j ↦ algebraMap A S (f j))) (i : ℕ) (hi : i ≠ 0) :
    IsZero ((HomologicalComplex.tensorObj (Koszul.seqComplex f)
      ((HomologicalComplex.single (ModuleCat A) (.down ℕ) 0).obj
        (ModuleCat.of A S))).homology i) := by
  let e := koszulTensorFunctorIso f (ModuleCat.of A S) ≪≫
    tensorSingleIso (Koszul.seqComplex f) (ModuleCat.of A S)
  exact (koszul_regularOn_of_baseChange_regular f hf i hi).of_iso
    ((HomologicalComplex.homologyFunctor _ _ i).mapIso e).symm

open MonoidalCategory in
/-- The tensor product of chain complexes is symmetric. -/
private noncomputable def tensorCommIso {A : Type u} [CommRing A]
    (K L : ChainComplex (ModuleCat A) ℕ) :
    HomologicalComplex.tensorObj K L ≅ HomologicalComplex.tensorObj L K := by
  letI := chainTotalSymmetry
  let F := curriedTensor (ModuleCat A)
  let B := F.mapBifunctorHomologicalComplex (.down ℕ) (.down ℕ)
  let B' := F.flip.mapBifunctorHomologicalComplex (.down ℕ) (.down ℕ)
  let e : (B.obj K).obj L ≅ (B'.obj K).obj L :=
    HomologicalComplex.Hom.isoOfComponents
      (fun p ↦ (NatIso.mapHomologicalComplex
        (BraidedCategory.tensorLeftIsoTensorRight (K.X p)) (.down ℕ)).app L)
      (by
        intro p p' h
        apply HomologicalComplex.Hom.ext
        funext q
        exact (BraidedCategory.braiding_naturality_left (K.d p p') (L.X q)).symm)
  exact HomologicalComplex₂.total.mapIso e (.down ℕ) ≪≫
    HomologicalComplex.mapBifunctorFlipIso L K F (.down ℕ)

open MonoidalCategory in
private theorem koszul_tensor_exactAt {A : Type u} [CommRing A] {n m : ℕ}
    (f : Fin n → A) (g : Fin m → A) (hf : Koszul.IsKoszulRegular f)
    (hg : Koszul.IsKoszulRegular
      (fun j ↦ Ideal.Quotient.mk (Ideal.span (Set.range f)) (g j))) (k : ℕ) :
    (HomologicalComplex.tensorObj (Koszul.seqComplex g) (Koszul.seqComplex f)).ExactAt
      (k + 1) := by
  let Q := ModuleCat.of A (A ⧸ Ideal.span (Set.range f))
  let S := (ChainComplex.single₀ (ModuleCat.{u} A)).obj Q
  let B := ((curriedTensor (ModuleCat A)).mapBifunctorHomologicalComplex
    (.down ℕ) (.down ℕ)).obj (Koszul.seqComplex g)
  have hp (L : ChainComplex (ModuleCat A) ℕ) (p : ℕ) (hp : m < p) :
      IsZero ((B.obj L).X p) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply HomologicalComplex.Hom.ext
    funext q
    exact ((tensorRight (L.X q)).map_isZero (seqComplex_isZero_of_lt g p hp)).eq_of_src _ _
  have hq (p q : ℕ) (hq : n < q) :
      IsZero (((B.obj (Koszul.seqComplex f)).X p).X q) :=
    (tensorLeft ((Koszul.seqComplex g).X p)).map_isZero (seqComplex_isZero_of_lt f q hq)
  have hq' (p q : ℕ) (hq : n < q) : IsZero (((B.obj S).X p).X q) :=
    (tensorLeft ((Koszul.seqComplex g).X p)).map_isZero
      (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 Q q (by lia))
  have hφ (p : ℕ) : QuasiIso ((B.map (Koszul.koszulAugmentation f)).f p) := by
    have : Module.Free A ((Koszul.seqComplex g).X p) :=
      Module.Free.of_basis ((Pi.basisFun A (Fin m)).exteriorPower p)
    have : Module.Flat A ((Koszul.seqComplex g).X p) := inferInstance
    have := koszulAugmentation_quasiIso f hf
    have : (tensorLeft ((Koszul.seqComplex g).X p)).PreservesHomology := inferInstance
    change QuasiIso (((tensorLeft ((Koszul.seqComplex g).X p)).mapHomologicalComplex
      (.down ℕ)).map (Koszul.koszulAugmentation f))
    infer_instance
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine isZero_total_homology_of_column_quasiIso' (B.map (Koszul.koszulAugmentation f)) m n
    (hp _) hq (hp S) hq' hφ (k + 1) (by lia) ?_
  exact koszul_tensor_single_regular g hg (k + 1) (by lia)

/-- If `f` is Koszul-regular and the image of `g` modulo the ideal generated by `f` is
Koszul-regular, then the concatenation of `f` and `g` is Koszul-regular. -/
@[stacks 0669]
theorem koszul_regular_append {A : Type*} [CommRing A] {n m : ℕ}
    (f : Fin n → A) (g : Fin m → A)
    (hf : Koszul.IsKoszulRegular f)
    (hg : Koszul.IsKoszulRegular
      (fun j ↦ Ideal.Quotient.mk (Ideal.span (Set.range f)) (g j))) :
    Koszul.IsKoszulRegular (Fin.append f g) := by
  classical
  intro i hi
  obtain ⟨e⟩ := seqComplex_append_iso_totTensor f g
  apply IsZero.of_iso _ ((HomologicalComplex.homologyFunctor _ _ i).mapIso e)
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by lia⟩
  have h := (koszul_tensor_exactAt f g hf hg k).isZero_homology
  exact h.of_iso ((HomologicalComplex.homologyFunctor _ _ (k + 1)).mapIso
    (tensorCommIso (Koszul.seqComplex f) (Koszul.seqComplex g)))

end Append

end Koszul
