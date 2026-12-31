/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/TotalComplexQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.TotalComplexSymmetry
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.CategoryTheory.CancelIso
public import Preliminaries.DerivedCategories.Embedding.StupidTrunc
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-isomorphisms of total complexes

Let `A` be an abelian category. A morphism of double complexes of `A` which is a quasi-isomorphism
on every column induces a quasi-isomorphism of total complexes, if both double complexes vanish in
negative second degrees and in small first degrees. A double complex whose columns resolve the
terms of a complex `K` has a total complex quasi-isomorphic to `K`.

## Main definitions

* `DCAG.TotalComplexQuasiIso.totalBottomSES`: the short exact sequence of total complexes obtained
  by deleting the lowest column.
* `HomologicalComplex₂.rowZero`: the row of second degree `0` of a double complex.
* `HomologicalComplex₂.DiagonalFinite`: every antidiagonal has only finitely many nonzero terms.
* `HomologicalComplex₂.IsColumnResolution`: the columns of a double complex resolve the terms of a
  complex.
* `HomologicalComplex₂.comparisonMapP`: the morphism from the resolved complex to the total complex.

## Main results

* `DCAG.TotalComplexQuasiIso.quasiIso_total_map`: a quasi-isomorphism on every column induces a
  quasi-isomorphism of total complexes.
* `HomologicalComplex₂.quasiIso_comparisonMapP`,
  `HomologicalComplex₂.quasiIso_total_of_resolution_flip`: the resolved complex is
  quasi-isomorphic to the total complex.

## References

* [Stacks Project, Tag 012Z](https://stacks.math.columbia.edu/tag/012Z)
* [Stacks Project, Tag 0133](https://stacks.math.columbia.edu/tag/0133)
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace DCAG.TotalComplexQuasiIso

universe w v v' u u'

section

variable {C : Type u} [Category.{v} C] {J : Type w} {f : J → C}

/-- A coproduct of zero objects is zero. -/
lemma isZero_cofan_pt [HasZeroMorphisms C] (c : Cofan f) (hc : IsColimit c)
    (hf : ∀ j, IsZero (f j)) : IsZero c.pt :=
  (IsZero.iff_id_eq_zero _).2
    (Cofan.IsColimit.hom_ext hc _ _ (fun j ↦ (hf j).eq_of_src _ _))

end

section

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- If `Z^{p,q} = 0` for `q < 0` and for `p < a`, then only finitely many `Z^{p,q}` with
`p + q = n` are nonzero. -/
lemma finite_not_isZero_of_bounded
    (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a : ℤ)
    (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q)) (hp : ∀ p, p < a → IsZero (Z.X p)) (n : ℤ) :
    {pq : ℤ × ℤ | ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) pq = n ∧ ¬ IsZero ((Z.X pq.1).X pq.2)}.Finite := by
  refine Set.Finite.subset ((Set.finite_Icc a n).image (fun p ↦ (p, n - p))) ?_
  rintro ⟨p, q⟩ ⟨hpq, hz⟩
  have hpq' : p + q = n := hpq
  have hq0 : 0 ≤ q := by
    by_contra h
    exact hz (hq p q (by lia))
  have hpa : a ≤ p := by
    by_contra h
    exact hz (Functor.map_isZero (HomologicalComplex.eval A (ComplexShape.up ℤ) q)
      (hp p (by lia)))
  refine ⟨p, ⟨hpa, by lia⟩, ?_⟩
  have h : n - p = q := by lia
  simp [h]

/-- A double complex vanishing in negative second degrees and in first degrees less than `a` has a
total complex. -/
lemma hasTotal_of_bounded
    (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a : ℤ)
    (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q)) (hp : ∀ p, p < a → IsZero (Z.X p)) :
    Z.HasTotal (ComplexShape.up ℤ) :=
  HomologicalComplex₂.hasTotal_of_finite _ _ (finite_not_isZero_of_bounded Z a hq hp)

/-- The double complex whose only nonzero column is `W`, in first degree `a`. It is an
abbreviation, so that the lemmas on `HomologicalComplex.single` apply. -/
noncomputable abbrev singleColumn (W : CochainComplex A ℤ) (a : ℤ) :
    HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (HomologicalComplex.single (CochainComplex A ℤ) (ComplexShape.up ℤ) a).obj W

/-- The columns of `singleColumn W a` other than the column `a` are zero. -/
lemma isZero_singleColumn_X_X (W : CochainComplex A ℤ) (a p : ℤ) (hp : p ≠ a) (q : ℤ) :
    IsZero (((singleColumn W a).X p).X q) :=
  Functor.map_isZero (HomologicalComplex.eval A (ComplexShape.up ℤ) q)
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a W p hp)

/-- Only finitely many terms of total degree `n` of `singleColumn W a` are nonzero. -/
lemma finite_not_isZero_singleColumn (W : CochainComplex A ℤ) (a n : ℤ) :
    {pq : ℤ × ℤ | ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ) pq = n ∧ ¬ IsZero (((singleColumn W a).X pq.1).X pq.2)}.Finite := by
  refine Set.Finite.subset (Set.finite_singleton (a, n - a)) ?_
  rintro ⟨p, q⟩ ⟨hpq, hz⟩
  have hpq' : p + q = n := hpq
  by_cases hp : p = a
  · have hq : q = n - a := by lia
    simp [hp, hq]
  · exact absurd (isZero_singleColumn_X_X W a p hp q) hz

/-- The double complex `singleColumn W a` has a total complex. -/
lemma hasTotal_singleColumn (W : CochainComplex A ℤ) (a : ℤ) :
    (singleColumn W a).HasTotal (ComplexShape.up ℤ) :=
  HomologicalComplex₂.hasTotal_of_finite _ _ (finite_not_isZero_singleColumn W a)

/-- The projection of a double complex onto its column `a`, if the column `a - 1` is zero. -/
noncomputable def bottomProj
    (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a : ℤ)
    (hZ : IsZero (Z.X (a - 1))) : Z ⟶ singleColumn (Z.X a) a :=
  HomologicalComplex.mkHomToSingle (𝟙 (Z.X a)) (fun i hi ↦ by
    obtain rfl : i = a - 1 := by
      have hi' : i + 1 = a := hi
      lia
    rw [Category.comp_id]
    exact hZ.eq_of_src _ _)

/-- A morphism of short exact sequences of complexes which is a quasi-isomorphism on the outer
terms is a quasi-isomorphism on the middle terms. -/
lemma quasiIso_τ₂ {S₁ S₂ : ShortComplex (CochainComplex A ℤ)} (φ : S₁ ⟶ S₂)
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) [QuasiIso φ.τ₁] [QuasiIso φ.τ₃] :
    QuasiIso φ.τ₂ := by
  let _i := HasDerivedCategory.standard A
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact Pretriangulated.isIso₂_of_isIso₁₃ (DerivedCategory.triangleOfSES.map h₁ h₂ φ)
    (DerivedCategory.triangleOfSES_distinguished h₁)
    (DerivedCategory.triangleOfSES_distinguished h₂)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso (φ := φ.τ₁)).2 inferInstance)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso (φ := φ.τ₃)).2 inferInstance)

/-- The inclusion of the summand `Z^{p,q}` into the total complex, for two equal second degrees. -/
lemma ιTotal_congr₂ (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [Z.HasTotal (ComplexShape.up ℤ)] (p q q' n : ℤ) (h : q = q')
    (hq : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) :
    Z.ιTotal (ComplexShape.up ℤ) p q n hq =
      ((Z.X p).XIsoOfEq h).hom ≫ Z.ιTotal (ComplexShape.up ℤ) p q' n (by subst h; exact hq) := by
  subst h
  simp

/-- If `Z^{p,q} = 0` for `q < 0` and for `p < a`, then the total complex is zero in degrees less
than `a`. -/
lemma isZero_total_X
    (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a : ℤ)
    (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q)) (hp : ∀ p, p < a → IsZero (Z.X p))
    [Z.HasTotal (ComplexShape.up ℤ)] (n : ℤ) (hn : n < a) :
    IsZero ((Z.total (ComplexShape.up ℤ)).X n) := by
  refine isZero_cofan_pt _ (Z.toGradedObject.isColimitCofanMapObj _ n) (fun i ↦ ?_)
  obtain ⟨⟨p, q⟩, hpq⟩ := i
  have hpq' : p + q = n := hpq
  by_cases h : a ≤ p
  · exact hq p q (by lia)
  · exact Functor.map_isZero (HomologicalComplex.eval A (ComplexShape.up ℤ) q) (hp p (by lia))

/-- A complex which vanishes in degree `n` has no homology there. -/
lemma isZero_homology_of_isZero_X {K : CochainComplex A ℤ} (n : ℤ) (h : IsZero (K.X n)) :
    IsZero (K.homology n) :=
  IsZero.of_epi (homologyπ K n) (IsZero.of_mono (iCycles K n) h)

/-- A morphism between zero objects is an isomorphism. -/
lemma isIso_of_isZero {X Y : A} (g : X ⟶ Y) (hX : IsZero X) (hY : IsZero Y) : IsIso g :=
  ⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩

section SingleColumn

variable (W : CochainComplex A ℤ) (a : ℤ) [(singleColumn W a).HasTotal (ComplexShape.up ℤ)]

/-- The projection of `Tot(singleColumn W a)^n` onto `W^{n-a}`. -/
noncomputable def totalSingleColumnDesc (n : ℤ) :
    ((singleColumn W a).total (ComplexShape.up ℤ)).X n ⟶
      ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-a)).obj W).X n :=
  (singleColumn W a).totalDesc (fun p q h ↦
    if hp : p = a then
      eqToHom (by
        have h' : p + q = n := h
        subst hp
        rw [show q = n + -p from by lia]) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a W).hom.f (n + -a)
    else (isZero_singleColumn_X_X W a p hp q).to_ _)

/-- The projection `totalSingleColumnDesc` is the identity on the summand `W^{n-a}`. -/
@[reassoc]
lemma ι_totalSingleColumnDesc (n : ℤ) :
    (singleColumn W a).ιTotal (ComplexShape.up ℤ) a (n + -a) n (by dsimp; lia) ≫
        totalSingleColumnDesc W a n =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a W).hom.f (n + -a) := by
  rw [totalSingleColumnDesc, HomologicalComplex₂.ι_totalDesc]
  simp

/-- The morphism from `W⟦-a⟧` to the total complex of `singleColumn W a` given by the inclusions
of the summands `W^{n-a}`. -/
noncomputable def totalSingleColumnUnit :
    (CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-a)).obj W ⟶
      (singleColumn W a).total (ComplexShape.up ℤ) where
  f n := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a W).inv.f (n + -a) ≫
    (singleColumn W a).ιTotal (ComplexShape.up ℤ) a (n + -a) n (by dsimp; lia)
  comm' n n' h := by
    obtain rfl : n + 1 = n' := h
    have hd1 : (singleColumn W a).d a (a + 1) = 0 :=
      HomologicalComplex.single_obj_d _ _ _ _ _
    have he : n + -a + 1 = n + 1 + -a := by lia
    dsimp
    rw [Category.assoc, HomologicalComplex₂.ιTotal_d_up_ℤ _ a (n + -a) n (by lia), hd1]
    simp only [HomologicalComplex.zero_f, zero_comp, zero_add, Int.negOnePow_neg, Units.smul_def,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    rw [ιTotal_congr₂ (singleColumn W a) a (n + -a + 1) (n + 1 + -a) (n + 1) he (by dsimp; lia)]
    congr 1
    rw [reassoc_of% (HomologicalComplex.d_comp_XIsoOfEq_hom ((singleColumn W a).X a) he (n + -a)),
      reassoc_of% (HomologicalComplex.Hom.comm
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a W).inv (n + -a) (n + 1 + -a))]

/-- The morphism `totalSingleColumnUnit` is an isomorphism in every degree. -/
lemma isIso_totalSingleColumnUnit_f (n : ℤ) :
    IsIso ((totalSingleColumnUnit W a).f n) := by
  refine ⟨totalSingleColumnDesc W a n, ?_, ?_⟩
  · dsimp [totalSingleColumnUnit]
    rw [Category.assoc, ι_totalSingleColumnDesc]
    simp
  · refine HomologicalComplex₂.total.hom_ext (ComplexShape.up ℤ) (fun p q h ↦ ?_)
    by_cases hp : p = a
    · have h' : p + q = n := h
      subst hp
      obtain rfl : q = n + -p := by lia
      rw [Category.comp_id, ← Category.assoc, ι_totalSingleColumnDesc]
      dsimp [totalSingleColumnUnit]
      simp
    · exact (isZero_singleColumn_X_X W a p hp q).eq_of_src _ _

/-- The morphism `totalSingleColumnUnit` is an isomorphism. -/
lemma isIso_totalSingleColumnUnit : IsIso (totalSingleColumnUnit W a) := by
  have := isIso_totalSingleColumnUnit_f W a
  exact HomologicalComplex.Hom.isIso_of_components _

end SingleColumn

/-- The isomorphism `totalSingleColumnUnit` is natural in `W`. -/
lemma totalSingleColumnUnit_naturality {W W' : CochainComplex A ℤ} (g : W ⟶ W') (a : ℤ)
    [(singleColumn W a).HasTotal (ComplexShape.up ℤ)]
    [(singleColumn W' a).HasTotal (ComplexShape.up ℤ)] :
    (CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-a)).map g ≫ totalSingleColumnUnit W' a =
      totalSingleColumnUnit W a ≫
        HomologicalComplex₂.total.map ((HomologicalComplex.single (CochainComplex A ℤ)
          (ComplexShape.up ℤ) a).map g) (ComplexShape.up ℤ) := by
  ext n
  have hio : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a W).inv.f (n + -a) ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a W).hom.f (n + -a) = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  dsimp [totalSingleColumnUnit]
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map]
  simp only [HomologicalComplex.single_map_f_self, HomologicalComplex.comp_f, Category.assoc,
    reassoc_of% hio]

/-- A quasi-isomorphism `W ⟶ W'` induces a quasi-isomorphism of the total complexes of
`singleColumn W a` and `singleColumn W' a`. -/
lemma quasiIso_total_map_singleColumn {W W' : CochainComplex A ℤ} (g : W ⟶ W') (a : ℤ)
    [(singleColumn W a).HasTotal (ComplexShape.up ℤ)]
    [(singleColumn W' a).HasTotal (ComplexShape.up ℤ)] [QuasiIso g] :
    QuasiIso (HomologicalComplex₂.total.map ((HomologicalComplex.single (CochainComplex A ℤ)
      (ComplexShape.up ℤ) a).map g) (ComplexShape.up ℤ)) := by
  have h₁ := isIso_totalSingleColumnUnit W a
  have h₂ := isIso_totalSingleColumnUnit W' a
  have key : HomologicalComplex₂.total.map ((HomologicalComplex.single (CochainComplex A ℤ)
      (ComplexShape.up ℤ) a).map g) (ComplexShape.up ℤ) =
        inv (totalSingleColumnUnit W a) ≫
          ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-a)).map g ≫
            totalSingleColumnUnit W' a) := by
    rw [totalSingleColumnUnit_naturality, IsIso.inv_hom_id_assoc]
  rw [key]
  infer_instance

/-- The kernel of a morphism to a zero object is an isomorphism. -/
lemma isIso_of_isLimit_kernelFork_of_isZero {C : Type*} [Category C] [Abelian C]
    {X Y K : C} {i : K ⟶ X} {g : X ⟶ Y} (w : i ≫ g = 0)
    (h : IsLimit (KernelFork.ofι i w)) (hY : IsZero Y) : IsIso i := by
  have hm : Mono i := mono_of_isLimit_fork h
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' h (𝟙 X) (hY.eq_of_tgt _ _)
  have : IsSplitEpi i := ⟨⟨⟨l, hl⟩⟩⟩
  exact isIso_of_mono_of_epi i

section BottomTrunc

variable (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a : ℤ)
  (hZ : IsZero (Z.X (a - 1)))

/-- In first degree `a` the projection `bottomProj` is the canonical isomorphism. -/
lemma bottomProj_f_self : (bottomProj Z a hZ).f a =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a (Z.X a)).inv := by
  rw [bottomProj, HomologicalComplex.mkHomToSingle_f, Category.id_comp]

/-- In first degrees other than `a` the projection `bottomProj` is zero. -/
lemma bottomProj_f_of_ne (p : ℤ) (hp : p ≠ a) : (bottomProj Z a hZ).f p = 0 :=
  (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (Z.X a) p hp).eq_of_tgt _ _

/-- The kernel of `bottomProj` agrees with `Z` in first degrees other than `a`. -/
lemma isIso_kernel_ι_bottomProj_f (p : ℤ) (hp : p ≠ a) :
    IsIso ((kernel.ι (bottomProj Z a hZ)).f p) :=
  isIso_of_isLimit_kernelFork_of_isZero _
    (isLimitForkMapOfIsLimit' (HomologicalComplex.eval (CochainComplex A ℤ) (ComplexShape.up ℤ) p)
      (kernel.condition (bottomProj Z a hZ)) (kernelIsKernel (bottomProj Z a hZ)))
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (Z.X a) p hp)

/-- The kernel of `bottomProj` is zero in first degree `a`. -/
lemma isZero_kernel_bottomProj_X_self : IsZero ((kernel (bottomProj Z a hZ)).X a) := by
  have h0 : (kernel.ι (bottomProj Z a hZ)).f a = 0 := by
    have hiso : IsIso ((bottomProj Z a hZ).f a) := by rw [bottomProj_f_self]; infer_instance
    refine zero_of_comp_mono ((bottomProj Z a hZ).f a) ?_
    rw [← HomologicalComplex.comp_f, kernel.condition, HomologicalComplex.zero_f]
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rwa [← cancel_mono ((kernel.ι (bottomProj Z a hZ)).f a), Category.id_comp, zero_comp]

/-- If a column of `Z` is zero, then so is the column of the kernel of `bottomProj`. -/
lemma isZero_kernel_bottomProj_X (p : ℤ) (h : IsZero (Z.X p)) :
    IsZero ((kernel (bottomProj Z a hZ)).X p) :=
  IsZero.of_mono ((kernel.ι (bottomProj Z a hZ)).f p) h

/-- If a term of `Z` is zero, then so is the term of the kernel of `bottomProj`. -/
lemma isZero_kernel_bottomProj_X_X (p q : ℤ) (h : IsZero ((Z.X p).X q)) :
    IsZero (((kernel (bottomProj Z a hZ)).X p).X q) :=
  IsZero.of_mono (((kernel.ι (bottomProj Z a hZ)).f p).f q) h

/-- If `Z` vanishes in negative second degrees and in first degrees less than `a`, then the kernel
of `bottomProj` has a total complex. -/
lemma hasTotal_kernel_bottomProj (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q))
    (hp : ∀ p, p < a → IsZero (Z.X p)) :
    (kernel (bottomProj Z a hZ)).HasTotal (ComplexShape.up ℤ) :=
  hasTotal_of_bounded _ (a + 1)
    (fun p q hq' ↦ isZero_kernel_bottomProj_X_X Z a hZ p q (hq p q hq'))
    (fun p hp' ↦ by
      by_cases h : p = a
      · rw [h]
        exact isZero_kernel_bottomProj_X_self Z a hZ
      · exact isZero_kernel_bottomProj_X Z a hZ p (hp p (by lia)))

end BottomTrunc

section BottomTotal

variable (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a : ℤ)
  (hZ : IsZero (Z.X (a - 1))) [Z.HasTotal (ComplexShape.up ℤ)]
  [(kernel (bottomProj Z a hZ)).HasTotal (ComplexShape.up ℤ)]
  [(singleColumn (Z.X a) a).HasTotal (ComplexShape.up ℤ)]

/-- The sequence `0 → Tot(ker) → Tot(Z) → Tot(Z^{a,•}) → 0` of total complexes, where `ker` is the
kernel of the projection of `Z` onto its column `a`. -/
noncomputable def totalBottomSES : ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk
    (HomologicalComplex₂.total.map (kernel.ι (bottomProj Z a hZ)) (ComplexShape.up ℤ))
    (HomologicalComplex₂.total.map (bottomProj Z a hZ) (ComplexShape.up ℤ))
    (by rw [← HomologicalComplex₂.total.map_comp, kernel.condition,
      HomologicalComplex₂.total.map_zero])

omit [Z.HasTotal (ComplexShape.up ℤ)] [(kernel (bottomProj Z a hZ)).HasTotal (ComplexShape.up ℤ)]
  [(singleColumn (Z.X a) a).HasTotal (ComplexShape.up ℤ)] in
/-- The kernel of `bottomProj` agrees with `Z` in bidegrees `(p, q)` with `p ≠ a`. -/
lemma isIso_kernel_ι_bottomProj_f_f (p : ℤ) (hp : p ≠ a) (q : ℤ) :
    IsIso (((kernel.ι (bottomProj Z a hZ)).f p).f q) :=
  have _ := isIso_kernel_ι_bottomProj_f Z a hZ p hp
  inferInstance

/-- The retraction of `Tot(ker)^n ⟶ Tot(Z)^n`: it is zero on the summand of first degree `a`. -/
noncomputable def totalBottomRetraction (n : ℤ) :
    (Z.total (ComplexShape.up ℤ)).X n ⟶
      ((kernel (bottomProj Z a hZ)).total (ComplexShape.up ℤ)).X n :=
  Z.totalDesc (fun p q h ↦
    if hp : p = a then 0
    else
      have _ := isIso_kernel_ι_bottomProj_f_f Z a hZ p hp q
      inv (((kernel.ι (bottomProj Z a hZ)).f p).f q) ≫
        (kernel (bottomProj Z a hZ)).ιTotal (ComplexShape.up ℤ) p q n h)

omit [(singleColumn (Z.X a) a).HasTotal (ComplexShape.up ℤ)] in
/-- On the summand `Z^{p,q}` with `p ≠ a` the retraction is the inverse of the inclusion of the
kernel. -/
@[reassoc]
lemma ι_totalBottomRetraction_of_ne (n p q : ℤ) (hp : p ≠ a)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n)
    [IsIso (((kernel.ι (bottomProj Z a hZ)).f p).f q)] :
    Z.ιTotal (ComplexShape.up ℤ) p q n h ≫ totalBottomRetraction Z a hZ n =
      inv (((kernel.ι (bottomProj Z a hZ)).f p).f q) ≫
        (kernel (bottomProj Z a hZ)).ιTotal (ComplexShape.up ℤ) p q n h := by
  rw [totalBottomRetraction, HomologicalComplex₂.ι_totalDesc, dite_eq_right hp]

omit [(singleColumn (Z.X a) a).HasTotal (ComplexShape.up ℤ)] in
/-- On the summand `Z^{a,q}` the retraction is zero. -/
@[reassoc]
lemma ι_totalBottomRetraction_self (n q : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, q) = n) :
    Z.ιTotal (ComplexShape.up ℤ) a q n h ≫ totalBottomRetraction Z a hZ n = 0 := by
  rw [totalBottomRetraction, HomologicalComplex₂.ι_totalDesc, dite_eq_left rfl]

/-- The projections of `Tot(Z)^n` onto `Tot(ker)^n` and `Z^{a,n-a}` add up to the identity. -/
lemma totalBottom_id (n : ℤ) :
    totalBottomRetraction Z a hZ n ≫
        (HomologicalComplex₂.total.map (kernel.ι (bottomProj Z a hZ)) (ComplexShape.up ℤ)).f n +
      (HomologicalComplex₂.total.map (bottomProj Z a hZ) (ComplexShape.up ℤ)).f n ≫
        (totalSingleColumnDesc (Z.X a) a n ≫
          Z.ιTotal (ComplexShape.up ℤ) a (n + -a) n (by dsimp; lia)) =
      𝟙 ((Z.total (ComplexShape.up ℤ)).X n) := by
  refine HomologicalComplex₂.total.hom_ext (ComplexShape.up ℤ) (fun p q h ↦ ?_)
  rw [Category.comp_id, Preadditive.comp_add]
  by_cases hp : p = a
  · subst hp
    have h' : p + q = n := h
    obtain rfl : q = n + -p := by lia
    simp only [ι_totalBottomRetraction_self_assoc Z p hZ n (n + -p) h, zero_comp, zero_add,
      HomologicalComplex₂.ιTotal_map_assoc, bottomProj_f_self, ι_totalSingleColumnDesc_assoc]
    rw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
      HomologicalComplex.id_f, Category.id_comp]
  · have _ := isIso_kernel_ι_bottomProj_f_f Z a hZ p hp q
    simp only [HomologicalComplex₂.ιTotal_map_assoc, bottomProj_f_of_ne Z a hZ p hp,
      HomologicalComplex.zero_f, zero_comp, add_zero,
      ι_totalBottomRetraction_of_ne_assoc Z a hZ n p q hp h, HomologicalComplex₂.ιTotal_map,
      IsIso.inv_hom_id_assoc]

/-- The sequence `totalBottomSES` splits in every degree. -/
noncomputable def totalBottomSplitting (n : ℤ) :
    ((totalBottomSES Z a hZ).map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).Splitting where
  r := totalBottomRetraction Z a hZ n
  s := totalSingleColumnDesc (Z.X a) a n ≫
    Z.ιTotal (ComplexShape.up ℤ) a (n + -a) n (by dsimp; lia)
  f_r := by
    dsimp only [totalBottomSES, ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_f,
      HomologicalComplex.eval_obj, HomologicalComplex.eval_map]
    refine HomologicalComplex₂.total.hom_ext (ComplexShape.up ℤ) (fun p q h ↦ ?_)
    by_cases hp : p = a
    · refine (?_ : IsZero (((kernel (bottomProj Z a hZ)).X p).X q)).eq_of_src _ _
      rw [hp]
      exact Functor.map_isZero (HomologicalComplex.eval A (ComplexShape.up ℤ) q)
        (isZero_kernel_bottomProj_X_self Z a hZ)
    · have _ := isIso_kernel_ι_bottomProj_f_f Z a hZ p hp q
      simp only [Category.comp_id, HomologicalComplex₂.ιTotal_map_assoc,
        ι_totalBottomRetraction_of_ne Z a hZ n p q hp h, IsIso.hom_inv_id_assoc]
  s_g := by
    dsimp only [totalBottomSES, ShortComplex.map_X₃, ShortComplex.map_g,
      HomologicalComplex.eval_obj, HomologicalComplex.eval_map]
    refine HomologicalComplex₂.total.hom_ext (ComplexShape.up ℤ) (fun p q h ↦ ?_)
    by_cases hp : p = a
    · subst hp
      have h' : p + q = n := h
      obtain rfl : q = n + -p := by lia
      simp only [Category.assoc, Category.comp_id, ι_totalSingleColumnDesc_assoc,
        HomologicalComplex₂.ιTotal_map, bottomProj_f_self]
      rw [← Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id,
        HomologicalComplex.id_f, Category.id_comp]
    · exact (isZero_singleColumn_X_X (Z.X a) a p hp q).eq_of_src _ _
  id := totalBottom_id Z a hZ n

/-- The sequence `totalBottomSES` is short exact. -/
lemma totalBottomSES_shortExact : (totalBottomSES Z a hZ).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun n ↦ (totalBottomSplitting Z a hZ n).shortExact)

end BottomTotal

section BottomMap

/-- The projection `bottomProj` is natural in the double complex. -/
lemma bottomProj_naturality
    {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (f : Z ⟶ Z') (a : ℤ)
    (hZ : IsZero (Z.X (a - 1))) (hZ' : IsZero (Z'.X (a - 1))) :
    bottomProj Z a hZ ≫
        (HomologicalComplex.single (CochainComplex A ℤ) (ComplexShape.up ℤ) a).map (f.f a) =
      f ≫ bottomProj Z' a hZ' :=
  HomologicalComplex.to_single_hom_ext (by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, bottomProj_f_self,
      HomologicalComplex.single_map_f_self, bottomProj_f_self, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp])

/-- The morphism of the kernels of `bottomProj` induced by a morphism of double complexes. It is
an abbreviation, so that the lemmas on `kernel.map` apply. -/
noncomputable abbrev bottomTruncMap
    {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (f : Z ⟶ Z') (a : ℤ)
    (hZ : IsZero (Z.X (a - 1))) (hZ' : IsZero (Z'.X (a - 1))) :
    kernel (bottomProj Z a hZ) ⟶ kernel (bottomProj Z' a hZ') :=
  kernel.map _ _ f _ (bottomProj_naturality f a hZ hZ')

/-- If `f` is a quasi-isomorphism on every column, then so is `bottomTruncMap f`. -/
lemma quasiIso_bottomTruncMap_f
    {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (f : Z ⟶ Z') (a : ℤ)
    (hZ : IsZero (Z.X (a - 1))) (hZ' : IsZero (Z'.X (a - 1))) (hf : ∀ p, QuasiIso (f.f p))
    (p : ℤ) :
    QuasiIso ((bottomTruncMap f a hZ hZ').f p) := by
  by_cases hp : p = a
  · have hz : IsZero ((kernel (bottomProj Z a hZ)).X p) := by
      rw [hp]; exact isZero_kernel_bottomProj_X_self Z a hZ
    have hz' : IsZero ((kernel (bottomProj Z' a hZ')).X p) := by
      rw [hp]; exact isZero_kernel_bottomProj_X_self Z' a hZ'
    have := hz.isIso hz' ((bottomTruncMap f a hZ hZ').f p)
    infer_instance
  · have h₁ := isIso_kernel_ι_bottomProj_f Z a hZ p hp
    have h₂ := isIso_kernel_ι_bottomProj_f Z' a hZ' p hp
    have hcomp : (bottomTruncMap f a hZ hZ').f p ≫ (kernel.ι (bottomProj Z' a hZ')).f p =
        (kernel.ι (bottomProj Z a hZ)).f p ≫ f.f p := by
      rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, kernel.lift_ι]
    have key : (bottomTruncMap f a hZ hZ').f p =
        (kernel.ι (bottomProj Z a hZ)).f p ≫
          f.f p ≫ inv ((kernel.ι (bottomProj Z' a hZ')).f p) := by
      rw [← Category.assoc, ← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [key]
    have := hf p
    infer_instance

/-- If `Z` vanishes in negative second degrees, then so does the kernel of `bottomProj`. -/
lemma isZero_bottomTrunc_X_X
    {Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (a : ℤ)
    (hZ : IsZero (Z.X (a - 1))) (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q)) (p q : ℤ)
    (hq0 : q < 0) : IsZero (((kernel (bottomProj Z a hZ)).X p).X q) :=
  isZero_kernel_bottomProj_X_X Z a hZ p q (hq p q hq0)

/-- If `Z` vanishes in first degrees less than `a`, then the kernel of `bottomProj` vanishes in
first degrees less than `a + 1`. -/
lemma isZero_bottomTrunc_X
    {Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (a : ℤ)
    (hZ : IsZero (Z.X (a - 1))) (hp : ∀ p, p < a → IsZero (Z.X p)) (p : ℤ) (hpa : p < a + 1) :
    IsZero ((kernel (bottomProj Z a hZ)).X p) := by
  by_cases h : p = a
  · rw [h]; exact isZero_kernel_bottomProj_X_self Z a hZ
  · exact isZero_kernel_bottomProj_X Z a hZ p (hp p (by lia))

variable {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (f : Z ⟶ Z')
  (a : ℤ) (hZ : IsZero (Z.X (a - 1))) (hZ' : IsZero (Z'.X (a - 1)))
  [Z.HasTotal (ComplexShape.up ℤ)] [Z'.HasTotal (ComplexShape.up ℤ)]
  [(kernel (bottomProj Z a hZ)).HasTotal (ComplexShape.up ℤ)]
  [(kernel (bottomProj Z' a hZ')).HasTotal (ComplexShape.up ℤ)]
  [(singleColumn (Z.X a) a).HasTotal (ComplexShape.up ℤ)]
  [(singleColumn (Z'.X a) a).HasTotal (ComplexShape.up ℤ)]

/-- The morphism of the sequences `totalBottomSES` induced by a morphism of double complexes. -/
noncomputable def totalBottomSESMap :
    totalBottomSES Z a hZ ⟶ totalBottomSES Z' a hZ' where
  τ₁ := HomologicalComplex₂.total.map (bottomTruncMap f a hZ hZ') (ComplexShape.up ℤ)
  τ₂ := HomologicalComplex₂.total.map f (ComplexShape.up ℤ)
  τ₃ := HomologicalComplex₂.total.map
    ((HomologicalComplex.single (CochainComplex A ℤ) (ComplexShape.up ℤ) a).map (f.f a))
    (ComplexShape.up ℤ)
  comm₁₂ := by
    change HomologicalComplex₂.total.map (bottomTruncMap f a hZ hZ') (ComplexShape.up ℤ) ≫
        HomologicalComplex₂.total.map (kernel.ι (bottomProj Z' a hZ')) (ComplexShape.up ℤ) =
      HomologicalComplex₂.total.map (kernel.ι (bottomProj Z a hZ)) (ComplexShape.up ℤ) ≫
        HomologicalComplex₂.total.map f (ComplexShape.up ℤ)
    rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp,
      kernel.lift_ι]
  comm₂₃ := by
    change HomologicalComplex₂.total.map f (ComplexShape.up ℤ) ≫
        HomologicalComplex₂.total.map (bottomProj Z' a hZ') (ComplexShape.up ℤ) =
      HomologicalComplex₂.total.map (bottomProj Z a hZ) (ComplexShape.up ℤ) ≫
        HomologicalComplex₂.total.map ((HomologicalComplex.single (CochainComplex A ℤ)
          (ComplexShape.up ℤ) a).map (f.f a)) (ComplexShape.up ℤ)
    rw [← HomologicalComplex₂.total.map_comp, ← HomologicalComplex₂.total.map_comp,
      bottomProj_naturality]

/-- The first component of `totalBottomSESMap`. -/
lemma totalBottomSESMap_τ₁ : (totalBottomSESMap f a hZ hZ').τ₁ =
    HomologicalComplex₂.total.map (bottomTruncMap f a hZ hZ') (ComplexShape.up ℤ) := rfl

/-- The second component of `totalBottomSESMap`. -/
lemma totalBottomSESMap_τ₂ : (totalBottomSESMap f a hZ hZ').τ₂ =
    HomologicalComplex₂.total.map f (ComplexShape.up ℤ) := rfl

/-- The third component of `totalBottomSESMap`. -/
lemma totalBottomSESMap_τ₃ : (totalBottomSESMap f a hZ hZ').τ₃ =
    HomologicalComplex₂.total.map ((HomologicalComplex.single (CochainComplex A ℤ)
      (ComplexShape.up ℤ) a).map (f.f a)) (ComplexShape.up ℤ) := rfl

/-- If `f` is a quasi-isomorphism on the column `a` and the morphism of the kernels of `bottomProj`
is injective on `H^n`, then `Tot(f)` is injective on `H^n`. -/
private lemma mono_homologyMap_total_map_of_bottomTruncMap [QuasiIso (f.f a)] (n : ℤ)
    (h : Mono (homologyMap
      (HomologicalComplex₂.total.map (bottomTruncMap f a hZ hZ') (ComplexShape.up ℤ)) n)) :
    Mono (homologyMap (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) n) := by
  have : QuasiIso (totalBottomSESMap f a hZ hZ').τ₃ := quasiIso_total_map_singleColumn (f.f a) a
  have hrel : (ComplexShape.up ℤ).Rel (n - 1) n := by simp
  have hSE₁ := totalBottomSES_shortExact Z a hZ
  have hSE₂ := totalBottomSES_shortExact Z' a hZ'
  exact Abelian.mono_of_epi_of_mono_of_mono
    ((ComposableArrows.δ₀Functor ⋙ ComposableArrows.δ₀Functor).map
      (HomologySequence.mapComposableArrows₅ (totalBottomSESMap f a hZ hZ') hSE₁ hSE₂
        (n - 1) n hrel))
    (HomologySequence.composableArrows₅_exact hSE₁ (n - 1) n hrel).δ₀.δ₀
    (HomologySequence.composableArrows₅_exact hSE₂ (n - 1) n hrel).δ₀.δ₀
    (inferInstanceAs (Epi (homologyMap (totalBottomSESMap f a hZ hZ').τ₃ (n - 1)))) h
    (inferInstanceAs (Mono (homologyMap (totalBottomSESMap f a hZ hZ').τ₃ n)))

/-- If `f` is a quasi-isomorphism on the column `a` and the morphism of the kernels of `bottomProj`
is surjective on `H^n` and injective on `H^{n+1}`, then `Tot(f)` is surjective on `H^n`. -/
private lemma epi_homologyMap_total_map_of_bottomTruncMap [QuasiIso (f.f a)] (n : ℤ)
    (h : Epi (homologyMap
      (HomologicalComplex₂.total.map (bottomTruncMap f a hZ hZ') (ComplexShape.up ℤ)) n))
    (h' : Mono (homologyMap
      (HomologicalComplex₂.total.map (bottomTruncMap f a hZ hZ') (ComplexShape.up ℤ)) (n + 1))) :
    Epi (homologyMap (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) n) := by
  have : QuasiIso (totalBottomSESMap f a hZ hZ').τ₃ := quasiIso_total_map_singleColumn (f.f a) a
  have hrel : (ComplexShape.up ℤ).Rel n (n + 1) := by simp
  have hSE₁ := totalBottomSES_shortExact Z a hZ
  have hSE₂ := totalBottomSES_shortExact Z' a hZ'
  exact Abelian.epi_of_epi_of_epi_of_mono
    ((ComposableArrows.δlastFunctor ⋙ ComposableArrows.δlastFunctor).map
      (HomologySequence.mapComposableArrows₅ (totalBottomSESMap f a hZ hZ') hSE₁ hSE₂
        n (n + 1) hrel))
    (HomologySequence.composableArrows₅_exact hSE₁ n (n + 1) hrel).δlast.δlast
    (HomologySequence.composableArrows₅_exact hSE₂ n (n + 1) hrel).δlast.δlast h
    (inferInstanceAs (Epi (homologyMap (totalBottomSESMap f a hZ hZ').τ₃ n))) h'

end BottomMap

section BottomInduction

/-- In degrees less than `a` the cohomology of the total complexes is zero, so `Tot(f)` induces
isomorphisms on it. -/
lemma isIso_homologyMap_total_map_of_lt
    {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (f : Z ⟶ Z')
    (a n : ℤ) (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q)) (hp : ∀ p, p < a → IsZero (Z.X p))
    (hq' : ∀ p q, q < 0 → IsZero ((Z'.X p).X q)) (hp' : ∀ p, p < a → IsZero (Z'.X p))
    [Z.HasTotal (ComplexShape.up ℤ)] [Z'.HasTotal (ComplexShape.up ℤ)] (hn : n < a) :
    IsIso (HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) n) :=
  (ExactAt.of_isZero (isZero_total_X Z a hq hp n hn)).isZero_homology.isIso
    (ExactAt.of_isZero (isZero_total_X Z' a hq' hp' n hn)).isZero_homology _

/-- The statement of `mono_homologyMap_total_map`, for `n - a < k`. -/
lemma mono_homologyMap_total_map_aux (k : ℕ) :
    ∀ {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (f : Z ⟶ Z')
      (a n : ℤ), (∀ p q, q < 0 → IsZero ((Z.X p).X q)) → (∀ p, p < a → IsZero (Z.X p)) →
      (∀ p q, q < 0 → IsZero ((Z'.X p).X q)) → (∀ p, p < a → IsZero (Z'.X p)) →
      ∀ [Z.HasTotal (ComplexShape.up ℤ)] [Z'.HasTotal (ComplexShape.up ℤ)],
      (∀ p, QuasiIso (f.f p)) → (n - a + 1).toNat ≤ k →
        Mono (HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) n) := by
  induction k with
  | zero =>
    intro Z Z' f a n hq hp hq' hp' _ _ _ hk
    have := isIso_homologyMap_total_map_of_lt f a n hq hp hq' hp' (by lia)
    infer_instance
  | succ k ih =>
    intro Z Z' f a n hq hp hq' hp' _ _ hf hk
    by_cases hn : n < a
    · have := isIso_homologyMap_total_map_of_lt f a n hq hp hq' hp' hn
      infer_instance
    have hZ : IsZero (Z.X (a - 1)) := hp _ (by lia)
    have hZ' : IsZero (Z'.X (a - 1)) := hp' _ (by lia)
    have := hasTotal_kernel_bottomProj Z a hZ hq hp
    have := hasTotal_kernel_bottomProj Z' a hZ' hq' hp'
    have := hasTotal_singleColumn (Z.X a) a
    have := hasTotal_singleColumn (Z'.X a) a
    have := hf a
    exact mono_homologyMap_total_map_of_bottomTruncMap f a hZ hZ' n
      (ih (bottomTruncMap f a hZ hZ') (a + 1) n (isZero_bottomTrunc_X_X a hZ hq)
      (isZero_bottomTrunc_X a hZ hp) (isZero_bottomTrunc_X_X a hZ' hq')
      (isZero_bottomTrunc_X a hZ' hp') (quasiIso_bottomTruncMap_f f a hZ hZ' hf) (by lia))

/-- If `f` is a quasi-isomorphism on every column, then `Tot(f)` is injective on cohomology. -/
lemma mono_homologyMap_total_map
    {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (f : Z ⟶ Z')
    (a n : ℤ) (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q)) (hp : ∀ p, p < a → IsZero (Z.X p))
    (hq' : ∀ p q, q < 0 → IsZero ((Z'.X p).X q)) (hp' : ∀ p, p < a → IsZero (Z'.X p))
    [Z.HasTotal (ComplexShape.up ℤ)] [Z'.HasTotal (ComplexShape.up ℤ)]
    (hf : ∀ p, QuasiIso (f.f p)) :
    Mono (HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) n) :=
  mono_homologyMap_total_map_aux (n - a + 1).toNat f a n hq hp hq' hp' hf le_rfl

/-- The statement of `epi_homologyMap_total_map`, for `n - a < k`. -/
lemma epi_homologyMap_total_map_aux (k : ℕ) :
    ∀ {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (f : Z ⟶ Z')
      (a n : ℤ), (∀ p q, q < 0 → IsZero ((Z.X p).X q)) → (∀ p, p < a → IsZero (Z.X p)) →
      (∀ p q, q < 0 → IsZero ((Z'.X p).X q)) → (∀ p, p < a → IsZero (Z'.X p)) →
      ∀ [Z.HasTotal (ComplexShape.up ℤ)] [Z'.HasTotal (ComplexShape.up ℤ)],
      (∀ p, QuasiIso (f.f p)) → (n - a + 1).toNat ≤ k →
        Epi (HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) n) := by
  induction k with
  | zero =>
    intro Z Z' f a n hq hp hq' hp' _ _ _ hk
    have := isIso_homologyMap_total_map_of_lt f a n hq hp hq' hp' (by lia)
    infer_instance
  | succ k ih =>
    intro Z Z' f a n hq hp hq' hp' _ _ hf hk
    by_cases hn : n < a
    · have := isIso_homologyMap_total_map_of_lt f a n hq hp hq' hp' hn
      infer_instance
    have hZ : IsZero (Z.X (a - 1)) := hp _ (by lia)
    have hZ' : IsZero (Z'.X (a - 1)) := hp' _ (by lia)
    have := hasTotal_kernel_bottomProj Z a hZ hq hp
    have := hasTotal_kernel_bottomProj Z' a hZ' hq' hp'
    have := hasTotal_singleColumn (Z.X a) a
    have := hasTotal_singleColumn (Z'.X a) a
    have := hf a
    exact epi_homologyMap_total_map_of_bottomTruncMap f a hZ hZ' n
      (ih (bottomTruncMap f a hZ hZ') (a + 1) n (isZero_bottomTrunc_X_X a hZ hq)
      (isZero_bottomTrunc_X a hZ hp) (isZero_bottomTrunc_X_X a hZ' hq')
      (isZero_bottomTrunc_X a hZ' hp') (quasiIso_bottomTruncMap_f f a hZ hZ' hf) (by lia))
      (mono_homologyMap_total_map (bottomTruncMap f a hZ hZ') (a + 1) (n + 1)
        (isZero_bottomTrunc_X_X a hZ hq)
        (isZero_bottomTrunc_X a hZ hp) (isZero_bottomTrunc_X_X a hZ' hq')
        (isZero_bottomTrunc_X a hZ' hp') (quasiIso_bottomTruncMap_f f a hZ hZ' hf))

/-- If `f` is a quasi-isomorphism on every column, then `Tot(f)` is surjective on cohomology. -/
lemma epi_homologyMap_total_map
    {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (f : Z ⟶ Z')
    (a n : ℤ) (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q)) (hp : ∀ p, p < a → IsZero (Z.X p))
    (hq' : ∀ p q, q < 0 → IsZero ((Z'.X p).X q)) (hp' : ∀ p, p < a → IsZero (Z'.X p))
    [Z.HasTotal (ComplexShape.up ℤ)] [Z'.HasTotal (ComplexShape.up ℤ)]
    (hf : ∀ p, QuasiIso (f.f p)) :
    Epi (HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) n) :=
  epi_homologyMap_total_map_aux (n - a + 1).toNat f a n hq hp hq' hp' hf le_rfl

end BottomInduction

/-- Let `f` be a morphism of double complexes vanishing in negative second degrees and in first
degrees less than `a`. If `f` is a quasi-isomorphism on every column, then `Tot(f)` is a
quasi-isomorphism. -/
lemma quasiIso_total_map
    {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)} (f : Z ⟶ Z')
    (a : ℤ) (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q)) (hp : ∀ p, p < a → IsZero (Z.X p))
    (hq' : ∀ p q, q < 0 → IsZero ((Z'.X p).X q)) (hp' : ∀ p, p < a → IsZero (Z'.X p))
    [Z.HasTotal (ComplexShape.up ℤ)] [Z'.HasTotal (ComplexShape.up ℤ)]
    (hf : ∀ p, QuasiIso (f.f p)) :
    QuasiIso (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := mono_homologyMap_total_map f a n hq hp hq' hp' hf
  have := epi_homologyMap_total_map f a n hq hp hq' hp' hf
  exact isIso_of_mono_of_epi _

/-- The double complex whose only nonzero row is `K`, in second degree `0`. It is an abbreviation,
so that the lemmas on `HomologicalComplex.single` apply. -/
noncomputable abbrev singleRowZero (K : CochainComplex A ℤ) :
    HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K

variable (K : CochainComplex A ℤ)

/-- The double complex `singleRowZero K` vanishes in negative second degrees. -/
lemma isZero_singleRowZero_X_X (p q : ℤ) (hq : q < 0) :
    IsZero (((singleRowZero K).X p).X q) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (K.X p) q (by lia)

variable [(singleRowZero K).HasTotal (ComplexShape.up ℤ)]

/-- The projection of `Tot(singleRowZero K)^n` onto `K^n`. -/
noncomputable def totalSingleRowZeroDesc (n : ℤ) :
    ((singleRowZero K).total (ComplexShape.up ℤ)).X n ⟶ K.X n :=
  (singleRowZero K).totalDesc (fun p q h ↦
    if hq : q = 0 then
      eqToHom (by subst hq; have h' : p + 0 = n := h; rw [show p = n by lia]; rfl) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (K.X n)).hom
    else (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (K.X p) q hq).to_ _)

/-- The projection `totalSingleRowZeroDesc` is the identity on the summand `K^n`. -/
lemma ι_totalSingleRowZeroDesc (n : ℤ) :
    (singleRowZero K).ιTotal (ComplexShape.up ℤ) n 0 n (by simp) ≫
        totalSingleRowZeroDesc K n =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (K.X n)).hom := by
  rw [totalSingleRowZeroDesc, HomologicalComplex₂.ι_totalDesc]
  simp

/-- The morphism from `K` to the total complex of `singleRowZero K` given by the inclusions of the
summands `K^n`. -/
noncomputable def totalSingleRowZeroUnit :
    K ⟶ (singleRowZero K).total (ComplexShape.up ℤ) where
  f n := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (K.X n)).inv ≫
    (singleRowZero K).ιTotal (ComplexShape.up ℤ) n 0 n (by simp)
  comm' n n' h := by
    obtain rfl : n + 1 = n' := h
    have h2 : ((singleRowZero K).X n).d 0 (0 + 1) = 0 :=
      HomologicalComplex.single_obj_d _ _ _ _ _
    have h1 : ((singleRowZero K).d n (n + 1)).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (K.X n)).hom ≫
          K.d n (n + 1) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (K.X (n + 1))).inv :=
      HomologicalComplex.single_map_f_self _ _ _
    rw [Category.assoc, HomologicalComplex₂.ιTotal_d_up_ℤ _ n 0 n (add_zero n), h1, h2]
    simp

/-- The morphism `totalSingleRowZeroUnit` is an isomorphism in every degree. -/
lemma isIso_totalSingleRowZeroUnit_f (n : ℤ) :
    IsIso ((totalSingleRowZeroUnit K).f n) := by
  refine ⟨totalSingleRowZeroDesc K n, ?_, ?_⟩
  · dsimp [totalSingleRowZeroUnit]
    rw [Category.assoc, ι_totalSingleRowZeroDesc]
    simp
  · refine HomologicalComplex₂.total.hom_ext (ComplexShape.up ℤ) (fun p q h ↦ ?_)
    have h' : p + q = n := h
    by_cases hq : q = 0
    · subst hq
      obtain rfl : p = n := by lia
      dsimp [totalSingleRowZeroUnit]
      rw [Category.comp_id, ← Category.assoc, ι_totalSingleRowZeroDesc]
      simp
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (K.X p) q
        hq).eq_of_src _ _

/-- The morphism `totalSingleRowZeroUnit` is an isomorphism. -/
lemma isIso_totalSingleRowZeroUnit : IsIso (totalSingleRowZeroUnit K) := by
  have := isIso_totalSingleRowZeroUnit_f K
  exact HomologicalComplex.Hom.isIso_of_components _

end

end DCAG.TotalComplexQuasiIso

section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe v u

namespace HomologicalComplex₂

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The row `A^{•,0}` of a double complex. -/
@[simps, implicit_reducible]
noncomputable def rowZero
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) :
    HomologicalComplex A (ComplexShape.up ℤ) where
  X p := (DA.X p).X 0
  d p p' := (DA.d p p').f 0
  shape p p' h := by rw [DA.shape p p' h, zero_f]
  d_comp_d' p p' p'' _ _ := by rw [← comp_f, DA.d_comp_d, zero_f]

/-- For every `n` only finitely many `A^{p,q}` with `p + q = n` are nonzero. -/
@[ega "0 11.3.1"]
def DiagonalFinite
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) : Prop :=
  ∀ n : ℤ, { p : ℤ | ¬ IsZero ((DA.X p).X (n - p)) }.Finite

/-- The columns of `DA` resolve the terms of `K`: the double complex `DA` is diagonally finite and
vanishes in negative second degrees, its columns are exact in nonzero degrees, and `α^p`
identifies `K^p` with the kernel of `A^{p,0} → A^{p,1}`. -/
structure IsColumnResolution
    (K : HomologicalComplex A (ComplexShape.up ℤ))
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (α : K ⟶ rowZero DA) : Prop where
  /-- Each antidiagonal of `DA` has only finitely many nonzero objects. -/
  diagonalFinite : DiagonalFinite DA
  /-- `DA` vanishes in negative second degrees. -/
  zero_of_neg : ∀ (p q : ℤ), q < 0 → IsZero ((DA.X p).X q)
  /-- Each column of `DA` is exact in every nonzero degree. -/
  exactAt_of_ne_zero : ∀ (p q : ℤ), q ≠ 0 → (DA.X p).ExactAt q
  /-- Each `α^p` identifies `K^p` with the kernel of `d : A^{p,0} → A^{p,1}`. -/
  inducesIsoKernel : ∀ (p : ℤ), ∃ hα : α.f p ≫ (DA.X p).d 0 1 = 0,
    IsIso (kernel.lift ((DA.X p).d 0 1) (α.f p) hα)

/-- A diagonally finite double complex has a total complex. -/
@[ega "0 11.3.1" "partial"]
lemma hasTotal_of_diagonalFinite
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (h : DiagonalFinite DA) :
    DA.HasTotal (ComplexShape.up ℤ) := by
  apply HomologicalComplex₂.hasTotal_of_finite
  intro n
  refine ((h n).image (fun p ↦ (p, n - p))).subset ?_
  rintro ⟨p, q⟩ ⟨hpq, hz⟩
  have heq : n - p = q := by simp at hpq; lia
  exact ⟨p, by simpa [heq] using hz, by simp [heq]⟩

/-- A double complex whose flip is diagonally finite has a total complex. -/
@[ega "0 11.3.1" "partial"]
lemma hasTotal_of_diagonalFinite_flip
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (h : DiagonalFinite DA.flip) :
    DA.HasTotal (ComplexShape.up ℤ) :=
  (DA.flip_hasTotal_iff (ComplexShape.up ℤ)).mp (hasTotal_of_diagonalFinite DA.flip h)

open DCAG.TotalComplexQuasiIso

/-- The truncation of `Z` to first degrees at least `a` vanishes where `Z` does. -/
private lemma trunc_zero_neg
    (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a : ℤ)
    (hz : ∀ p q, q < 0 → IsZero ((Z.X p).X q)) :
    ∀ p q, q < 0 → IsZero (((Z.stupidTrunc (ComplexShape.embeddingUpIntGE a)).X p).X q) := by
  intro p q hq
  by_cases hp : ∃ i, (ComplexShape.embeddingUpIntGE a).f i = p
  · obtain ⟨i, hi⟩ := hp
    exact (hz p q hq).of_iso
      ((HomologicalComplex.eval A _ q).mapIso (Z.stupidTruncXIso _ hi))
  · exact (HomologicalComplex.eval A _ q).map_isZero
      (Z.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE a) p (by simpa using hp))

/-- The truncation of `Z` to first degrees at least `a` vanishes in first degrees less than `a`. -/
private lemma trunc_zero_lt
    (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a : ℤ) :
    ∀ p, p < a → IsZero ((Z.stupidTrunc (ComplexShape.embeddingUpIntGE a)).X p) :=
  fun p hp ↦ Z.isZero_stupidTrunc_X _ p (by
    simpa only [ComplexShape.notMem_range_embeddingUpIntGE_iff] using hp)

/-- If `f` is a quasi-isomorphism on every column, then so is its truncation. -/
private lemma trunc_map_quasiIso
    {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    (f : Z ⟶ Z') (a : ℤ) (hf : ∀ p, QuasiIso (f.f p)) :
    ∀ p, QuasiIso ((stupidTruncMap f (ComplexShape.embeddingUpIntGE a)).f p) := by
  intro p
  by_cases hp : ∃ i, (ComplexShape.embeddingUpIntGE a).f i = p
  · obtain ⟨i, hi⟩ := hp
    have := hf p
    have heq := stupidTruncMap_stupidTruncXIso_hom f (ComplexShape.embeddingUpIntGE a) hi
    have : QuasiIso ((stupidTruncMap f (ComplexShape.embeddingUpIntGE a)).f p ≫
        (Z'.stupidTruncXIso _ hi).hom) := by rw [heq]; infer_instance
    exact quasiIso_of_comp_right _ (Z'.stupidTruncXIso _ hi).hom
  · have := (Z.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE a) p (by simpa using hp)).isIso
      (Z'.isZero_stupidTrunc_X (ComplexShape.embeddingUpIntGE a) p (by simpa using hp))
      ((stupidTruncMap f (ComplexShape.embeddingUpIntGE a)).f p)
    infer_instance

/-- If `f` is an isomorphism in the bidegrees `(p, q)` with `p + q = n`, then `Tot(f)` is an
isomorphism in degree `n`. -/
private lemma isIso_total_map_f
    {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    (f : Z ⟶ Z') [Z.HasTotal (ComplexShape.up ℤ)] [Z'.HasTotal (ComplexShape.up ℤ)]
    (n : ℤ) (hf : ∀ p q, p + q = n → IsIso ((f.f p).f q)) :
    IsIso ((HomologicalComplex₂.total.map f (ComplexShape.up ℤ)).f n) := by
  let g := Z'.totalDesc (fun p q hpq ↦
    have := hf p q hpq
    inv ((f.f p).f q) ≫ Z.ιTotal (ComplexShape.up ℤ) p q n hpq)
  refine ⟨g, ?_, ?_⟩
  · apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    have := hf p q hpq
    simp [g, HomologicalComplex₂.ιTotal_map_assoc]
  · apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    have := hf p q hpq
    simp [g, HomologicalComplex₂.ιTotal_map]

/-- If `Z^{p,n-p} = 0` for `p < a`, then the total complexes of `Z` and of its truncation agree in
degree `n`. -/
private lemma isIso_total_trunc_f
    (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (a n : ℤ)
    [Z.HasTotal (ComplexShape.up ℤ)]
    [HomologicalComplex₂.HasTotal (Z.stupidTrunc (ComplexShape.embeddingUpIntGE a))
      (ComplexShape.up ℤ)]
    (hz : ∀ p, p < a → IsZero ((Z.X p).X (n - p))) :
    IsIso ((HomologicalComplex₂.total.map
      (ιStupidTrunc Z (ComplexShape.embeddingUpIntGE a)) (ComplexShape.up ℤ)).f n) := by
  apply isIso_total_map_f
  intro p q hpq
  by_cases hp : a ≤ p
  · have := isIso_ιStupidTrunc_f Z (ComplexShape.embeddingUpIntGE a)
      (i := (p - a).toNat) (i' := p) (by rw [ComplexShape.embeddingUpIntGE_f]; lia)
    infer_instance
  · have hlt : p < a := by lia
    have hq : q = n - p := by lia
    exact ((HomologicalComplex.eval A _ q).map_isZero (trunc_zero_lt Z a p hlt)).isIso
      (by rw [hq]; exact hz p hlt) _

/-- A morphism which is an isomorphism in degrees `n - 1`, `n` and `n + 1` is a quasi-isomorphism in
degree `n`. -/
private lemma quasiIsoAt_of_three_isIso {K L : CochainComplex A ℤ} (f : K ⟶ L) (n : ℤ)
    [IsIso (f.f (n - 1))] [IsIso (f.f n)] [IsIso (f.f (n + 1))] : QuasiIsoAt f n := by
  rw [quasiIsoAt_iff' f (n - 1) n (n + 1) (by simp) (by simp)]
  let φ := (shortComplexFunctor' A (ComplexShape.up ℤ) (n - 1) n (n + 1)).map f
  have : IsIso φ.τ₁ := inferInstanceAs (IsIso (f.f (n - 1)))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (f.f n))
  have : IsIso φ.τ₃ := inferInstanceAs (IsIso (f.f (n + 1)))
  have : IsIso φ := ShortComplex.isIso_of_isIso φ
  exact inferInstanceAs (ShortComplex.QuasiIso φ)

/-- For small `a` the inclusion of the columns of first degree at least `a` of a diagonally finite
double complex induces a quasi-isomorphism of total complexes in degree `n`. -/
private lemma exists_quasiIsoAt_total_map_ιStupidTrunc
    (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)) (hZ : DiagonalFinite Z)
    [Z.HasTotal (ComplexShape.up ℤ)] (n : ℤ) :
    ∃ b : ℤ, ∀ a ≤ b, ∀ [HomologicalComplex₂.HasTotal
      (Z.stupidTrunc (ComplexShape.embeddingUpIntGE a)) (ComplexShape.up ℤ)],
      QuasiIsoAt (HomologicalComplex₂.total.map
        (ιStupidTrunc Z (ComplexShape.embeddingUpIntGE a)) (ComplexShape.up ℤ)) n := by
  obtain ⟨b, hb⟩ := (((hZ (n - 1)).union (hZ n)).union (hZ (n + 1))).bddBelow
  have h (m : ℤ) (hm : m = n - 1 ∨ m = n ∨ m = n + 1) (p : ℤ) (hp : p < b) :
      IsZero ((Z.X p).X (m - p)) := by
    by_contra hh
    exact not_le_of_gt hp (hb (by rcases hm with rfl | rfl | rfl <;> simp [hh]))
  refine ⟨b, fun a ha _ ↦ ?_⟩
  have := isIso_total_trunc_f Z a (n - 1) fun p hp ↦ h _ (by simp) p (hp.trans_le ha)
  have := isIso_total_trunc_f Z a n fun p hp ↦ h _ (by simp) p (hp.trans_le ha)
  have := isIso_total_trunc_f Z a (n + 1) fun p hp ↦ h _ (by simp) p (hp.trans_le ha)
  exact quasiIsoAt_of_three_isIso _ n

/-- Let `f` be a morphism of diagonally finite double complexes vanishing in negative second
degrees. If `f` is a quasi-isomorphism on every column, then `Tot(f)` is a quasi-isomorphism. -/
private lemma quasiIso_total_map_diagonalFinite
    {Z Z' : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    (f : Z ⟶ Z') (hZ : DiagonalFinite Z) (hZ' : DiagonalFinite Z')
    (hq : ∀ p q, q < 0 → IsZero ((Z.X p).X q))
    (hq' : ∀ p q, q < 0 → IsZero ((Z'.X p).X q))
    [Z.HasTotal (ComplexShape.up ℤ)] [Z'.HasTotal (ComplexShape.up ℤ)]
    (hf : ∀ p, QuasiIso (f.f p)) :
    QuasiIso (HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) := by
  refine ⟨fun n ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_quasiIsoAt_total_map_ιStupidTrunc Z hZ n
  obtain ⟨b', hb'⟩ := exists_quasiIsoAt_total_map_ιStupidTrunc Z' hZ' n
  let a := min b b'
  let e := ComplexShape.embeddingUpIntGE a
  have := hasTotal_of_bounded (Z.stupidTrunc e) a (trunc_zero_neg Z a hq) (trunc_zero_lt Z a)
  have := hasTotal_of_bounded (Z'.stupidTrunc e) a (trunc_zero_neg Z' a hq') (trunc_zero_lt Z' a)
  have := quasiIso_total_map (stupidTruncMap f e) a
    (trunc_zero_neg Z a hq) (trunc_zero_lt Z a)
    (trunc_zero_neg Z' a hq') (trunc_zero_lt Z' a) (trunc_map_quasiIso f a hf)
  have := hb a (min_le_left _ _)
  have := hb' a (min_le_right _ _)
  have heq := congrArg (fun g ↦ HomologicalComplex₂.total.map g (ComplexShape.up ℤ))
    (stupidTruncMap_ιStupidTrunc e f)
  simp only [HomologicalComplex₂.total.map_comp] at heq
  have : QuasiIsoAt
      (HomologicalComplex₂.total.map (ιStupidTrunc Z e) (ComplexShape.up ℤ) ≫
        HomologicalComplex₂.total.map f (ComplexShape.up ℤ)) n := by
    rw [← heq]
    infer_instance
  exact quasiIsoAt_of_comp_left
    (HomologicalComplex₂.total.map (ιStupidTrunc Z e) (ComplexShape.up ℤ)) _ n

/-- The augmentation of the column `p`, given by `α^p : K^p ⟶ A^{p,0}`. -/
private noncomputable def columnAugmentation
    (K : CochainComplex A ℤ)
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (α : K ⟶ rowZero DA) (h : IsColumnResolution K DA α) (p : ℤ) :
    (singleRowZero K).X p ⟶ DA.X p :=
  mkHomFromSingle (α.f p) (fun q hq ↦ by
    obtain rfl : q = 1 := by
      simp at hq
      lia
    exact (h.inducesIsoKernel p).choose)

/-- The augmentation of the column `p` in degree `0` is `α^p`. -/
private lemma columnAugmentation_f_zero
    (K : CochainComplex A ℤ)
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (α : K ⟶ rowZero DA) (h : IsColumnResolution K DA α) (p : ℤ) :
    (columnAugmentation K DA α h p).f 0 =
      (singleObjXSelf (ComplexShape.up ℤ) 0 (K.X p)).hom ≫ α.f p := by
  apply mkHomFromSingle_f

/-- The morphism of double complexes given by `α`. -/
@[simps]
private noncomputable def bicomplexAugmentation
    (K : CochainComplex A ℤ)
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (α : K ⟶ rowZero DA) (h : IsColumnResolution K DA α) : singleRowZero K ⟶ DA where
  f := columnAugmentation K DA α h
  comm' p p' hp := by
    ext q
    by_cases hq : q = 0
    · subst hq
      simp only [comp_f, columnAugmentation_f_zero]
      rw [Functor.mapHomologicalComplex_obj_d, single_map_f_self]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact congrArg ((singleObjXSelf (ComplexShape.up ℤ) 0 (K.X p)).hom ≫ ·)
        (α.comm p p')
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 (K.X p) q hq).eq_of_src _ _

/-- The augmentation of a column is an isomorphism on the cycles in degree `0`. -/
private lemma isIso_cyclesMap_columnAugmentation
    (K : CochainComplex A ℤ)
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (α : K ⟶ rowZero DA) (h : IsColumnResolution K DA α) (p : ℤ) :
    IsIso (cyclesMap (columnAugmentation K DA α h p) 0) := by
  obtain ⟨hw, hι⟩ := h.inducesIsoKernel p
  have : IsIso (kernel.lift ((DA.X p).d 0 1) (α.f p) hw) := hι
  have := ((singleRowZero K).X p).isIso_iCycles 0 1 (by simp) (single_obj_d _ _ _ _ _)
  let hK := (DA.X p).cyclesIsKernel 0 1 (by simp)
  let e : (DA.X p).cycles 0 ≅ kernel ((DA.X p).d 0 1) :=
    IsLimit.conePointUniqueUpToIso hK (limit.isLimit _)
  have heq : cyclesMap (columnAugmentation K DA α h p) 0 ≫ e.hom =
      ((singleRowZero K).X p).iCycles 0 ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 (K.X p)).hom ≫
          kernel.lift ((DA.X p).d 0 1) (α.f p) hw := by
    apply (cancel_mono (kernel.ι ((DA.X p).d 0 1))).mp
    have he : e.hom ≫ kernel.ι ((DA.X p).d 0 1) = (DA.X p).iCycles 0 :=
      IsLimit.conePointUniqueUpToIso_hom_comp hK (limit.isLimit _) WalkingParallelPair.zero
    simp only [Category.assoc, he, kernel.lift_ι, cyclesMap_i]
    rw [columnAugmentation_f_zero]
  have : IsIso (cyclesMap (columnAugmentation K DA α h p) 0 ≫ e.hom) := by
    rw [heq]
    infer_instance
  exact IsIso.of_isIso_comp_right _ e.hom

/-- The augmentation of a column is a quasi-isomorphism. -/
private lemma columnAugmentation_quasiIso
    (K : CochainComplex A ℤ)
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (α : K ⟶ rowZero DA) (h : IsColumnResolution K DA α) (p : ℤ) :
    QuasiIso (columnAugmentation K DA α h p) := by
  refine ⟨fun q ↦ ?_⟩
  by_cases hq : q = 0
  · subst hq
    let S := (singleRowZero K).X p
    let g := columnAugmentation K DA α h p
    have := S.isIso_homologyπ (-1) 0 (by simp) (single_obj_d _ _ _ _ _)
    have := (DA.X p).isIso_homologyπ (-1) 0 (by simp)
      ((h.zero_of_neg p (-1) (by lia)).eq_of_src _ _)
    have : IsIso (cyclesMap g 0) := isIso_cyclesMap_columnAugmentation K DA α h p
    have : IsIso (S.homologyπ 0 ≫ homologyMap g 0) := by
      rw [homologyπ_naturality]
      infer_instance
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact IsIso.of_isIso_comp_left (S.homologyπ 0) _
  · exact (quasiIsoAt_iff_exactAt _ q (HomologicalComplex.ExactAt.of_isZero
      (isZero_single_obj_X (ComplexShape.up ℤ) 0 (K.X p) q hq))).mpr
      (h.exactAt_of_ne_zero p q hq)

/-- The double complex `singleRowZero K` is diagonally finite. -/
private lemma singleRowZero_diagonalFinite (K : CochainComplex A ℤ) :
    DiagonalFinite (singleRowZero K) := by
  intro n
  refine (Set.finite_singleton n).subset ?_
  intro p hp
  by_contra hn
  have hnp : n - p ≠ 0 := by rw [Set.mem_singleton_iff] at hn; lia
  exact hp (isZero_single_obj_X (ComplexShape.up ℤ) 0 (K.X p) (n - p) hnp)

/-- If the columns of `DA` resolve the terms of `K`, then the morphisms
`K^n → A^{n,0} → Tot(DA)^n` form a quasi-isomorphism. -/
lemma exists_comparisonMap_p
    (K : HomologicalComplex A (ComplexShape.up ℤ))
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (α : K ⟶ rowZero DA)
    (h : IsColumnResolution K DA α)
    (htot : DA.HasTotal (ComplexShape.up ℤ)) :
    ∃ (f : K ⟶
        (haveI : DA.HasTotal (ComplexShape.up ℤ) := htot;
         DA.total (ComplexShape.up ℤ))),
      (∀ n : ℤ, f.f n = α.f n ≫
          (haveI : DA.HasTotal (ComplexShape.up ℤ) := htot;
           DA.ιTotal (ComplexShape.up ℤ) n 0 n (by simp))) ∧
      QuasiIso f := by
  have := htot
  have := hasTotal_of_diagonalFinite (singleRowZero K) (singleRowZero_diagonalFinite K)
  have := quasiIso_total_map_diagonalFinite (bicomplexAugmentation K DA α h)
    (singleRowZero_diagonalFinite K) h.diagonalFinite
    (isZero_singleRowZero_X_X K) h.zero_of_neg (columnAugmentation_quasiIso K DA α h)
  have := isIso_totalSingleRowZeroUnit K
  refine ⟨totalSingleRowZeroUnit K ≫
    HomologicalComplex₂.total.map (bicomplexAugmentation K DA α h) (ComplexShape.up ℤ), ?_,
    inferInstance⟩
  intro n
  dsimp [totalSingleRowZeroUnit]
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map, bicomplexAugmentation_f,
    columnAugmentation_f_zero]
  simp

/-- If the rows of `DA` resolve the terms of `K`, then the morphisms `K^n → A^{0,n} → Tot(DA)^n`
form a quasi-isomorphism. -/
lemma exists_comparisonMap_q
    (K : HomologicalComplex A (ComplexShape.up ℤ))
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (α : K ⟶ rowZero DA.flip)
    (h : IsColumnResolution K DA.flip α)
    (htot : DA.HasTotal (ComplexShape.up ℤ)) :
    ∃ (f : K ⟶
        (haveI : DA.HasTotal (ComplexShape.up ℤ) := htot;
         DA.total (ComplexShape.up ℤ))),
      (∀ n : ℤ, f.f n = α.f n ≫
          (haveI : DA.HasTotal (ComplexShape.up ℤ) := htot;
           DA.ιTotal (ComplexShape.up ℤ) 0 n n (by simp))) ∧
      QuasiIso f := by
  have := htot
  obtain ⟨f, hf, hq⟩ := exists_comparisonMap_p K DA.flip α h inferInstance
  have : QuasiIso f := hq
  refine ⟨f ≫ (DA.totalFlipIso (ComplexShape.up ℤ)).hom, ?_, inferInstance⟩
  intro n
  simp only [comp_f, hf, Category.assoc, HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
  simp

/-- If the rows of `DA` resolve the terms of `K`, then `DA` has a total complex and the morphisms
`K^n → A^{0,n} → Tot(DA)^n` form a quasi-isomorphism. -/
@[stacks 0133 "q"]
theorem quasiIso_total_of_resolution_flip
    (K : HomologicalComplex A (ComplexShape.up ℤ))
    (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    (α : K ⟶ rowZero DA.flip)
    (h : IsColumnResolution K DA.flip α) :
    ∃ _ : DA.HasTotal (ComplexShape.up ℤ),
      ∃ (f : K ⟶ DA.total (ComplexShape.up ℤ)),
        (∀ n : ℤ, f.f n =
          α.f n ≫ DA.ιTotal (ComplexShape.up ℤ) 0 n n (by simp)) ∧
          QuasiIso f :=
  ⟨hasTotal_of_diagonalFinite_flip DA h.diagonalFinite, exists_comparisonMap_q K DA α h _⟩

variable (K : HomologicalComplex A (ComplexShape.up ℤ))
  (DA : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  (α : K ⟶ rowZero DA) (h : IsColumnResolution K DA α)
  [DA.HasTotal (ComplexShape.up ℤ)]

/-- The morphism from `K` to the total complex of `DA` given by `K^n → A^{n,0} → Tot(DA)^n`. -/
noncomputable def comparisonMapP : K ⟶ DA.total (ComplexShape.up ℤ) where
  f n := α.f n ≫ DA.ιTotal (ComplexShape.up ℤ) n 0 n (by simp)
  comm' i j hij := by
    have hf := (exists_comparisonMap_p K DA α h inferInstance).choose_spec
    have hc := (exists_comparisonMap_p K DA α h inferInstance).choose.comm' i j hij
    rwa [hf.1 i, hf.1 j] at hc

/-- The morphism `comparisonMapP` in degree `n`. -/
@[simp]
lemma comparisonMapP_f (n : ℤ) :
    (comparisonMapP K DA α h).f n =
      α.f n ≫ DA.ιTotal (ComplexShape.up ℤ) n 0 n (by simp) :=
  rfl

/-- The morphism chosen from `exists_comparisonMap_p` is `comparisonMapP`. -/
lemma choose_exists_comparisonMap_p_eq :
    (exists_comparisonMap_p K DA α h inferInstance).choose = comparisonMapP K DA α h :=
  HomologicalComplex.hom_ext _ _
    fun n ↦ (exists_comparisonMap_p K DA α h inferInstance).choose_spec.1 n

/-- If the columns of `DA` resolve the terms of `K`, then `comparisonMapP` is a quasi-isomorphism.
-/
instance quasiIso_comparisonMapP : QuasiIso (comparisonMapP K DA α h) := by
  rw [← choose_exists_comparisonMap_p_eq K DA α h]
  exact (exists_comparisonMap_p K DA α h inferInstance).choose_spec.2

end HomologicalComplex₂

end
