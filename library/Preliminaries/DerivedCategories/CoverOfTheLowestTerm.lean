/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/CoverOfTheLowestTerm.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Preliminaries.DerivedCategories.HomologyOfADegreewiseEpi

/-!
# Replacing one term of a complex by a cover

Let `K` be a complex in an abelian category, `n` a degree with zero differential to `Kⁿ`, and
`q : A ⟶ Kⁿ` a morphism. The complex `K.bottomCover n hd q` has the term `A` in degree `n` and the
terms of `K` in the other degrees. It is the pullback of the projection of `K` to its term `Kⁿ` in
degree `n` along `q`.

## Main definitions

* `HomologicalComplex.toBottomSingle`: the projection of `K` to the complex with the single term
  `Kⁿ`.
* `HomologicalComplex.bottomCover`, `HomologicalComplex.bottomCoverι`: the complex and its morphism
  to `K`.
* `HomologicalComplex.bottomCoverXIsoOfNe`, `HomologicalComplex.bottomCoverXIsoSelf`: its terms are
  those of `K` in the degrees other than `n`, and `A` in degree `n`.

## Main results

* `HomologicalComplex.isIso_bottomCoverι_f`, `HomologicalComplex.epi_bottomCoverι_f`: the morphism
  to `K` is an isomorphism in the degrees other than `n`, and an epimorphism in degree `n` if `q`
  is.
* `HomologicalComplex.isIso_homologyMap_bottomCoverι`,
  `HomologicalComplex.epi_homologyMap_bottomCoverι`: let `q` be an epimorphism. The morphism to `K`
  is an isomorphism on the homology in the degrees `i` with `i ≠ n` and `c.next i ≠ n`, and an
  epimorphism in the degrees `i` with `c.next i ≠ n`.

## References

* [Stacks Project, Tag 0FPV](https://stacks.math.columbia.edu/tag/0FPV)
-/

@[expose] public noncomputable section

open CategoryTheory Category CategoryTheory.Limits

namespace HomologicalComplex

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} [DecidableEq ι]
  {c : ComplexShape ι} (K : HomologicalComplex C c) (n : ι)

/-- The complex with the single term `Kⁿ`, in degree `n`. -/
abbrev bottomSingle : HomologicalComplex C c := (single C c n).obj (K.X n)

variable (hd : ∀ i, c.Rel i n → K.d i n = 0) {A : C} (q : A ⟶ K.X n)

/-- The projection of `K` to the complex with the single term `Kⁿ` in degree `n`, if the
differential to `Kⁿ` is zero. -/
def toBottomSingle : K ⟶ K.bottomSingle n :=
  mkHomToSingle (𝟙 (K.X n)) (fun i hi ↦ by rw [comp_id, hd i hi])

/-- In degree `n` the projection `toBottomSingle` is the identity of `Kⁿ`, up to the isomorphism of
the term of the single complex with `Kⁿ`. -/
@[simp]
theorem toBottomSingle_f_self :
    (K.toBottomSingle n hd).f n = (singleObjXSelf c n (K.X n)).inv := by
  rw [toBottomSingle, mkHomToSingle_f, id_comp]

/-- The projection `toBottomSingle` is an isomorphism in degree `n`. -/
instance isIso_toBottomSingle_f_self : IsIso ((K.toBottomSingle n hd).f n) := by
  rw [toBottomSingle_f_self]
  infer_instance

/-- The morphism `q`, as a morphism of complexes with a single term in degree `n`. -/
abbrev coverSingleMap : (single C c n).obj A ⟶ K.bottomSingle n := (single C c n).map q

/-- If `q` is an epimorphism, then so is `coverSingleMap` in degree `n`. -/
theorem epi_coverSingleMap_f_self [Epi q] : Epi ((coverSingleMap K n q).f n) := by
  rw [single_map_f_self]
  exact epi_comp _ _

/-- In the degrees other than `n` the morphism `coverSingleMap` is an isomorphism of zero
objects. -/
theorem isIso_coverSingleMap_f (i : ι) (hi : i ≠ n) : IsIso ((coverSingleMap K n q).f i) :=
  ⟨0, (isZero_single_obj_X c n A i hi).eq_of_src _ _,
    (isZero_single_obj_X c n (K.X n) i hi).eq_of_src _ _⟩

/-- The complex `K` with its term in degree `n` replaced by `A`: the pullback of the projection of
`K` to its term in degree `n` along `q`. -/
abbrev bottomCover : HomologicalComplex C c :=
  pullback (K.toBottomSingle n hd) (coverSingleMap K n q)

/-- The morphism from `bottomCover` to `K`. -/
abbrev bottomCoverι : K.bottomCover n hd q ⟶ K := pullback.fst _ _

/-- The terms of `bottomCover` are the pullbacks of the terms. -/
def bottomCoverXIso (i : ι) :
    (K.bottomCover n hd q).X i ≅
      pullback ((K.toBottomSingle n hd).f i) ((coverSingleMap K n q).f i) :=
  PreservesPullback.iso (eval C c i) _ _

/-- The isomorphism `bottomCoverXIso`, followed by the first projection, is `bottomCoverι`. -/
@[reassoc (attr := simp)]
theorem bottomCoverXIso_hom_fst (i : ι) :
    (K.bottomCoverXIso n hd q i).hom ≫ pullback.fst _ _ = (K.bottomCoverι n hd q).f i :=
  PreservesPullback.iso_hom_fst _ _ _

/-- The isomorphism `bottomCoverXIso`, followed by the second projection, is the second projection
of `bottomCover`. -/
@[reassoc (attr := simp)]
theorem bottomCoverXIso_hom_snd (i : ι) :
    (K.bottomCoverXIso n hd q i).hom ≫ pullback.snd _ _ =
      (pullback.snd (K.toBottomSingle n hd) (coverSingleMap K n q)).f i :=
  PreservesPullback.iso_hom_snd _ _ _

/-- The morphism from `bottomCover` to `K` is an isomorphism in the degrees other than `n`. -/
theorem isIso_bottomCoverι_f (i : ι) (hi : i ≠ n) : IsIso ((K.bottomCoverι n hd q).f i) := by
  rw [← bottomCoverXIso_hom_fst K n hd q i]
  have := isIso_coverSingleMap_f K n q i hi
  have : IsIso (pullback.fst ((K.toBottomSingle n hd).f i) ((coverSingleMap K n q).f i)) :=
    pullback_fst_iso_of_right_iso _ _
  infer_instance

/-- The projection from `bottomCover` to the complex with the single term `A` is an isomorphism in
degree `n`. -/
instance isIso_bottomCover_snd_f_self :
    IsIso ((pullback.snd (K.toBottomSingle n hd) (coverSingleMap K n q)).f n) := by
  rw [← bottomCoverXIso_hom_snd K n hd q n]
  have : IsIso (pullback.snd ((K.toBottomSingle n hd).f n) ((coverSingleMap K n q).f n)) :=
    pullback_snd_iso_of_left_iso _ _
  infer_instance

/-- In a degree `i ≠ n` the term of `bottomCover` is the term of `K`. -/
def bottomCoverXIsoOfNe (i : ι) (hi : i ≠ n) : (K.bottomCover n hd q).X i ≅ K.X i :=
  have := isIso_bottomCoverι_f K n hd q i hi
  asIso ((K.bottomCoverι n hd q).f i)

/-- The term of `bottomCover` in degree `n` is `A`. -/
def bottomCoverXIsoSelf : (K.bottomCover n hd q).X n ≅ A :=
  asIso ((pullback.snd (K.toBottomSingle n hd) (coverSingleMap K n q)).f n) ≪≫
    singleObjXSelf c n A

/-- If `q` is an epimorphism, then so is the morphism from `bottomCover` to `K` in degree `n`. -/
theorem epi_bottomCoverι_f [Epi q] : Epi ((K.bottomCoverι n hd q).f n) := by
  rw [← bottomCoverXIso_hom_fst K n hd q n]
  have hfst : pullback.fst ((K.toBottomSingle n hd).f n) ((coverSingleMap K n q).f n) =
      (pullback.fst ((K.toBottomSingle n hd).f n) ((coverSingleMap K n q).f n) ≫
        (K.toBottomSingle n hd).f n) ≫ inv ((K.toBottomSingle n hd).f n) := by
    simp
  have : Epi (pullback.fst ((K.toBottomSingle n hd).f n) ((coverSingleMap K n q).f n)) := by
    rw [hfst, pullback.condition]
    have := epi_coverSingleMap_f_self K n q
    exact epi_comp _ _
  exact epi_comp _ _

/-- If `q` is an epimorphism, then so is the morphism from `bottomCover` to `K` in all degrees. -/
private theorem epi_bottomCoverι_f_of_epi [Epi q] (j : ι) :
    Epi ((K.bottomCoverι n hd q).f j) := by
  by_cases hj : j = n
  · subst hj
    exact epi_bottomCoverι_f K j hd q
  · have := isIso_bottomCoverι_f K n hd q j hj
    infer_instance

/-- Let `q` be an epimorphism. The morphism from `bottomCover` to `K` is an isomorphism on the
homology in the degrees `i` with `i ≠ n` and `c.next i ≠ n`. -/
theorem isIso_homologyMap_bottomCoverι [Epi q] (i : ι) (hi : i ≠ n) (hnext : c.next i ≠ n) :
    IsIso (homologyMap (K.bottomCoverι n hd q) i) := by
  have := isIso_bottomCoverι_f K n hd q (c.next i) hnext
  exact isIso_homologyMap_of_epi_f _ i (epi_bottomCoverι_f_of_epi K n hd q _)
    (isIso_bottomCoverι_f K n hd q i hi) inferInstance

/-- Let `q` be an epimorphism. The morphism from `bottomCover` to `K` is an epimorphism on the
homology in the degrees `i` with `c.next i ≠ n`. -/
theorem epi_homologyMap_bottomCoverι [Epi q] (i : ι) (hnext : c.next i ≠ n) :
    Epi (homologyMap (K.bottomCoverι n hd q) i) := by
  have := isIso_bottomCoverι_f K n hd q (c.next i) hnext
  exact epi_homologyMap_of_epi_f _ i (epi_bottomCoverι_f_of_epi K n hd q _) inferInstance

end HomologicalComplex

end
