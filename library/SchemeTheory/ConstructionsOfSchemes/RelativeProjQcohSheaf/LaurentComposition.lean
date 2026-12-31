/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonComp
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentIdentity

/-!
# The pullback of tensor powers along a composite

Let `k' : T'' ⟶ T'` and `k : T' ⟶ T` be morphisms of schemes and `L` an invertible module on
`T`.  The isomorphisms `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` for `k`, for `k'` and for `k' ≫ k` are
compatible, for every integer `n`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition.compCmp`: the isomorphism
  `k'^*k^*M ≅ (k' ≫ k)^*M`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition.pieceIso_comp`: the
  compatibility.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {T'' T' T : Scheme.{u}} (k' : T'' ⟶ T') (k : T' ⟶ T)
  (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The isomorphism `k'^*k^*M ≅ (k' ≫ k)^*M`. -/
abbrev compCmp (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)) :
    pullbackModule k' (pullbackModule k M) ≅ pullbackModule (k' ≫ k) M :=
  (pullbackCompIso (ringedSpaceHom k') (ringedSpaceHom k)).app M

/-- The isomorphisms `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` for `k`, `k'` and `k' ≫ k` are compatible in
degree `n`. -/
abbrev CompCompat (n : ℤ) : Prop :=
  (compCmp k' k ((laurent L).piece n)).hom ≫ (pieceIso (k' ≫ k) L n).hom =
    (pullbackFunctor (ringedSpaceHom k')).map (pieceIso k L n).hom ≫
      ((pieceIso k' (pullbackModule k L) n).hom ≫ (congrIso (compCmp k' k L) n).hom)

/-- The compatibility in degree `0`. -/
private theorem compCompat_zero : CompCompat k' k L 0 := by
  have h : (pullbackFunctor (ringedSpaceHom k')).map (pieceIso k L 0).hom ≫
        ((pieceIso k' (pullbackModule k L) 0).hom ≫ (congrIso (compCmp k' k L) 0).hom) =
      (pullbackFunctor (ringedSpaceHom k')).map (pieceIso k L 0).hom ≫
        (pieceIso k' (pullbackModule k L) 0).hom :=
    congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom k')).map (pieceIso k L 0).hom ≫ z)
      (Category.comp_id _)
  refine Eq.trans ?_ h.symm
  exact pullbackUnitComparison_comp (ringedSpaceHom k') (ringedSpaceHom k)

/-- The isomorphism `compCmp` is natural. -/
theorem compCmp_naturality {M N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
    (h : M ⟶ N) :
    (pullbackFunctor (ringedSpaceHom k')).map ((pullbackFunctor (ringedSpaceHom k)).map h) ≫
        (compCmp k' k N).hom =
      (compCmp k' k M).hom ≫ (pullbackFunctor (ringedSpaceHom (k' ≫ k))).map h :=
  (pullbackCompIso (ringedSpaceHom k') (ringedSpaceHom k)).hom.naturality h

/-- The isomorphism `compCmp` is compatible with the comparison of the pullback of a tensor product.
-/
private theorem compCmp_tensorComparison
    (A B : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)) :
    (compCmp k' k (A ⊗ B)).hom ≫
        pullbackTensorComparison (ringedSpaceHom (k' ≫ k)) A B =
      (pullbackFunctor (ringedSpaceHom k')).map
          (pullbackTensorComparison (ringedSpaceHom k) A B) ≫
        pullbackTensorComparison (ringedSpaceHom k')
            (pullbackModule k A) (pullbackModule k B) ≫
          ((compCmp k' k A).hom ⊗ₘ (compCmp k' k B).hom) :=
  pullbackTensorComparison_comp (ringedSpaceHom k') (ringedSpaceHom k) A B

/-- The left side of the compatibility in degree `n + 1`, in terms of that in degree `n`. -/
theorem compCompat_lhs (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k')).map
          ((pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom) ≫
        ((compCmp k' k ((laurent L).piece (n + 1))).hom ≫
          (pieceIso (k' ≫ k) L (n + 1)).hom) =
      (pullbackFunctor (ringedSpaceHom k')).map
          (pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L) ≫
        pullbackTensorComparison (ringedSpaceHom k')
            (pullbackModule k ((laurent L).piece n)) (pullbackModule k L) ≫
          (((compCmp k' k ((laurent L).piece n)).hom ≫ (pieceIso (k' ≫ k) L n).hom) ▷
            pullbackModule k' (pullbackModule k L)) ≫
            ((laurent (pullbackModule (k' ≫ k) L)).piece n ◁ (compCmp k' k L).hom) ≫
              (succIso (pullbackModule (k' ≫ k) L) n).hom := by
  rw [← Category.assoc, compCmp_naturality]
  simp only [Category.assoc]
  rw [pieceIso_succIso, ← Category.assoc, compCmp_tensorComparison]
  simp only [Category.assoc, tensorHom_def, MonoidalCategory.comp_whiskerRight]
  rw [whisker_exchange_assoc (pieceIso (k' ≫ k) L n).hom (compCmp k' k L).hom]

/-- The right side of the compatibility in degree `n + 1`, in terms of that in degree `n`. -/
theorem compCompat_rhs (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k')).map
          ((pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom) ≫
        ((pullbackFunctor (ringedSpaceHom k')).map (pieceIso k L (n + 1)).hom ≫
          ((pieceIso k' (pullbackModule k L) (n + 1)).hom ≫
            (congrIso (compCmp k' k L) (n + 1)).hom)) =
      (pullbackFunctor (ringedSpaceHom k')).map
          (pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L) ≫
        pullbackTensorComparison (ringedSpaceHom k')
            (pullbackModule k ((laurent L).piece n)) (pullbackModule k L) ≫
          (((pullbackFunctor (ringedSpaceHom k')).map (pieceIso k L n).hom ≫
            ((pieceIso k' (pullbackModule k L) n).hom ≫
              (congrIso (compCmp k' k L) n).hom)) ▷
            pullbackModule k' (pullbackModule k L)) ≫
            ((laurent (pullbackModule (k' ≫ k) L)).piece n ◁ (compCmp k' k L).hom) ≫
              (succIso (pullbackModule (k' ≫ k) L) n).hom := by
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, pieceIso_succIso,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (pieceIso_succIso k' (pullbackModule k L) n), congrIso_succIso,
    reassoc_of% (pullbackTensorComparison_naturality_left (ringedSpaceHom k')
      (B := pullbackModule k L) (pieceIso k L n).hom)]
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
  rw [whisker_exchange_assoc (congrIso (compCmp k' k L) n).hom (compCmp k' k L).hom]

/-- The compatibility in degree `n + 1` holds if and only if it does after composition with the
isomorphism `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}`. -/
private theorem compCompat_succ_iff (n : ℤ) :
    CompCompat k' k L (n + 1) ↔
      (pullbackFunctor (ringedSpaceHom k')).map
          ((pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom) ≫
        ((compCmp k' k ((laurent L).piece (n + 1))).hom ≫
          (pieceIso (k' ≫ k) L (n + 1)).hom) =
      (pullbackFunctor (ringedSpaceHom k')).map
          ((pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom) ≫
        ((pullbackFunctor (ringedSpaceHom k')).map (pieceIso k L (n + 1)).hom ≫
          ((pieceIso k' (pullbackModule k L) (n + 1)).hom ≫
            (congrIso (compCmp k' k L) (n + 1)).hom)) :=
  (Iso.cancel_iso_hom_left
    ((pullbackFunctor (ringedSpaceHom k')).mapIso
      ((pullbackFunctor (ringedSpaceHom k)).mapIso (succIso L n))) _ _).symm

/-- The compatibility in degree `n` implies that in degree `n + 1`. -/
private theorem compCompat_succ {n : ℤ} (h : CompCompat k' k L n) : CompCompat k' k L (n + 1) :=
  (compCompat_succ_iff k' k L n).mpr (by rw [compCompat_lhs, compCompat_rhs, h])

/-- The compatibility in degree `n + 1` implies that in degree `n`. -/
private theorem compCompat_of_succ {n : ℤ} (h : CompCompat k' k L (n + 1)) :
    CompCompat k' k L n := by
  have h2 := (compCompat_succ_iff k' k L n).mp h
  rw [compCompat_lhs, compCompat_rhs] at h2
  have h3 := (Iso.cancel_iso_hom_left
    ((pullbackFunctor (ringedSpaceHom k')).mapIso
      (asIso (pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L))) _ _).mp h2
  have h4 := (Iso.cancel_iso_hom_left
    (asIso (pullbackTensorComparison (ringedSpaceHom k')
      (pullbackModule k ((laurent L).piece n)) (pullbackModule k L))) _ _).mp h3
  have h5 := (Iso.cancel_iso_hom_right _ _
    (MonoidalCategory.whiskerLeftIso
        ((laurent (pullbackModule (k' ≫ k) L)).piece n) (compCmp k' k L) ≪≫
      succIso (pullbackModule (k' ≫ k) L) n)).mp h4
  exact eq_of_whiskerRight_eq (pullbackModule k' (pullbackModule k L)) h5

/-- The isomorphisms `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` for `k`, `k'` and `k' ≫ k` are compatible in
every degree. -/
theorem pieceIso_comp (n : ℤ) : CompCompat k' k L n := by
  induction n using Int.induction_on with
  | zero => exact compCompat_zero k' k L
  | succ i ih => exact compCompat_succ k' k L ih
  | pred i ih => exact compCompat_of_succ k' k L (n := -(i : ℤ) - 1) (by rwa [sub_add_cancel])

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition
