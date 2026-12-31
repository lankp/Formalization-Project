/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/CanonicalTruncation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.HomologicalAlgebra.Filtration.GradedPieces

/-!
# The filtration of a complex by its canonical truncations

## Main definitions

* `CochainComplex.canonicalTruncationFiltration`: the filtration `F^pX = τ_{≤ -p}X`.
* `CochainComplex.canonicalGradedPieceIso`: its graded piece of index `p` is `H^{-p}(X)[p]` in the
  derived category.

## Main results

* `CochainComplex.quasiIso_truncationGradedPieceToSingle`: the graded piece of index `i` is
  quasi-isomorphic to `H^{-i}(X)` in degree `-i`.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace CochainComplex

/-- The morphism `X ⟶ τ_{≤ n}Y` given by `f : X ⟶ Y`, if `X` is zero in degrees above `n`. -/
def liftTruncLE {C : Type*} [Category* C] [Abelian C]
    {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (n : ℤ) [X.IsStrictlyLE n] :
    X ⟶ Y.truncLE n := inv (X.ιTruncLE n) ≫ CochainComplex.truncLEMap f n

/-- The morphism `liftTruncLE f n` followed by the inclusion `τ_{≤ n}Y ⟶ Y` is `f`. -/
lemma liftTruncLE_ιTruncLE {C : Type*} [Category* C] [Abelian C]
    {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (n : ℤ) [X.IsStrictlyLE n] :
    liftTruncLE f n ≫ Y.ιTruncLE n = f := by
  simp [liftTruncLE, CochainComplex.ιTruncLE_naturality]

/-- The inclusion `τ_{≤ m}X ⟶ τ_{≤ n}X` for `m ≤ n`. -/
def truncLEιOfLE {C : Type*} [Category* C] [Abelian C]
    (X : CochainComplex C ℤ) {m n : ℤ} (h : m ≤ n) :
    X.truncLE m ⟶ X.truncLE n := by
  letI := (X.truncLE m).isStrictlyLE_of_le m n h
  exact liftTruncLE (X.ιTruncLE m) n

/-- The inclusion `τ_{≤ m}X ⟶ τ_{≤ n}X` commutes with the inclusions into `X`. -/
lemma truncLEιOfLE_ιTruncLE {C : Type*} [Category* C] [Abelian C]
    (X : CochainComplex C ℤ) {m n : ℤ} (h : m ≤ n) :
    truncLEιOfLE X h ≫ X.ιTruncLE n = X.ιTruncLE m := by
  have := (X.truncLE m).isStrictlyLE_of_le m n h
  exact liftTruncLE_ιTruncLE (X.ιTruncLE m) n

/-- The inclusion `τ_{≤ m}X ⟶ τ_{≤ n}X` is a monomorphism. -/
instance truncLEιOfLE_mono {C : Type*} [Category* C] [Abelian C]
    (X : CochainComplex C ℤ) {m n : ℤ} (h : m ≤ n) :
    Mono (truncLEιOfLE X h) := by
  have : Mono (X.ιTruncLE m) := by
    dsimp [CochainComplex.ιTruncLE]
    infer_instance
  exact mono_of_mono_fac (truncLEιOfLE_ιTruncLE X h)

/-- For `m ≤ n`, `τ_{≤ m}X ≅ τ_{≤ m}τ_{≤ n}X`. -/
def truncLETruncLEIso {C : Type*} [Category* C] [Abelian C]
    (X : CochainComplex C ℤ) {m n : ℤ} (h : m ≤ n) :
    X.truncLE m ≅ (X.truncLE n).truncLE m := by
  letI (Y : CochainComplex C ℤ) (i : ℤ) : Mono (Y.ιTruncLE i) := by
    dsimp [CochainComplex.ιTruncLE]
    infer_instance
  refine
    { hom := liftTruncLE (truncLEιOfLE X h) m
      inv := liftTruncLE ((X.truncLE n).ιTruncLE m ≫ X.ιTruncLE n) m
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · rw [← cancel_mono (X.ιTruncLE m)]
    simp only [Category.assoc, liftTruncLE_ιTruncLE, Category.id_comp]
    rw [← Category.assoc, liftTruncLE_ιTruncLE, truncLEιOfLE_ιTruncLE]
  · rw [← cancel_mono ((X.truncLE n).ιTruncLE m ≫ X.ιTruncLE n)]
    simp only [Category.assoc, Category.id_comp]
    rw [← Category.assoc (liftTruncLE (truncLEιOfLE X h) m),
      liftTruncLE_ιTruncLE, truncLEιOfLE_ιTruncLE, liftTruncLE_ιTruncLE]

/-- The isomorphism `τ_{≤ m}X ≅ τ_{≤ m}τ_{≤ n}X` commutes with the inclusions into `τ_{≤ n}X`. -/
lemma truncLETruncLEIso_hom_ιTruncLE {C : Type*} [Category* C] [Abelian C]
    (X : CochainComplex C ℤ) {m n : ℤ} (h : m ≤ n) :
    (truncLETruncLEIso X h).hom ≫ (X.truncLE n).ιTruncLE m = truncLEιOfLE X h :=
  liftTruncLE_ιTruncLE _ _

/-- The complex `X` with the filtration `F^pX = τ_{≤ -p}X`. -/
def canonicalTruncationFiltration {C : Type*} [Category* C] [Abelian C]
    (X : CochainComplex C ℤ) : CochainComplex.Filtered C := by
  letI (n : ℤ) : Mono (X.ιTruncLE n) := by
    dsimp [CochainComplex.ιTruncLE]
    infer_instance
  exact
    { X := X
      filtration.toMonoOver :=
        { obj := fun i ↦ MonoOver.mk (X.ιTruncLE (-i.unop))
          map := fun f ↦ MonoOver.homMk (truncLEιOfLE X (neg_le_neg (leOfHom f.unop)))
            (truncLEιOfLE_ιTruncLE X _) } }

/-- The graded piece of index `i` of the filtration by truncations is the cokernel of
`τ_{≤ -(i+1)}τ_{≤ -i}X ⟶ τ_{≤ -i}X`. -/
def truncationGradedPieceIsoCokernel {C : Type*} [Category* C] [Abelian C]
    (X : CochainComplex C ℤ) (i : ℤ) :
    (FilteredObject.gr i).obj (canonicalTruncationFiltration X) ≅
      ((X.truncLE (-i)).shortComplexTruncLE (-(i + 1))).X₃ := by
  change cokernel (truncLEιOfLE X (show -(i + 1) ≤ -i by lia)) ≅
    cokernel ((X.truncLE (-i)).ιTruncLE (-(i + 1)))
  exact cokernel.mapIso _ _ (truncLETruncLEIso X (by lia)) (Iso.refl _) (by
    simpa only [Iso.refl_hom, Category.comp_id] using
      (truncLETruncLEIso_hom_ιTruncLE X (show -(i + 1) ≤ -i by lia)).symm)

/-- The complex `τ_{≥ n}τ_{≤ n}X` is `H^n(X)` in degree `n`. -/
def truncGETruncLEIsoSingle {C : Type*} [Category* C] [Abelian C]
    (X : CochainComplex C ℤ) (n : ℤ) :
    (X.truncLE n).truncGE n ≅
      (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (X.homology n) := by
  let Y := (X.truncLE n).truncGE n
  letI : Y.IsStrictlyLE n := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact IsZero.of_iso ((X.truncLE n).isZero_of_isStrictlyLE n i hi)
      ((X.truncLE n).truncGEXIso n i hi)
  let N := (Y.exists_iso_single n).choose
  let eY := (Y.exists_iso_single n).choose_spec.some
  let eH : N ≅ X.homology n :=
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n N).symm ≪≫
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).mapIso eY.symm ≪≫
      (asIso (HomologicalComplex.homologyMap ((X.truncLE n).πTruncGE n) n)).symm ≪≫
      asIso (HomologicalComplex.homologyMap (X.ιTruncLE n) n)
  exact eY ≪≫ (HomologicalComplex.single C (ComplexShape.up ℤ) n).mapIso eH

/-- The morphism from the graded piece of index `i` of the filtration by truncations to
`H^{-i}(X)` in degree `-i`. -/
def truncationGradedPieceToSingle {C : Type*} [Category* C] [Abelian C]
    (X : CochainComplex C ℤ) (i : ℤ) :
    (FilteredObject.gr i).obj (canonicalTruncationFiltration X) ⟶
      (HomologicalComplex.single C (ComplexShape.up ℤ) (-i)).obj (X.homology (-i)) :=
  (truncationGradedPieceIsoCokernel X i).hom ≫
    (X.truncLE (-i)).shortComplexTruncLEX₃ToTruncGE (-(i + 1)) (-i) (by lia) ≫
    (truncGETruncLEIsoSingle X (-i)).hom

/-- The morphism from the graded piece of index `i` to `H^{-i}(X)` in degree `-i` is a
quasi-isomorphism. -/
lemma quasiIso_truncationGradedPieceToSingle {C : Type*} [Category* C] [Abelian C]
    (X : CochainComplex C ℤ) (i : ℤ) :
    QuasiIso (truncationGradedPieceToSingle X i) := by
  dsimp [truncationGradedPieceToSingle]
  infer_instance

/-- In the derived category, the graded piece of index `p` of the filtration of `K` by truncations
is `H^n(K)[p]` for `n = -p`. -/
def canonicalGradedPieceIso {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    (K : CochainComplex A ℤ) (p n : ℤ) (hn : n = -p) :
    DerivedCategory.Q.obj
        ((FilteredObject.gr (C := CochainComplex A ℤ) p).obj
          (canonicalTruncationFiltration K)) ≅
      ((DerivedCategory.singleFunctor A 0).obj
        ((DerivedCategory.homologyFunctor A n).obj (DerivedCategory.Q.obj K)))⟦p⟧ := by
  subst hn
  letI : QuasiIso (truncationGradedPieceToSingle K p) :=
    quasiIso_truncationGradedPieceToSingle K p
  letI : IsIso (DerivedCategory.Q.map (truncationGradedPieceToSingle K p)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  let eQ : DerivedCategory.Q.obj
      ((FilteredObject.gr (C := CochainComplex A ℤ) p).obj
        (canonicalTruncationFiltration K)) ≅
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor A (-p)).obj (K.homology (-p))) := by
    simpa only [neg_neg, CochainComplex.singleFunctor, CochainComplex.singleFunctors] using
      asIso (DerivedCategory.Q.map (truncationGradedPieceToSingle K p))
  let eH : K.homology (-p) ≅
      (DerivedCategory.homologyFunctor A (-p)).obj (DerivedCategory.Q.obj K) :=
    ((DerivedCategory.homologyFunctorFactors A (-p)).app K).symm
  exact eQ ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ A (-p)).app (K.homology (-p))).symm ≪≫
    (DerivedCategory.singleFunctor A (-p)).mapIso eH ≪≫
    ((DerivedCategory.singleFunctors A).shiftIso p (-p) 0 (by lia)).symm.app _

end CochainComplex
