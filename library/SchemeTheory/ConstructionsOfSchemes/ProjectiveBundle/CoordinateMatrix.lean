/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ProjectiveBundleCohomology.TopRowPullback
public import SchemeTheory.CohomologyOfSchemes.FundamentalGroup.DualSectionsInfinitesimal
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.HomogeneousCoordinates
public import SchemeTheory.Divisors.ZeroSchemeIdealSheaf
public import SchemeTheory.Schemes.Modules.UnitPair

/-!
# Morphisms of modules on the projective space given by a matrix

Let $\sigma \colon N \to E$ be a morphism of modules on the projective space over a scheme $S$ and
let $A$ be a two by two matrix of polynomials in the coordinates. We say that $\sigma$ is given by
$A$ if on each open subset $x_j \ne 0$ there are bases of $N$ and $E$ in which $\sigma$ is the
matrix $A$ at the coordinates $x_i/x_j$.

## Main definitions

* `DCAG.RelativeProj.HasCoordinateMatrix`: `σ` is given by `A`.

## Main results

* `DCAG.RelativeProj.HasCoordinateMatrix.dual`: the dual is given by the transposed matrix.
* `DCAG.RelativeProj.HasCoordinateMatrix.pullback_map_ne_zero`: a criterion for the pullback of
  `σ` not to be zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
  DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace DCAG.RelativeProj

variable {S T : Scheme.{u}} {I : Type u} [DecidableEq I]
  {N E : (projectiveBundle S (freeModule (T := S) I)).Modules}

/-- The value at `c` of a matrix of polynomials with integral coefficients. -/
def evalMatrix {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ))
    (c : I → R) :
    Matrix (Fin 2) (Fin 2) R := A.map (MvPolynomial.aeval c)

omit [DecidableEq I] in
/-- The value of the matrix is compatible with ring homomorphisms. -/
theorem map_evalMatrix {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)) (c : I → R) (i k : Fin 2) :
    φ (evalMatrix A c i k) = evalMatrix A (fun n ↦ φ (c n)) i k :=
  (MvPolynomial.map_aeval c φ (A i k)).trans (by
    simp only [evalMatrix, Matrix.map_apply, MvPolynomial.aeval_def]
    rw [RingHom.ext_int (φ.comp (algebraMap ℤ R)) (algebraMap ℤ R')]
    rfl)

/-- On each open subset $x_j \ne 0$ the morphism `σ` is given, in suitable bases, by the matrix `A`
at the coordinates $x_i/x_j$. -/
def HasCoordinateMatrix (σ : N ⟶ E) (A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)) : Prop :=
  ∀ (j : I) {T : Scheme.{u}} (f : T ⟶ projectiveBundle S (freeModule (T := S) I))
    (hf : Set.range f.base ⊆ coordinateOpen S j),
    ∃ (α : Scheme.unitPair T ≅ (Scheme.Modules.pullback f).obj N) (β : Scheme.unitPair T ≅
      (Scheme.Modules.pullback f).obj E),
      α.hom ≫ (Scheme.Modules.pullback f).map σ =
      Scheme.unitPairMap (evalMatrix A (affineCoordinate j f hf)) ≫ β.hom

variable {σ : N ⟶ E} {A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)}

omit [DecidableEq I] in
theorem evalMatrix_transpose {R : Type*} [CommRing R] (c : I → R) :
    evalMatrix A.transpose c = (evalMatrix A c).transpose := rfl

/-- The dual morphism is given by the transposed matrix. -/
theorem HasCoordinateMatrix.dual (hA : HasCoordinateMatrix σ A)
    (hN : SheafOfModules.IsFiniteLocallyFree.{u, u, u} N)
    (hE : SheafOfModules.IsFiniteLocallyFree.{u, u, u} E) :
    HasCoordinateMatrix (dualMap σ) A.transpose := by
  intro j T f hf
  obtain ⟨α, β, h⟩ := hA j f hf
  let eN := DCAG.FundamentalGroup.pullbackDualSheafIso f N hN
  let eE := DCAG.FundamentalGroup.pullbackDualSheafIso f E hE
  have hnat : (Scheme.Modules.pullback f).map (dualMap σ) ≫ eN.hom =
      eE.hom ≫ dualMap ((Scheme.Modules.pullback f).map σ) :=
    DCAG.AlgebraicGeometry.ProjectiveBundleCohomology.pullbackDualMap_naturality f σ
  refine ⟨Scheme.unitPairDualIso ≪≫ (dualMapIso β).symm ≪≫ eE.symm, Scheme.unitPairDualIso ≪≫
    (dualMapIso α).symm ≪≫ eN.symm, ?_⟩
  have h1 := congrArg dualMap h
  rw [dualMap_comp, dualMap_comp] at h1
  have h2 := Scheme.unitPairDualIso_hom_comp_dualMap_unitPairMap
      (evalMatrix A (affineCoordinate j f hf))
  rw [← evalMatrix_transpose] at h2
  simp only [Iso.trans_hom, Category.assoc]
  rw [← reassoc_of% h2]
  congr 1
  rw [← cancel_mono eN.hom]
  simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id, hnat,
    Iso.inv_hom_id_assoc]
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact h1

/-- The pullback of `σ` is not zero, if an entry of its matrix is not zero somewhere. -/
theorem HasCoordinateMatrix.pullback_map_ne_zero (hA : HasCoordinateMatrix σ A) {Y : Scheme.{u}}
    (q : Y ⟶ projectiveBundle S (freeModule (T := S) I)) (m : T ⟶ Y) (j : I)
    (hf : Set.range (m ≫ q).base ⊆ coordinateOpen S j) (r s : Fin 2)
    (h : evalMatrix A (affineCoordinate j (m ≫ q) hf) r s ≠ 0) :
    (Scheme.Modules.pullback q).map σ ≠ 0 := by
  intro h0
  obtain ⟨α, β, hαβ⟩ := hA j (m ≫ q) hf
  have h1 : (Scheme.Modules.pullback (m ≫ q)).map σ = 0 := by
    have := (Scheme.Modules.pullbackComp m q).hom.naturality σ
    rw [Functor.comp_map, h0, Functor.map_zero, zero_comp] at this
    exact ((Scheme.Modules.pullbackComp m q).app N).isIso_hom.epi_of_iso.left_cancellation _ _
      (this.symm.trans comp_zero.symm)
  rw [h1, comp_zero] at hαβ
  refine h (Scheme.eq_zero_of_unitPairMap_eq_zero ?_ r s)
  rw [← cancel_mono β.hom, zero_comp, ← hαβ]

/-- If the matrix has the entry $x_j$, then the pullback of `σ` to a scheme with a point over
$x_j \ne 0$ is not zero. -/
theorem HasCoordinateMatrix.pullback_map_ne_zero_of_mem (hA : HasCoordinateMatrix σ A)
    {Y : Scheme.{u}} (q : Y ⟶ projectiveBundle S (freeModule (T := S) I)) (y : Y) (j : I)
    (hy : q.base y ∈ coordinateOpen S j) (r s : Fin 2) (h : A r s = X j) :
    (Scheme.Modules.pullback q).map σ ≠ 0 := by
  let m : Spec (.of (Y.residueField y)) ⟶ Y := Y.fromSpecResidueField y
  have hf : Set.range (m ≫ q).base ⊆ coordinateOpen S j := by
    rintro _ ⟨t, rfl⟩
    have : (m ≫ q).base t = q.base y := congrArg q.base (Y.fromSpecResidueField_apply y t)
    rwa [this]
  have : Nontrivial Γ(Spec (.of (Y.residueField y)), ⊤) :=
    (Scheme.ΓSpecIso (.of (Y.residueField y))).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  refine hA.pullback_map_ne_zero q m j hf r s ?_
  rw [evalMatrix, Matrix.map_apply, h, aeval_X, affineCoordinate_self]
  exact one_ne_zero

end DCAG.RelativeProj
