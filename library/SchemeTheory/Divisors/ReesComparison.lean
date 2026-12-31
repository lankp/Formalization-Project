/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.DataIso
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp
public import SchemeTheory.Divisors.ReesSheafData

/-!
# The Rees algebra over an affine open

Let `I` be a quasi-coherent ideal sheaf on a scheme `X`. Over an affine open `U`, the graded ring of
sections of the sheaf `⨁ I ^ n` is the Rees algebra of the ideal `I(U)`. The relative `Proj` of the
sheaf is therefore the scheme glued from the `Proj` of these Rees algebras.

## Main definitions

* `AlgebraicGeometry.reesSectionRingEquiv`: the isomorphism of graded rings over an affine open.
* `AlgebraicGeometry.blowUpIso`: the isomorphism of the two blowups.

## Main results

* `AlgebraicGeometry.reesSectionGradedHom_comp_gradedSectionRestriction`: the isomorphisms commute
  with restriction.
* `AlgebraicGeometry.blowUpIso_hom_blowUpToBase`: the isomorphism of the blowups is one over `X`.

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
  DCAG.RelativeProj DCAG.Blowup

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-- The product of homogeneous sections in the graded ring is the product in the graded algebra. -/
theorem gradedMul_eq_algebraMul (U : s.base.Opens) (n m : ℕ)
    (a : s.sectionPieces U n) (b : s.sectionPieces U m) :
    (GradedMonoid.GMul.mul a b : s.sectionPieces U (n + m)) =
      (s.algebra.mul (n : ℤ) (m : ℤ)).app (op U) a b :=
  eq_of_heq ((sectionRingStructure s).mul_homogeneous U n m a b)

/-- The unit of the graded ring of sections is the unit of the graded algebra. -/
theorem gradedOne_eq_algebraOne (U : s.base.Opens) :
    (GradedMonoid.GOne.one : s.sectionPieces U 0) = s.algebra.one.eval (op U) :=
  (sectionRingStructure s).one_homogeneous U

/-- The map from the functions on `U` to the graded ring of sections sends `r` to `r • 1`. -/
theorem sectionRingBaseMap_eq_of_smul_one (U : s.base.Opens)
    (r : s.base.ringCatSheaf.obj.obj (op U)) :
    s.sectionRingBaseMap U r =
      DirectSum.of (s.sectionPieces U) 0 (r • s.algebra.one.eval (op U)) :=
  (sectionRingStructure s).baseMap_apply U r

/-- The map from the functions on `U` to the degree-zero part is the map to the graded ring of
sections. -/
theorem coe_sectionRingZeroMap_eq_baseMap (U : s.base.Opens) (r : Γ(s.base, U)) :
    (((sectionRingZeroMap s U).hom r : ↥(s.sectionRingGrading U 0)) : s.sectionRing U) =
      s.sectionRingBaseMap U r := by
  change ((GradedRing.projZeroRingHom' (s.sectionRingGrading U)
    (s.sectionRingBaseMap U r) : s.sectionRing U)) = _
  rw [GradedRing.projZeroRingHom'_apply_coe _
    (⟨s.sectionRingBaseMap U r, sectionRingBaseMap_mem_zero s U r⟩ : s.sectionRingGrading U 0)]

end DCAG.RelativeProj.Situation

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-! ### The degree-`n` identifications -/

/-- The sections of the degree-`n` part of the Rees algebra over an affine open `U` are `I(U) ^ n`.
-/
def reesPieceEquiv (U : X.affineOpens) (n : ℕ) :
    (reesSituation I).sectionPieces U.1 n ≃+ ↥(I.ideal U ^ n) :=
  (reesAlgebraData I).pieceEquiv (n : ℤ) (Int.natCast_nonneg n) U

/-- `reesPieceEquiv` is multiplicative. -/
theorem coe_reesPieceEquiv_mul (U : X.affineOpens) (n m : ℕ)
    (a : (reesSituation I).sectionPieces U.1 n) (b : (reesSituation I).sectionPieces U.1 m) :
    ((reesPieceEquiv I U (n + m)
        (((reesSituation I).algebra.mul (n : ℤ) (m : ℤ)).app (op U.1) a b) : Γ(X, U.1))) =
      (reesPieceEquiv I U n a : Γ(X, U.1)) * (reesPieceEquiv I U m b : Γ(X, U.1)) :=
  (reesAlgebraData I).pieceEquiv_mul (n : ℤ) (m : ℤ) (Int.natCast_nonneg n)
    (Int.natCast_nonneg m) U a b

/-- `reesPieceEquiv` sends the unit to `1`. -/
theorem coe_reesPieceEquiv_one (U : X.affineOpens) :
    ((reesPieceEquiv I U 0 ((reesSituation I).algebra.one.eval (op U.1)) : Γ(X, U.1))) = 1 :=
  (reesAlgebraData I).pieceEquiv_one U

/-- `reesPieceEquiv` commutes with restriction. -/
theorem coe_reesPieceEquiv_restrict (U V : X.affineOpens) (h : U.1 ≤ V.1) (n : ℕ)
    (a : (reesSituation I).sectionPieces V.1 n) :
    ((reesPieceEquiv I U n
        (((reesSituation I).algebra.piece (n : ℤ)).val.map (homOfLE h).op a) : Γ(X, U.1))) =
      X.presheaf.map (homOfLE h).op (reesPieceEquiv I V n a : Γ(X, V.1)) :=
  (reesAlgebraData I).pieceEquiv_restrict (n : ℤ) (Int.natCast_nonneg n) U V h a

/-- `reesPieceEquiv` is linear over the functions on `U`. -/
theorem coe_reesPieceEquiv_smul (U : X.affineOpens) (n : ℕ)
    (r : X.ringCatSheaf.obj.obj (op U.1)) (a : (reesSituation I).sectionPieces U.1 n) :
    ((reesPieceEquiv I U n (r • a) : Γ(X, U.1))) =
      (show Γ(X, U.1) from r) * (reesPieceEquiv I U n a : Γ(X, U.1)) :=
  (reesAlgebraData I).pieceEquiv_smul (n : ℤ) (Int.natCast_nonneg n) U r a

/-! ### The comparison of graded rings over an affine open -/

/-- The sections of the degree-`n` part over an affine open `U` are the degree-`n` part of the Rees
algebra of `I(U)`. -/
def reesGradedPieceEquiv (U : X.affineOpens) (n : ℕ) :
    (reesSituation I).sectionPieces U.1 n ≃+ ↥(reesGrading (I.ideal U) n) :=
  (reesPieceEquiv I U n).trans (reesGradingEquivPow (I.ideal U) n).toAddEquiv

/-- A section of degree `n` with value `a` in `I(U) ^ n` corresponds to `a t ^ n`. -/
theorem coe_reesGradedPieceEquiv (U : X.affineOpens) (n : ℕ)
    (a : (reesSituation I).sectionPieces U.1 n) :
    (((reesGradedPieceEquiv I U n a : ↥(reesGrading (I.ideal U) n)) :
        ↥(reesAlgebra (I.ideal U))) : Polynomial Γ(X, U.1)) =
      Polynomial.monomial n (reesPieceEquiv I U n a : Γ(X, U.1)) :=
  coe_reesGradingEquivPow (I.ideal U) _

/-- The map from the sections of degree `n` to the Rees algebra of `I(U)`. -/
def reesToPieceHom (U : X.affineOpens) (n : ℕ) :
    (reesSituation I).sectionPieces U.1 n →+ ↥(reesAlgebra (I.ideal U)) where
  toFun a :=
    ((reesGradedPieceEquiv I U n a : ↥(reesGrading (I.ideal U) n)) : ↥(reesAlgebra (I.ideal U)))
  map_zero' := by simp
  map_add' a b := by simp

/-- The map from the graded ring of sections to the Rees algebra of `I(U)`. -/
def reesSectionToAddHom (U : X.affineOpens) :
    (reesSituation I).sectionRing U.1 →+ ↥(reesAlgebra (I.ideal U)) :=
  DirectSum.toAddMonoid (reesToPieceHom I U)

/-- The value of `reesSectionToAddHom` on a homogeneous section. -/
theorem reesSectionToAddHom_of (U : X.affineOpens) (n : ℕ)
    (a : (reesSituation I).sectionPieces U.1 n) :
    reesSectionToAddHom I U (DirectSum.of ((reesSituation I).sectionPieces U.1) n a) =
      ((reesGradedPieceEquiv I U n a : ↥(reesGrading (I.ideal U) n)) :
        ↥(reesAlgebra (I.ideal U))) :=
  DirectSum.toAddMonoid_of (reesToPieceHom I U) n a

/-- `reesSectionToAddHom` sends a section of degree `n` with value `a` to `a t ^ n`. -/
theorem coe_reesSectionToAddHom_of (U : X.affineOpens) (n : ℕ)
    (a : (reesSituation I).sectionPieces U.1 n) :
    ((reesSectionToAddHom I U (DirectSum.of ((reesSituation I).sectionPieces U.1) n a) :
        ↥(reesAlgebra (I.ideal U))) : Polynomial Γ(X, U.1)) =
      Polynomial.monomial n (reesPieceEquiv I U n a : Γ(X, U.1)) := by
  rw [reesSectionToAddHom_of, coe_reesGradedPieceEquiv]

/-- The map from the degree-`n` part of the Rees algebra of `I(U)` to the graded ring of sections.
-/
def reesFromPieceHom (U : X.affineOpens) (n : ℕ) :
    ↥(reesGrading (I.ideal U) n) →+ (reesSituation I).sectionRing U.1 :=
  (DirectSum.of ((reesSituation I).sectionPieces U.1) n).comp
    (reesGradedPieceEquiv I U n).symm.toAddMonoidHom

/-- The map from the Rees algebra of `I(U)` to the graded ring of sections. -/
def reesSectionFromAddHom (U : X.affineOpens) :
    ↥(reesAlgebra (I.ideal U)) →+ (reesSituation I).sectionRing U.1 :=
  (DirectSum.toAddMonoid (reesFromPieceHom I U)).comp
    (DirectSum.decomposeAddEquiv (reesGrading (I.ideal U))).toAddMonoidHom

/-- `reesSectionFromAddHom` is a left inverse of `reesSectionToAddHom`. -/
theorem reesSectionFromAddHom_comp_toAddHom (U : X.affineOpens) :
    (reesSectionFromAddHom I U).comp (reesSectionToAddHom I U) = AddMonoidHom.id _ := by
  refine DirectSum.addHom_ext fun n a ↦ ?_
  rw [AddMonoidHom.comp_apply, reesSectionToAddHom_of, AddMonoidHom.id_apply]
  change DirectSum.toAddMonoid (reesFromPieceHom I U)
    (DirectSum.decompose (reesGrading (I.ideal U))
      ((reesGradedPieceEquiv I U n a : ↥(reesGrading (I.ideal U) n)) :
        ↥(reesAlgebra (I.ideal U)))) = _
  rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]
  change DirectSum.of ((reesSituation I).sectionPieces U.1) n
    ((reesGradedPieceEquiv I U n).symm (reesGradedPieceEquiv I U n a)) = _
  rw [AddEquiv.symm_apply_apply]

/-- `reesSectionFromAddHom` is a right inverse of `reesSectionToAddHom`. -/
theorem reesSectionToAddHom_comp_fromAddHom (U : X.affineOpens) :
    (reesSectionToAddHom I U).comp (reesSectionFromAddHom I U) = AddMonoidHom.id _ := by
  have key : (reesSectionToAddHom I U).comp (DirectSum.toAddMonoid (reesFromPieceHom I U)) =
      (DirectSum.decomposeAddEquiv (reesGrading (I.ideal U))).symm.toAddMonoidHom := by
    refine DirectSum.addHom_ext fun n y ↦ ?_
    rw [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
    change reesSectionToAddHom I U (DirectSum.of ((reesSituation I).sectionPieces U.1) n
      ((reesGradedPieceEquiv I U n).symm y)) = _
    refine Eq.trans ?_ (DirectSum.decompose_symm_of (reesGrading (I.ideal U)) y).symm
    rw [reesSectionToAddHom_of, AddEquiv.apply_symm_apply]
  have hassoc : (reesSectionToAddHom I U).comp (reesSectionFromAddHom I U) =
      ((reesSectionToAddHom I U).comp (DirectSum.toAddMonoid (reesFromPieceHom I U))).comp
        (DirectSum.decomposeAddEquiv (reesGrading (I.ideal U))).toAddMonoidHom :=
    (AddMonoidHom.comp_assoc (DirectSum.decomposeAddEquiv (reesGrading (I.ideal U))).toAddMonoidHom
      (DirectSum.toAddMonoid (reesFromPieceHom I U)) (reesSectionToAddHom I U)).symm
  refine hassoc.trans (Eq.trans (congrArg (fun k : (_ →+ ↥(reesAlgebra (I.ideal U))) ↦
    k.comp (DirectSum.decomposeAddEquiv (reesGrading (I.ideal U))).toAddMonoidHom) key) ?_)
  exact AddMonoidHom.ext fun f ↦
    (DirectSum.decomposeAddEquiv (reesGrading (I.ideal U))).symm_apply_apply f

/-- `reesSectionToAddHom` is multiplicative. -/
theorem reesSectionToAddHom_map_mul (U : X.affineOpens) :
    ∀ x y : (reesSituation I).sectionRing U.1, reesSectionToAddHom I U (x * y) =
      reesSectionToAddHom I U x * reesSectionToAddHom I U y := by
  rw [(reesSectionToAddHom I U).map_mul_iff]
  refine DirectSum.addHom_ext' fun n ↦ AddMonoidHom.ext fun a ↦ ?_
  refine DirectSum.addHom_ext' fun m ↦ AddMonoidHom.ext fun b ↦ ?_
  change reesSectionToAddHom I U (DirectSum.of ((reesSituation I).sectionPieces U.1) n a *
      DirectSum.of ((reesSituation I).sectionPieces U.1) m b) =
    reesSectionToAddHom I U (DirectSum.of ((reesSituation I).sectionPieces U.1) n a) *
      reesSectionToAddHom I U (DirectSum.of ((reesSituation I).sectionPieces U.1) m b)
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul, DirectSum.of_mul_of, Situation.gradedMul_eq_algebraMul,
    coe_reesSectionToAddHom_of, coe_reesSectionToAddHom_of, coe_reesSectionToAddHom_of,
    coe_reesPieceEquiv_mul, Polynomial.monomial_mul_monomial]

/-- The graded ring of sections of the Rees algebra over an affine open `U` is the Rees algebra of
`I(U)`. -/
def reesSectionRingEquiv (U : X.affineOpens) :
    (reesSituation I).sectionRing U.1 ≃+* ↥(reesAlgebra (I.ideal U)) where
  toFun := reesSectionToAddHom I U
  invFun := reesSectionFromAddHom I U
  left_inv x := DFunLike.congr_fun (reesSectionFromAddHom_comp_toAddHom I U) x
  right_inv f := DFunLike.congr_fun (reesSectionToAddHom_comp_fromAddHom I U) f
  map_add' := (reesSectionToAddHom I U).map_add
  map_mul' := reesSectionToAddHom_map_mul I U

/-- `reesSectionToAddHom` preserves degrees. -/
theorem reesSectionToAddHom_mem (U : X.affineOpens) (n : ℕ)
    {x : (reesSituation I).sectionRing U.1}
    (hx : x ∈ (reesSituation I).sectionRingGrading U.1 n) :
    reesSectionToAddHom I U x ∈ reesGrading (I.ideal U) n := by
  obtain ⟨a, rfl⟩ := hx
  rw [reesSectionToAddHom_of]
  exact (reesGradedPieceEquiv I U n a).2

/-- `reesSectionFromAddHom` preserves degrees. -/
theorem reesSectionFromAddHom_mem (U : X.affineOpens) (n : ℕ)
    {y : ↥(reesAlgebra (I.ideal U))} (hy : y ∈ reesGrading (I.ideal U) n) :
    reesSectionFromAddHom I U y ∈ (reesSituation I).sectionRingGrading U.1 n := by
  change DirectSum.toAddMonoid (reesFromPieceHom I U)
    (DirectSum.decompose (reesGrading (I.ideal U)) y) ∈
      (reesSituation I).sectionRingGrading U.1 n
  rw [DirectSum.decompose_of_mem _ hy, DirectSum.toAddMonoid_of]
  exact ⟨_, rfl⟩

/-- The isomorphism `reesSectionRingEquiv` as a homomorphism of graded rings. -/
def reesSectionGradedHom (U : X.affineOpens) :
    (reesSituation I).sectionRingGrading U.1 →+*ᵍ reesGrading (I.ideal U) where
  toRingHom := (reesSectionRingEquiv I U).toRingHom
  map_mem hx := reesSectionToAddHom_mem I U _ hx

/-- The inverse of `reesSectionRingEquiv` as a homomorphism of graded rings. -/
def reesSectionGradedHomInv (U : X.affineOpens) :
    reesGrading (I.ideal U) →+*ᵍ (reesSituation I).sectionRingGrading U.1 where
  toRingHom := (reesSectionRingEquiv I U).symm.toRingHom
  map_mem hy := reesSectionFromAddHom_mem I U _ hy

/-- The map `reesSectionGradedHom` is `reesSectionToAddHom`. -/
theorem reesSectionGradedHom_apply (U : X.affineOpens)
    (x : (reesSituation I).sectionRing U.1) :
    reesSectionGradedHom I U x = reesSectionToAddHom I U x := rfl

/-- `reesSectionGradedHom` sends a section of degree `n` with value `a` to `a t ^ n`. -/
theorem coe_reesSectionGradedHom_of (U : X.affineOpens) (n : ℕ)
    (a : (reesSituation I).sectionPieces U.1 n) :
    ((reesSectionGradedHom I U (DirectSum.of ((reesSituation I).sectionPieces U.1) n a) :
        ↥(reesAlgebra (I.ideal U))) : Polynomial Γ(X, U.1)) =
      Polynomial.monomial n (reesPieceEquiv I U n a : Γ(X, U.1)) := by
  rw [reesSectionGradedHom_apply, coe_reesSectionToAddHom_of]

/-! ### Naturality and the degree-zero identifications -/

/-- The value of `reesSectionGradedHom` on the restriction of a homogeneous section. -/
theorem coe_reesSectionGradedHom_restrict_of {U V : X.affineOpens} (h : U.1 ≤ V.1) (n : ℕ)
    (a : (reesSituation I).sectionPieces V.1 n) :
    ((reesSectionGradedHom I U ((reesSituation I).sectionRingRestrict U.1 V.1 h
          (DirectSum.of ((reesSituation I).sectionPieces V.1) n a)) :
        ↥(reesAlgebra (I.ideal U))) : Polynomial Γ(X, U.1)) =
      Polynomial.monomial n
        (X.presheaf.map (homOfLE h).op (reesPieceEquiv I V n a : Γ(X, V.1))) :=
  (congrArg (fun z ↦ ((reesSectionGradedHom I U z : ↥(reesAlgebra (I.ideal U))) :
      Polynomial Γ(X, U.1)))
      (Situation.gradedSectionRestriction_of (reesSituation I) U.1 V.1 h n a)).trans
    ((coe_reesSectionGradedHom_of I U n
        (((reesSituation I).algebra.piece (n : ℤ)).val.map (homOfLE h).op a)).trans
      (congrArg (Polynomial.monomial n) (coe_reesPieceEquiv_restrict I U V h n a)))

/-- The restriction of the value of `reesSectionGradedHom` on a homogeneous section. -/
theorem coe_reesRestrict_reesSectionGradedHom_of {U V : X.affineOpens} (h : U ≤ V) (n : ℕ)
    (a : (reesSituation I).sectionPieces V.1 n) :
    ((reesRestrict I h (reesSectionGradedHom I V
          (DirectSum.of ((reesSituation I).sectionPieces V.1) n a)) :
        ↥(reesAlgebra (I.ideal U))) : Polynomial Γ(X, U.1)) =
      Polynomial.monomial n ((sheafRestrict h).hom (reesPieceEquiv I V n a : Γ(X, V.1))) := by
  rw [coe_reesRestrict, coe_reesSectionGradedHom_of, Polynomial.map_monomial]

/-- The isomorphisms `reesSectionGradedHom` commute with restriction to a smaller affine open. -/
theorem reesSectionGradedHom_comp_gradedSectionRestriction {U V : X.affineOpens}
    (h : U ≤ V) :
    (reesSectionGradedHom I U).comp
        (Situation.gradedSectionRestriction (reesSituation I) U.1 V.1 h) =
      (reesRestrict I h).comp (reesSectionGradedHom I V) := by
  refine GradedRingHom.ext fun x ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n a =>
    exact Subtype.ext ((coe_reesSectionGradedHom_restrict_of I h n a).trans
      (coe_reesRestrict_reesSectionGradedHom_of I h n a).symm)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `reesSectionGradedHom` sends a function `r` on `U` to the constant polynomial `r`. -/
theorem coe_reesSectionGradedHom_baseMap (U : X.affineOpens)
    (r : X.ringCatSheaf.obj.obj (op U.1)) :
    ((reesSectionGradedHom I U ((reesSituation I).sectionRingBaseMap U.1 r) :
        ↥(reesAlgebra (I.ideal U))) : Polynomial Γ(X, U.1)) =
      Polynomial.C (show Γ(X, U.1) from r) := by
  rw [Situation.sectionRingBaseMap_eq_of_smul_one, coe_reesSectionGradedHom_of,
    coe_reesPieceEquiv_smul, coe_reesPieceEquiv_one, mul_one, Polynomial.monomial_zero_left]

/-- `reesSectionGradedHom` is compatible with the maps from the functions on `U` in degree zero. -/
theorem sectionRingZeroMap_comp_reesSectionGradedHom (U : X.affineOpens) :
    Situation.sectionRingZeroMap (reesSituation I) U.1 ≫
        CommRingCat.ofHom (reesSectionGradedHom I U).gradedZeroRingHom =
      reesBase I U := by
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext (Subtype.ext ?_))
  exact ((congrArg (fun z ↦ ((reesSectionGradedHom I U z : ↥(reesAlgebra (I.ideal U))) :
      Polynomial Γ(X, U.1)))
      (Situation.coe_sectionRingZeroMap_eq_baseMap (reesSituation I) U.1 r)).trans
    (coe_reesSectionGradedHom_baseMap I U r)).trans (coe_reesBase_apply I U r).symm

/-! ### The two blowups agree -/

/-- The graded rings of sections of the Rees algebra and the Rees algebras of the ideals `I(U)` give
isomorphic gluing data. -/
def reesDataIso :
    Data.Iso (Situation.chartData (reesSituation I)) (reesData I) where
  hom U := reesSectionGradedHom I U
  inv U := reesSectionGradedHomInv I U
  inv_comp_hom U := GradedRingHom.ext fun x ↦ (reesSectionRingEquiv I U).symm_apply_apply x
  hom_comp_inv U := GradedRingHom.ext fun y ↦ (reesSectionRingEquiv I U).apply_symm_apply y
  hom_comp_restrict h := reesSectionGradedHom_comp_gradedSectionRestriction I h
  base_comp_hom U := sectionRingZeroMap_comp_reesSectionGradedHom I U

/-- The relative `Proj` of the Rees algebra of `I` is the scheme glued from the `Proj` of the Rees
algebras of the ideals `I(U)`. -/
def blowUpIso : blowUp I ≅ DCAG.Blowup.blowUp I := (reesDataIso I).relativeProjIso

/-- `blowUpIso` is an isomorphism over `X`. -/
theorem blowUpIso_hom_blowUpToBase :
    (blowUpIso I).hom ≫ DCAG.Blowup.blowUpToBase I = blowUpToBase I :=
  (reesDataIso I).relativeProjIso_hom_toBase

end AlgebraicGeometry

end
