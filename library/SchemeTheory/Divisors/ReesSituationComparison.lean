/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesSituationComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.ExceptionalCartier
public import SchemeTheory.Divisors.ReesComparison

/-!
# Graded algebras isomorphic to the Rees algebra

Let `s` be a graded quasi-coherent algebra on a scheme, with sections `I(U) ^ n` in degree `n` over
every affine open `U`, compatibly with products, units and restriction. The relative `Proj` of `s`
is then the blowup in `I`. This applies to the Rees algebra `DCAG.Blowup.reesSituation` built from
the powers of `I`.

## Main definitions

* `DCAG.Blowup.ReesModel`: the identification of the sections of `s` with the powers of `I`.
* `DCAG.Blowup.ReesModel.relativeProjIso`: the relative `Proj` of `s` is the blowup.
* `DCAG.Blowup.reesSituationBlowUpIso`: the case of `DCAG.Blowup.reesSituation`.

## Main results

* `DCAG.Blowup.isCartierOver_relativeProjToBase_reesSituation`: the exceptional divisor of the
  relative `Proj` is an effective Cartier divisor.

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DCAG.RelativeProj

universe u

namespace DCAG.Blowup

/-! ### Reductions used throughout -/

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Two homogeneous sections of the Rees algebra are equal if their values in `Γ(X, U)` are. -/
theorem reesPiece_ext (U : X.affineOpens) (n : ℕ)
    {x y : (AlgebraicGeometry.reesSituation I).sectionPieces U.1 n}
    (h : (AlgebraicGeometry.reesPieceEquiv I U n x : Γ(X, U.1)) =
      (AlgebraicGeometry.reesPieceEquiv I U n y : Γ(X, U.1))) : x = y :=
  (AlgebraicGeometry.reesPieceEquiv I U n).injective (Subtype.ext h)

/-! ### Situations realizing the Rees algebra -/

/-- An identification of the sections of a graded algebra `s` over every affine open `U` with the
powers of `I(U)`, compatible with products, units, restriction and the functions on `U`. -/
public structure ReesModel (s : Situation.{u}) (I : s.base.IdealSheafData) where
  /-- The degree-`n` sections over an affine open `U` are `I(U)ⁿ`. -/
  pieceEquiv (U : s.base.affineOpens) (n : ℕ) : s.sectionPieces U.1 n ≃+ ↥(I.ideal U ^ n)
  /-- The identification is multiplicative. -/
  coe_pieceEquiv_mul (U : s.base.affineOpens) (n m : ℕ) (a : s.sectionPieces U.1 n)
      (b : s.sectionPieces U.1 m) :
    ((pieceEquiv U (n + m) ((s.algebra.mul (n : ℤ) (m : ℤ)).app (op U.1) a b)) :
      Γ(s.base, U.1)) =
      (pieceEquiv U n a : Γ(s.base, U.1)) * (pieceEquiv U m b : Γ(s.base, U.1))
  /-- The identification in degree zero sends the unit section to `1`. -/
  coe_pieceEquiv_one (U : s.base.affineOpens) :
    ((pieceEquiv U 0 (s.algebra.one.eval (op U.1))) : Γ(s.base, U.1)) = 1
  /-- The identification commutes with restriction. -/
  coe_pieceEquiv_restrict (U V : s.base.affineOpens) (h : U.1 ≤ V.1) (n : ℕ)
      (a : s.sectionPieces V.1 n) :
    ((pieceEquiv U n ((s.algebra.piece (n : ℤ)).val.map (homOfLE h).op a)) : Γ(s.base, U.1)) =
      s.base.presheaf.map (homOfLE h).op (pieceEquiv V n a : Γ(s.base, V.1))
  /-- The identification is compatible with the action of the base. -/
  coe_pieceEquiv_smul (U : s.base.affineOpens) (n : ℕ)
      (r : s.base.ringCatSheaf.obj.obj (op U.1)) (a : s.sectionPieces U.1 n) :
    ((pieceEquiv U n (r • a)) : Γ(s.base, U.1)) =
      (show Γ(s.base, U.1) from r) * (pieceEquiv U n a : Γ(s.base, U.1))

namespace ReesModel

variable {s : Situation.{u}} {J : s.base.IdealSheafData} (m : ReesModel s J)

/-! ### The degreewise comparison -/

/-- The sections of degree `n` of `s` over an affine open are those of the Rees algebra. -/
def compare (U : s.base.affineOpens) (n : ℕ) :
    s.sectionPieces U.1 n ≃+ (AlgebraicGeometry.reesSituation J).sectionPieces U.1 n :=
  (m.pieceEquiv U n).trans (AlgebraicGeometry.reesPieceEquiv J U n).symm

/-- `compare` preserves the values in `Γ(X, U)`. -/
theorem coe_reesPieceEquiv_compare (U : s.base.affineOpens) (n : ℕ)
    (a : s.sectionPieces U.1 n) :
    ((AlgebraicGeometry.reesPieceEquiv J U n (m.compare U n a)) : Γ(s.base, U.1)) =
      (m.pieceEquiv U n a : Γ(s.base, U.1)) := by
  change ((AlgebraicGeometry.reesPieceEquiv J U n
    ((AlgebraicGeometry.reesPieceEquiv J U n).symm (m.pieceEquiv U n a))) :
      Γ(s.base, U.1)) = _
  rw [AddEquiv.apply_symm_apply]

/-- `compare` is multiplicative. -/
theorem compare_mul (U : s.base.affineOpens) (n p : ℕ) (a : s.sectionPieces U.1 n)
    (b : s.sectionPieces U.1 p) :
    m.compare U (n + p) ((s.algebra.mul (n : ℤ) (p : ℤ)).app (op U.1) a b) =
      ((AlgebraicGeometry.reesSituation J).algebra.mul (n : ℤ) (p : ℤ)).app (op U.1)
        (m.compare U n a) (m.compare U p b) := by
  refine reesPiece_ext J U (n + p) (Eq.trans ?_
    (AlgebraicGeometry.coe_reesPieceEquiv_mul J U n p (m.compare U n a) (m.compare U p b)).symm)
  rw [m.coe_reesPieceEquiv_compare, m.coe_pieceEquiv_mul, m.coe_reesPieceEquiv_compare,
    m.coe_reesPieceEquiv_compare]

/-- `compare` preserves the unit. -/
theorem compare_one (U : s.base.affineOpens) :
    m.compare U 0 (s.algebra.one.eval (op U.1)) =
      (AlgebraicGeometry.reesSituation J).algebra.one.eval (op U.1) := by
  refine reesPiece_ext J U 0
    (Eq.trans ?_ (AlgebraicGeometry.coe_reesPieceEquiv_one J U).symm)
  rw [m.coe_reesPieceEquiv_compare, m.coe_pieceEquiv_one]

/-- `compare` commutes with restriction. -/
theorem compare_restrict (U V : s.base.affineOpens) (h : U.1 ≤ V.1) (n : ℕ)
    (a : s.sectionPieces V.1 n) :
    m.compare U n ((s.algebra.piece (n : ℤ)).val.map (homOfLE h).op a) =
      ((AlgebraicGeometry.reesSituation J).algebra.piece (n : ℤ)).val.map (homOfLE h).op
        (m.compare V n a) := by
  refine reesPiece_ext J U n (Eq.trans ?_
    (AlgebraicGeometry.coe_reesPieceEquiv_restrict J U V h n (m.compare V n a)).symm)
  rw [m.coe_reesPieceEquiv_compare U n ((s.algebra.piece (n : ℤ)).val.map (homOfLE h).op a),
    m.coe_pieceEquiv_restrict U V h n a, m.coe_reesPieceEquiv_compare V n a]

/-- `compare` is linear over the functions on `U`. -/
theorem compare_smul (U : s.base.affineOpens) (n : ℕ)
    (r : s.base.ringCatSheaf.obj.obj (op U.1)) (a : s.sectionPieces U.1 n) :
    m.compare U n (r • a) = r • m.compare U n a := by
  refine reesPiece_ext J U n (Eq.trans ?_
    (AlgebraicGeometry.coe_reesPieceEquiv_smul J U n r (m.compare U n a)).symm)
  rw [m.coe_reesPieceEquiv_compare, m.coe_pieceEquiv_smul, m.coe_reesPieceEquiv_compare]

/-- `compare` preserves the unit of the graded ring of sections. -/
theorem compare_gradedOne (U : s.base.affineOpens) :
    m.compare U 0 (GradedMonoid.GOne.one : s.sectionPieces U.1 0) =
      (GradedMonoid.GOne.one : (AlgebraicGeometry.reesSituation J).sectionPieces U.1 0) := by
  rw [Situation.gradedOne_eq_algebraOne s U.1,
    Situation.gradedOne_eq_algebraOne (AlgebraicGeometry.reesSituation J) U.1]
  exact m.compare_one U

/-- `compare` preserves products in the graded ring of sections. -/
theorem compare_gradedMul (U : s.base.affineOpens) {n p : ℕ}
    (a : s.sectionPieces U.1 n) (b : s.sectionPieces U.1 p) :
    m.compare U (n + p) (GradedMonoid.GMul.mul a b) =
      GradedMonoid.GMul.mul (m.compare U n a) (m.compare U p b) := by
  rw [Situation.gradedMul_eq_algebraMul s U.1 n p a b,
    Situation.gradedMul_eq_algebraMul (AlgebraicGeometry.reesSituation J) U.1 n p
      (m.compare U n a) (m.compare U p b)]
  exact m.compare_mul U n p a b

/-! ### The comparison of graded section rings over an affine open -/

/-- The homomorphism from the graded ring of sections of `s` to that of the Rees algebra. -/
def sectionHom (U : s.base.affineOpens) :
    s.sectionRing U.1 →+* (AlgebraicGeometry.reesSituation J).sectionRing U.1 :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) n).comp
      (m.compare U n).toAddMonoidHom)
    (by
      change DirectSum.of ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) 0
        (m.compare U 0 GradedMonoid.GOne.one) = 1
      rw [m.compare_gradedOne, DirectSum.one_def])
    (fun {n p} a b ↦ by
      change DirectSum.of ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) (n + p)
          (m.compare U (n + p) (GradedMonoid.GMul.mul a b)) =
        DirectSum.of ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) n
            (m.compare U n a) *
          DirectSum.of ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) p
            (m.compare U p b)
      rw [m.compare_gradedMul, DirectSum.of_mul_of])

/-- The value of `sectionHom` on a homogeneous section. -/
theorem sectionHom_of (U : s.base.affineOpens) (n : ℕ) (a : s.sectionPieces U.1 n) :
    m.sectionHom U (DirectSum.of (s.sectionPieces U.1) n a) =
      DirectSum.of ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) n
        (m.compare U n a) :=
  DirectSum.toSemiring_of _ _ _ n a

/-- The inverse of `sectionHom`, as an additive map. -/
def sectionInv (U : s.base.affineOpens) :
    (AlgebraicGeometry.reesSituation J).sectionRing U.1 →+ s.sectionRing U.1 :=
  DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (s.sectionPieces U.1) n).comp (m.compare U n).symm.toAddMonoidHom

/-- The value of `sectionInv` on a homogeneous section. -/
theorem sectionInv_of (U : s.base.affineOpens) (n : ℕ)
    (a : (AlgebraicGeometry.reesSituation J).sectionPieces U.1 n) :
    m.sectionInv U (DirectSum.of ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) n a) =
      DirectSum.of (s.sectionPieces U.1) n ((m.compare U n).symm a) :=
  DirectSum.toAddMonoid_of _ n a

/-- If `f ∘ g` fixes the homogeneous elements of a direct sum, then it is the identity. -/
private theorem comp_apply_eq_self_of_of {ι : Type*} [DecidableEq ι] {β γ : ι → Type*}
    [∀ i, AddCommMonoid (β i)] [∀ i, AddCommMonoid (γ i)] (f : DirectSum ι γ →+ DirectSum ι β)
    (g : DirectSum ι β →+ DirectSum ι γ)
    (h : ∀ i a, f (g (DirectSum.of β i a)) = DirectSum.of β i a) (x : DirectSum ι β) :
    f (g x) = x :=
  DFunLike.congr_fun (DirectSum.addHom_ext (f := f.comp g) (g := AddMonoidHom.id _) h) x

/-- `sectionInv` is a left inverse of `sectionHom`. -/
theorem sectionInv_sectionHom (U : s.base.affineOpens) (x : s.sectionRing U.1) :
    m.sectionInv U (m.sectionHom U x) = x :=
  comp_apply_eq_self_of_of (m.sectionInv U) (m.sectionHom U).toAddMonoidHom
    (fun n a ↦ by simp [m.sectionHom_of, m.sectionInv_of]) x

/-- `sectionInv` is a right inverse of `sectionHom`. -/
theorem sectionHom_sectionInv (U : s.base.affineOpens)
    (y : (AlgebraicGeometry.reesSituation J).sectionRing U.1) :
    m.sectionHom U (m.sectionInv U y) = y :=
  comp_apply_eq_self_of_of (m.sectionHom U).toAddMonoidHom (m.sectionInv U)
    (fun n a ↦ by simp [m.sectionHom_of, m.sectionInv_of]) y

/-- The graded rings of sections of `s` and of the Rees algebra over an affine open are isomorphic.
-/
def sectionRingEquiv (U : s.base.affineOpens) :
    s.sectionRing U.1 ≃+* (AlgebraicGeometry.reesSituation J).sectionRing U.1 where
  toFun := m.sectionHom U
  invFun := m.sectionInv U
  left_inv := m.sectionInv_sectionHom U
  right_inv := m.sectionHom_sectionInv U
  map_add' := (m.sectionHom U).map_add
  map_mul' := (m.sectionHom U).map_mul

/-- `sectionHom` preserves degrees. -/
theorem sectionHom_mem (U : s.base.affineOpens) (n : ℕ) {x : s.sectionRing U.1}
    (hx : x ∈ s.sectionRingGrading U.1 n) :
    m.sectionHom U x ∈ (AlgebraicGeometry.reesSituation J).sectionRingGrading U.1 n := by
  obtain ⟨a, rfl⟩ := hx
  rw [m.sectionHom_of]
  exact ⟨_, rfl⟩

/-- `sectionInv` preserves degrees. -/
theorem sectionInv_mem (U : s.base.affineOpens) (n : ℕ)
    {y : (AlgebraicGeometry.reesSituation J).sectionRing U.1}
    (hy : y ∈ (AlgebraicGeometry.reesSituation J).sectionRingGrading U.1 n) :
    m.sectionInv U y ∈ s.sectionRingGrading U.1 n := by
  obtain ⟨a, rfl⟩ := hy
  rw [m.sectionInv_of]
  exact ⟨_, rfl⟩

/-- `sectionHom` as a homomorphism of graded rings. -/
def sectionGradedHom (U : s.base.affineOpens) :
    s.sectionRingGrading U.1 →+*ᵍ (AlgebraicGeometry.reesSituation J).sectionRingGrading U.1 where
  toRingHom := m.sectionHom U
  map_mem hx := m.sectionHom_mem U _ hx

/-- The inverse of `sectionGradedHom`. -/
def sectionGradedHomInv (U : s.base.affineOpens) :
    (AlgebraicGeometry.reesSituation J).sectionRingGrading U.1 →+*ᵍ s.sectionRingGrading U.1 where
  toRingHom := (m.sectionRingEquiv U).symm.toRingHom
  map_mem hy := m.sectionInv_mem U _ hy

/-! ### Naturality and the degree-zero identifications -/

/-- The homomorphisms `sectionGradedHom` commute with restriction to a smaller affine open. -/
theorem sectionGradedHom_comp_restrict {U V : s.base.affineOpens} (h : U ≤ V) :
    (m.sectionGradedHom U).comp (Situation.gradedSectionRestriction s U.1 V.1 h) =
      (Situation.gradedSectionRestriction (AlgebraicGeometry.reesSituation J) U.1 V.1 h).comp
        (m.sectionGradedHom V) := by
  refine GradedRingHom.ext fun x ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of n a =>
    exact (congrArg (m.sectionHom U)
        (Situation.gradedSectionRestriction_of s U.1 V.1 h n a)).trans <|
      (m.sectionHom_of U n _).trans <|
        (congrArg (DirectSum.of ((AlgebraicGeometry.reesSituation J).sectionPieces U.1) n)
          (m.compare_restrict U V h n a)).trans <|
        ((congrArg (Situation.gradedSectionRestriction (AlgebraicGeometry.reesSituation J)
            U.1 V.1 h) (m.sectionHom_of V n a)).trans
          (Situation.gradedSectionRestriction_of (AlgebraicGeometry.reesSituation J)
            U.1 V.1 h n (m.compare V n a))).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- `sectionHom` is compatible with the maps from the functions on `U`. -/
theorem sectionHom_sectionRingBaseMap (U : s.base.affineOpens)
    (r : s.base.ringCatSheaf.obj.obj (op U.1)) :
    m.sectionHom U (s.sectionRingBaseMap U.1 r) =
      (AlgebraicGeometry.reesSituation J).sectionRingBaseMap U.1 r := by
  rw [Situation.sectionRingBaseMap_eq_of_smul_one s U.1 r, m.sectionHom_of, m.compare_smul,
    m.compare_one,
    Situation.sectionRingBaseMap_eq_of_smul_one (AlgebraicGeometry.reesSituation J) U.1 r]

/-- `sectionGradedHom` is compatible with the maps from the functions on `U` in degree zero. -/
theorem sectionRingZeroMap_comp_sectionGradedHom (U : s.base.affineOpens) :
    Situation.sectionRingZeroMap s U.1 ≫
        CommRingCat.ofHom (m.sectionGradedHom U).gradedZeroRingHom =
      Situation.sectionRingZeroMap (AlgebraicGeometry.reesSituation J) U.1 := by
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ Subtype.ext ?_)
  change m.sectionHom U (((Situation.sectionRingZeroMap s U.1).hom r :
        ↥(s.sectionRingGrading U.1 0)) : s.sectionRing U.1) =
    (((Situation.sectionRingZeroMap (AlgebraicGeometry.reesSituation J) U.1).hom r :
      ↥((AlgebraicGeometry.reesSituation J).sectionRingGrading U.1 0)) :
      (AlgebraicGeometry.reesSituation J).sectionRing U.1)
  rw [Situation.coe_sectionRingZeroMap_eq_baseMap, Situation.coe_sectionRingZeroMap_eq_baseMap]
  exact m.sectionHom_sectionRingBaseMap U r

/-! ### The two relative `Proj`s agree -/

/-- The gluing data of the relative `Proj` of `s` and of the Rees algebra are isomorphic. -/
def dataIso :
    Data.Iso (Situation.chartData s)
      (Situation.chartData (AlgebraicGeometry.reesSituation J)) where
  hom U := m.sectionGradedHom U
  inv U := m.sectionGradedHomInv U
  inv_comp_hom U := GradedRingHom.ext fun x ↦ m.sectionInv_sectionHom U x
  hom_comp_inv U := GradedRingHom.ext fun y ↦ m.sectionHom_sectionInv U y
  hom_comp_restrict h := m.sectionGradedHom_comp_restrict h
  base_comp_hom U := m.sectionRingZeroMap_comp_sectionGradedHom U

/-- The relative `Proj` of `s` is the blowup in `I`. -/
def relativeProjIso : s.relativeProj ≅ AlgebraicGeometry.blowUp J :=
  m.dataIso.relativeProjIso

/-- `relativeProjIso` is an isomorphism over the base. -/
theorem relativeProjIso_hom_toBase :
    m.relativeProjIso.hom ≫ AlgebraicGeometry.blowUpToBase J = s.relativeProjToBase :=
  m.dataIso.relativeProjIso_hom_toBase

end ReesModel

/-! ### The explicitly built Rees algebra sheaf is such a model -/

/-- The sections of `DCAG.Blowup.reesSituation` are the powers of `I`. -/
def reesSituationModel : ReesModel (DCAG.Blowup.reesSituation I) I where
  pieceEquiv U n := (DCAG.Blowup.reesAlgebraData I).pieceEquiv (n : ℤ) (Int.natCast_nonneg n) U
  coe_pieceEquiv_mul U n p a b :=
    (DCAG.Blowup.reesAlgebraData I).pieceEquiv_mul (n : ℤ) (p : ℤ) (Int.natCast_nonneg n)
      (Int.natCast_nonneg p) U a b
  coe_pieceEquiv_one U := (DCAG.Blowup.reesAlgebraData I).pieceEquiv_one U
  coe_pieceEquiv_restrict U V h n a :=
    (DCAG.Blowup.reesAlgebraData I).pieceEquiv_restrict (n : ℤ) (Int.natCast_nonneg n) U V h a
  coe_pieceEquiv_smul U n r a :=
    (DCAG.Blowup.reesAlgebraData I).pieceEquiv_smul (n : ℤ) (Int.natCast_nonneg n) U r a

/-- The relative `Proj` of `DCAG.Blowup.reesSituation` is the blowup. -/
def reesSituationBlowUpIso :
    (DCAG.Blowup.reesSituation I).relativeProj ≅ AlgebraicGeometry.blowUp I :=
  (reesSituationModel I).relativeProjIso

/-- `reesSituationBlowUpIso` is an isomorphism over `X`. -/
theorem reesSituationBlowUpIso_hom_blowUpToBase :
    (reesSituationBlowUpIso I).hom ≫ AlgebraicGeometry.blowUpToBase I =
      (DCAG.Blowup.reesSituation I).relativeProjToBase :=
  (reesSituationModel I).relativeProjIso_hom_toBase

/-! ### The exceptional divisor of the explicitly built model -/

/-- The inverse image of `I` on the relative `Proj` of `DCAG.Blowup.reesSituation` is an effective
Cartier divisor. -/
theorem isCartierOver_relativeProjToBase_reesSituation :
    DCAG.Blowup.IsCartierOver I
      (Over.mk (Situation.relativeProjToBase (DCAG.Blowup.reesSituation I))) := by
  change DCAG.Divisors.IsEffectiveCartierDivisor
    (I.comap (Situation.relativeProjToBase (DCAG.Blowup.reesSituation I)))
  rw [← reesSituationBlowUpIso_hom_blowUpToBase I, Scheme.IdealSheafData.comap_comp]
  exact DCAG.Divisors.isPullbackDefined_of_flat (reesSituationBlowUpIso I).hom
    (I.comap (AlgebraicGeometry.blowUpToBase I))
    (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I)

end DCAG.Blowup

end
