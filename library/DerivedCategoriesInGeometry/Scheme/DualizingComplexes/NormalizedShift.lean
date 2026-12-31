/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/NormalizedShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.FiniteInjectiveDimension
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Normalized
public import Preliminaries.MoreOnAlgebra.Dualizing.OverField
public import Preliminaries.MoreOnAlgebra.Dualizing.ResidueFieldShift
public import Preliminaries.MoreOnAlgebra.HomComplex.Linear

/-!
# Shifts of dualizing complexes

A shift of a dualizing complex is a dualizing complex. Over a Noetherian local ring exactly one
shift of a dualizing complex is normalized.

## Main results

* `Dualizing.isDualizingComplex_shift`: a shift of a dualizing complex is dualizing.
* `Dualizing.exists_isNormalizedDualizingComplex_shift`: some shift is normalized.
* `Dualizing.isNormalizedDualizingComplex_shift_iff_eq`: this shift is unique.

## References

* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A7L](https://stacks.math.columbia.edu/tag/0A7L)
* [Stacks Project, Tag 0AX1](https://stacks.math.columbia.edu/tag/0AX1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace Dualizing

section CochainShift

variable {R : Type u} [CommRing R]

/-- The cochains `I ⟶ I` of degree `k` are the cochains `I[n] ⟶ I[n]` of degree `k`. The sign makes
the equivalence commute with the differentials. -/
def cochainSelfShiftEquiv
    (I : CochainComplex (ModuleCat.{v} R) ℤ) (n k : ℤ) :
    CochainComplex.HomComplex.Cochain I I k ≃ₗ[R]
      CochainComplex.HomComplex.Cochain (I⟦n⟧) (I⟦n⟧) k :=
  ((CochainComplex.HomComplex.Cochain.rightShiftLinearEquiv R I I k n (k - n)
      (by lia)).trans
    (CochainComplex.HomComplex.Cochain.leftShiftLinearEquiv R I (I⟦n⟧)
      (k - n) n k (by lia))).trans
    (CochainComplex.HomComplex.negOnePowLinearEquiv R _ (n * (n - 1) / 2))

/-- The equivalence `cochainSelfShiftEquiv` commutes with the differentials. -/
theorem cochainSelfShiftEquiv_delta
    (I : CochainComplex (ModuleCat.{v} R) ℤ) (n k : ℤ)
    (z : CochainComplex.HomComplex.Cochain I I k) :
    CochainComplex.HomComplex.δ k (k + 1) (cochainSelfShiftEquiv I n k z) =
      cochainSelfShiftEquiv I n (k + 1)
        (CochainComplex.HomComplex.δ k (k + 1) z) := by
  simp only [cochainSelfShiftEquiv, LinearEquiv.trans_apply,
    CochainComplex.HomComplex.negOnePowLinearEquiv,
    CochainComplex.HomComplex.Cochain.rightShiftLinearEquiv_apply,
    CochainComplex.HomComplex.Cochain.leftShiftLinearEquiv_apply]
  change CochainComplex.HomComplex.δ k (k + 1)
    ((n * (n - 1) / 2).negOnePow •
      ((z.rightShift n (k - n) (by lia)).leftShift n k (by lia))) =
    (n * (n - 1) / 2).negOnePow •
      (((CochainComplex.HomComplex.δ k (k + 1) z).rightShift n
        (k + 1 - n) (by lia)).leftShift n (k + 1) (by lia))
  rw [CochainComplex.HomComplex.δ_units_smul,
    CochainComplex.HomComplex.Cochain.δ_leftShift _ n k (k + 1)
      (by lia) (k + 1 - n) (by lia),
    CochainComplex.HomComplex.Cochain.δ_rightShift _ n (k - n) (k + 1 - n)
      (by lia) (k + 1) (by lia), CochainComplex.HomComplex.Cochain.leftShift_units_smul]
  simp only [smul_smul, Int.units_mul_self, mul_one]

/-- The equivalence `cochainSelfShiftEquiv` maps multiples of the identity to multiples of the
identity. -/
private theorem cochainSelfShiftEquiv_smul_ofHom_id
    (I : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) (a : R) :
    cochainSelfShiftEquiv I n 0 (a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)) =
      a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 (I⟦n⟧)) := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  obtain rfl : q = p := by lia
  change (((n * (n - 1) / 2).negOnePow •
      ((a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)).rightShift n (-n)
        (by lia)).leftShift n 0 (by lia))).v q q hpq = _
  rw [CochainComplex.HomComplex.Cochain.units_smul_v,
    CochainComplex.HomComplex.Cochain.leftShift_v _ n 0 (by lia) q q hpq (q + n) (by lia),
    CochainComplex.HomComplex.Cochain.rightShift_v _ n (-n) (by lia) (q + n) q (by lia)
      (q + n) (by lia)]
  simp [smul_smul, Int.units_mul_self]

/-- The endomorphism complexes of `I` and of its shift are isomorphic by an isomorphism that
preserves the multiples of the identity. -/
def homComplexSelfShiftIso
    (I : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    { e : CochainComplex.HomComplexR R I I ≅
        CochainComplex.HomComplexR R (I⟦n⟧) (I⟦n⟧) //
      ∀ a : R, (e.hom.f 0).hom
        (a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)) =
        a • CochainComplex.HomComplex.Cochain.ofHom (𝟙 (I⟦n⟧)) } :=
  ⟨HomologicalComplex.Hom.isoOfComponents (fun k ↦ (cochainSelfShiftEquiv I n k).toModuleIso) (by
      intro i j hij
      obtain rfl : j = i + 1 := by simpa using hij.symm
      ext z
      exact cochainSelfShiftEquiv_delta I n i z),
    by exact cochainSelfShiftEquiv_smul_ofHom_id I n⟩

/-- The endomorphism complexes of `I` and of its shift in the definition of the homothety are
isomorphic. -/
def endomorphismComplexShiftIso
    (I : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    liftedEndomorphismComplex I ≅ liftedEndomorphismComplex (I⟦n⟧) :=
  ((AddCommGrpCat.uliftFunctor.{u, v}).mapHomologicalComplex (.up ℤ)).mapIso
    (((forget₂ (ModuleCat.{v} R) AddCommGrpCat).mapHomologicalComplex (.up ℤ)).mapIso
      (homComplexSelfShiftIso I n).1)

/-- If the homothety of a shift of `I` is a quasi-isomorphism, then so is the homothety of `I`. -/
theorem isDerivedHomothetyQuasiIso_of_shift
    (I : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ)
    (hI : QuasiIso (homothety (I⟦-n⟧))) :
    QuasiIso (homothety I) := by
  let e := endomorphismComplexShiftIso I (-n)
  have hcomm : homothety I ≫ e.hom = homothety (I⟦-n⟧) := by
    apply HomologicalComplex.from_single_hom_ext
    ext a
    exact congrArg ULift.up ((homComplexSelfShiftIso I (-n)).2 a.down)
  have : QuasiIso (homothety I ≫ e.hom) := by rwa [hcomm]
  exact quasiIso_of_comp_right (homothety I) e.hom

/-- A shift of a bounded complex of injective modules is a bounded complex of injective modules. -/
private theorem shift_injective_isStrictlyGE_isStrictlyLE
    (I : CochainComplex (ModuleCat.{v} R) ℤ) (a b n : ℤ) (hGE : I.IsStrictlyGE a)
    (hLE : I.IsStrictlyLE b) (hI : ∀ i, Injective (I.X i)) :
    (∀ i, Injective ((I⟦n⟧).X i)) ∧ (I⟦n⟧).IsStrictlyGE (a - n) ∧ (I⟦n⟧).IsStrictlyLE (b - n) :=
  ⟨fun i ↦ Injective.of_iso (I.shiftFunctorObjXIso n i (n + i) (by abel)).symm (hI (n + i)),
    I.isStrictlyGE_shift a n (a - n) (by abel), I.isStrictlyLE_shift b n (b - n) (by abel)⟩

end CochainShift

section ShiftStability

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{v} R)]

/-- A shift of a complex of finite injective dimension has finite injective dimension. -/
@[sga "6 I 5.7" "partial"]
theorem hasFiniteInjectiveDimension_shift
    (K : DerivedCategory (ModuleCat.{v} R))
    (hK : DCAG.InjectiveDimension.HasFiniteInjectiveDimension K) (n : ℤ) :
    DCAG.InjectiveDimension.HasFiniteInjectiveDimension (K⟦n⟧) := by
  obtain ⟨a, b, I, hGE, hLE, hI, ⟨e⟩⟩ := hK
  obtain ⟨hI', hGE', hLE'⟩ := shift_injective_isStrictlyGE_isStrictlyLE I a b n hGE hLE hI
  exact ⟨a - n, b - n, I⟦n⟧, hGE', hLE', hI', ⟨(shiftFunctor _ n).mapIso e ≪≫
    ((DerivedCategory.Q.commShiftIso n).app I).symm⟩⟩

/-- If the cohomology modules of `K` are finite, then so are those of its shifts. -/
theorem finite_homology_shift
    (K : DerivedCategory (ModuleCat.{v} R))
    (hK : ∀ i : ℤ, Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) (n : ℤ) :
    ∀ i : ℤ, Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj (K⟦n⟧)) := by
  intro i
  let e := ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).shiftIso
    n i (n + i) rfl).app K
  have : Module.Finite R (((DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).shift
      (n + i)).obj K) := by
    rw [DerivedCategory.shift_homologyFunctor]
    exact hK (n + i)
  exact Module.Finite.of_surjective e.inv.hom
    ((ModuleCat.epi_iff_surjective e.inv).mp inferInstance)

/-- If the homothety of `K` is an isomorphism, then so is the homothety of its shifts. -/
theorem isDerivedHomothetyQuasiIso_shift
    (K : DerivedCategory (ModuleCat.{v} R))
    (hK : IsDerivedHomothetyQuasiIso K) (n : ℤ) :
    IsDerivedHomothetyQuasiIso (K⟦n⟧) := by
  intro I ⟨e⟩ hI ⟨a, b, hGE, hLE⟩
  have hrep : Nonempty (DerivedCategory.Q.obj (I⟦-n⟧) ≅ K) :=
    ⟨(DerivedCategory.Q.commShiftIso (-n)).app I ≪≫
      (shiftFunctor _ (-n)).mapIso e ≪≫ (shiftEquiv _ n).unitIso.symm.app K⟩
  obtain ⟨hI', hGE', hLE'⟩ := shift_injective_isStrictlyGE_isStrictlyLE I a b (-n) hGE hLE hI
  exact isDerivedHomothetyQuasiIso_of_shift I n (hK _ hrep hI' ⟨_, _, hGE', hLE'⟩)

/-- A shift of a dualizing complex is a dualizing complex. -/
theorem isDualizingComplex_shift [IsNoetherianRing R]
    (K : DerivedCategory (ModuleCat.{v} R))
    (hK : IsDualizingComplex K) (n : ℤ) :
    IsDualizingComplex (K⟦n⟧) :=
  ⟨hasFiniteInjectiveDimension_shift K hK.finiteInjectiveDimension n,
    finite_homology_shift K hK.finiteCohomology n,
    isDerivedHomothetyQuasiIso_shift K hK.homothetyQuasiIso n⟩

end ShiftStability

/-- A nonzero module in degree zero is isomorphic to its shift by `d` only if `d = 0`. -/
theorem shift_eq_zero_of_nonempty_iso_single_shift
    {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{v} R)]
    (κ : ModuleCat.{v} R) [Nontrivial κ]
    (d : ℤ) (h : Nonempty
      (((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj κ) ≅
        (((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj κ)⟦d⟧))) :
    d = 0 := by
  let C := ModuleCat.{v} R
  let S := (DerivedCategory.singleFunctor C 0).obj κ
  let H0 := DerivedCategory.homologyFunctor C 0
  have hzero : Nontrivial (H0.obj S) :=
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app κ).toLinearEquiv.toEquiv
      |>.nontrivial_congr).mpr ‹Nontrivial κ›
  obtain ⟨e⟩ := h
  have hshift : Nontrivial (H0.obj (S⟦d⟧)) :=
    ((H0.mapIso e).toLinearEquiv.toEquiv.nontrivial_congr).mp hzero
  have hsource : Nontrivial ((H0.shift (0 : ℤ)).obj (S⟦d⟧)) :=
    (((H0.isoShiftZero ℤ).app (S⟦d⟧)).toLinearEquiv.toEquiv.nontrivial_congr).mpr hshift
  have hdegree : Nontrivial ((H0.shift d).obj S) :=
    (((H0.shiftIso d 0 d (by lia)).app S).toLinearEquiv.toEquiv.nontrivial_congr).mp hsource
  have hdegree' : Nontrivial
      ((DerivedCategory.homologyFunctor C d).obj S) := by
    rwa [← DerivedCategory.shift_homologyFunctor C d]
  by_contra hd
  have hz : IsZero ((DerivedCategory.homologyFunctor C d).obj S) :=
    IsZero.of_iso
      (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 κ d hd) <|
      ((DerivedCategory.homologyFunctor C d).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ C 0).app κ)).trans
      ((DerivedCategory.homologyFunctorFactors C d).app
        ((CochainComplex.singleFunctor C 0).obj κ))
  exact (not_nontrivial_iff_subsingleton.mpr
    (ModuleCat.isZero_iff_subsingleton.mp hz)) hdegree'

section Normalization

attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- A complex isomorphic to a normalized dualizing complex is a normalized dualizing complex. -/
theorem isNormalizedDualizingComplex_congr
    {K L : DerivedCategory (ModuleCat.{max v u} A)} (e : K ≅ L) :
    IsNormalizedDualizingComplex.{u, v} K ↔ IsNormalizedDualizingComplex.{u, v} L := by
  let F := derivedHom.{u, v} (IsLocalRing.residue A)
  exact ⟨fun hK ↦ ⟨isDualizingComplex_of_iso e hK.1, hK.2.map ((F.mapIso e).symm ≪≫ ·)⟩,
    fun hL ↦ ⟨isDualizingComplex_of_iso e.symm hL.1, hL.2.map (F.mapIso e ≪≫ ·)⟩⟩

/-- Over a Noetherian local ring some shift of a dualizing complex is normalized. -/
@[stacks 0A7M "existence of the normalizing shift"]
theorem exists_isNormalizedDualizingComplex_shift
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsDualizingComplex K) :
    ∃ m : ℤ, IsNormalizedDualizingComplex.{u, v} (K⟦-m⟧) := by
  let F := derivedHom.{u, v} (IsLocalRing.residue A)
  have : F.CommShift ℤ := by
    dsimp only [F, derivedHom]
    infer_instance
  obtain ⟨m, hm⟩ := derivedHom_localResidueField_iso_shift.{u, v} K hK
  let S := (DerivedCategory.singleFunctor
    (ModuleCat.{max v u} (IsLocalRing.ResidueField A)) 0).obj
      ((ModuleCat.uliftFunctor.{v} (IsLocalRing.ResidueField A)).obj
        (ModuleCat.of (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A)))
  have hnorm : Nonempty (F.obj (K⟦-m⟧) ≅ S) := by
    obtain ⟨e⟩ := hm
    exact ⟨(F.commShiftIso (-m)).app K ≪≫
      (shiftFunctor _ (-m)).mapIso e ≪≫
      (shiftFunctorCompIsoId
        (DerivedCategory (ModuleCat.{max v u} (IsLocalRing.ResidueField A))) m (-m)
        (by lia)).app S⟩
  exact ⟨m, ⟨isDualizingComplex_shift K hK (-m), hnorm⟩⟩

/-- The shift that makes a dualizing complex normalized is unique. -/
@[stacks 0A7M "uniqueness of the normalizing shift"]
theorem isNormalizedDualizingComplex_shift_iff_eq
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (m : ℤ) (hm : IsNormalizedDualizingComplex.{u, v} (K⟦-m⟧))
    (n : ℤ) :
    IsNormalizedDualizingComplex.{u, v} (K⟦-n⟧) ↔ n = m := by
  let F := derivedHom.{u, v} (IsLocalRing.residue A)
  have : F.CommShift ℤ := by
    dsimp only [F, derivedHom]
    infer_instance
  let S := (DerivedCategory.singleFunctor
    (ModuleCat.{max v u} (IsLocalRing.ResidueField A)) 0).obj
      ((ModuleCat.uliftFunctor.{v} (IsLocalRing.ResidueField A)).obj
        (ModuleCat.of (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A)))
  refine ⟨fun hn ↦ ?_, by rintro rfl; exact hm⟩
  obtain ⟨em⟩ := hm.2
  obtain ⟨en⟩ := hn.2
  have hsingle : Nonempty (S ≅ S⟦m - n⟧) :=
    ⟨en.symm ≪≫ F.mapIso ((shiftFunctorAdd'
      (DerivedCategory (ModuleCat.{max v u} A)) (-m) (m - n) (-n) (by lia)).app K) ≪≫
      (F.commShiftIso (m - n)).app (K⟦-m⟧) ≪≫ (shiftFunctor _ (m - n)).mapIso em⟩
  have hmn : m - n = 0 := shift_eq_zero_of_nonempty_iso_single_shift
    (κ := (ModuleCat.uliftFunctor.{v} (IsLocalRing.ResidueField A)).obj
      (ModuleCat.of (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A)))
    (m - n) hsingle
  lia

end Normalization

end Dualizing

end
