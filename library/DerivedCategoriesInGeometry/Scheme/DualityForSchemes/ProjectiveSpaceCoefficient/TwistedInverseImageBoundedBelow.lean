/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpaceCoefficient/
TwistedInverseImageBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpace.Cohomology.TwistedInverseImageProjToSpec

/-!
# The twisted inverse image of `ℙⁿ_R ⟶ Spec R` lowers the lower bound by at most `n`

Let `R` be a commutative ring, `n ≥ 0` and `p : ℙⁿ_R ⟶ Spec R`. The direct image `Rp_*` has
cohomological amplitude `≤ n` on complexes with quasi-coherent cohomology. Hence its right adjoint
`p^×` carries `D^{≥ b}_QCoh` into `D^{≥ b - n}_QCoh`.

## Main results

* `DCAG.Duality.ProjCoeff.isZero_Hgroup_preimage_projToSpecCoeff`: quasi-coherent cohomology over
  the inverse image of an affine open of `Spec R` vanishes in degrees `> n`.
* `DCAG.Duality.ProjCoeff.isLE_derivedPushforward_projToSpecCoeff`: the amplitude of `Rp_*`, at any
  model of the derived categories.
* `DCAG.Duality.ProjCoeff.isGE_twistedInverseImageProjToSpec`: the bound for `p^×`.

## References

* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 0D66](https://stacks.math.columbia.edu/tag/0D66)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open DCAG.ProjectiveCohomology (polyGrading)

universe w u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.Duality.ProjCoeff

/-! ### Explicit bounds transfer to any model -/

section AnyModel

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- An explicit bound for the direct image of K-injective resolutions bounds `Rf_*` at any
model. Suppose that for every complex `K` of `𝒪_X`-modules with quasi-coherent cohomology
vanishing above degree `b`, and every K-injective resolution `K ⟶ I`, the complex `f_*I` has
vanishing cohomology above degree `b + N`. Then, at any chosen model of the derived categories,
`Rf_*E` lives in degrees `≤ b + N` whenever `E` has quasi-coherent cohomology in degrees `≤ b`.

`DCAG.Duality.derivedPushforwardObjIso` identifies `Rf_*E` with the object represented by
`f_*I`. -/
theorem isLE_derivedPushforward_of_modulePushforward (N : ℤ)
    (hN : ∀ (K I : CochainComplex X.Modules ℤ),
      (∀ n : ℤ, (K.homology n).IsQuasicoherent) → ∀ b : ℤ,
      (∀ n : ℤ, b < n → IsZero (K.homology n)) →
      ∀ s : K ⟶ I, I.IsKInjective → QuasiIso s → ∀ m : ℤ, b + N < m →
        IsZero ((((Scheme.Modules.pushforward f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I).homology m))
    (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) : ((derivedPushforward.{w} f).obj E).IsLE (b + N) := by
  rw [DerivedCategory.isLE_iff]
  intro m hm
  set K := DerivedCategory.Q.objPreimage E
  let eQ : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let eE : DerivedCategory.Qh.obj ((HomotopyCategory.quotient X.Modules
      (ComplexShape.up ℤ)).obj K) ≅ E :=
    (DerivedCategory.quotientCompQhIso X.Modules).app K ≪≫ eQ
  have eK : ∀ n : ℤ, (DerivedCategory.homologyFunctor X.Modules n).obj E ≅ K.homology n :=
    fun n ↦ ((DerivedCategory.homologyFunctor X.Modules n).mapIso eQ).symm ≪≫
      (DerivedCategory.homologyFunctorFactors X.Modules n).app K
  have hKcoh : ∀ n : ℤ, (K.homology n).IsQuasicoherent := fun n ↦
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (eK n) (hcoh n)
  have hKle : ∀ n : ℤ, b < n → IsZero (K.homology n) := fun n hn ↦
    (DerivedCategory.isZero_of_isLE E b n hn).of_iso (eK n).symm
  obtain ⟨I, s, hI, hs⟩ := AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective X K
  exact (hN K I hKcoh b hKle s hI hs m hm).of_iso
    ((((DerivedCategory.homologyFunctorFactors Y.Modules m).app _).symm ≪≫
      (DerivedCategory.homologyFunctor Y.Modules m).mapIso
        ((DCAG.Duality.derivedPushforwardObjIso.{w} f s hI hs).symm ≪≫
          (derivedPushforward.{w} f).mapIso eE)).symm)

end AnyModel

variable (R : Type u) [CommRing R] (n : ℕ)

/-! ### Cohomology over the inverse image of an affine open -/

/-- Quasi-coherent cohomology of `ℙⁿ_R` over the inverse image of an affine open of `Spec R`
vanishes in degrees `> n`. The opens `D₊(Tᵢ) ∩ p⁻¹V`, `i = 0, …, n`, are affine and cover `p⁻¹V`,
and `ℙⁿ_R` has affine diagonal, so the cohomology is that of the Čech complex of these `n + 1` opens
([Stacks, Tag 01XD]). -/
theorem isZero_Hgroup_preimage_projToSpecCoeff (V : (Spec (CommRingCat.of R)).Opens)
    (hV : IsAffineOpen V) (F : (AlgebraicGeometry.Proj (polyGrading R n)).Modules)
    [F.IsQuasicoherent] (q : ℕ) (hq : n + 1 ≤ q) :
    IsZero (Hgroup (AlgebraicGeometry.Proj (polyGrading R n)).ringCatSheaf
      (projToSpecCoeff R n ⁻¹ᵁ V) q F) := by
  have hdiag : IsAffineHom (pullback.diagonal
      (terminal.from (AlgebraicGeometry.Proj (polyGrading R n)))) := inferInstance
  refine @DCAG.Cohomology.FiniteCover.isZero_Hgroup_of_finite_affine_cover
    (AlgebraicGeometry.Proj (polyGrading R n)) hdiag F inferInstance (n + 1)
    (fun i : Fin (n + 1) ↦
      Proj.basicOpen (polyGrading R n) (MvPolynomial.X i) ⊓ projToSpecCoeff R n ⁻¹ᵁ V)
    (fun i ↦ isAffineOpen_inf_preimage_of_le_preimage _
      (Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X R i) one_pos)
      (isAffineOpen_top (Spec (CommRingCat.of R))) hV (by simp) le_top)
    _ ?_ q hq
  rw [← iSup_inf_eq, DCAG.ProjectiveChart.iSup_basicOpen_X_eq_top R n, top_inf_eq]

/-! ### The amplitude of `Rp_*` -/

section Standard

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance]
  DCAG.Cohomology.UnboundedHigherDirectImage.isGrothendieckAbelian_moduleSheaves

/-- `Rp_*` has cohomological amplitude `≤ n`, at `HasDerivedCategory.standard`. For `E` in
`D(𝒪_{ℙⁿ_R})` with quasi-coherent cohomology living in degrees `≤ b`, `Rp_*E` lives in degrees
`≤ b + n`. The cohomology sheaves of `Rp_*E` are sheafifications of `V ↦ H^i(p⁻¹V, E)`
([Stacks, Tag 0D66]), and over affine `V` those vanish above `b + n`, because by
`isZero_Hgroup_preimage_projToSpecCoeff` the cohomology of a quasi-coherent module on `p⁻¹V`
vanishes above `n` ([Stacks, Tag 08D4], part (3)). -/
theorem isLE_derivedPushforward_projToSpecCoeff_standard
    (E : DerivedCategory (SheafOfModules.{u}
      (structureSheafRing (AlgebraicGeometry.Proj (polyGrading R n)).toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor (SheafOfModules.{u}
      (structureSheafRing (AlgebraicGeometry.Proj (polyGrading R n)).toRingedSpace)) i).obj
        E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) :
    ((RingedSpace.derivedPushforward (projToSpecCoeff R n).toLRSHom.toShHom).obj E).IsLE
      (b + n) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  refine DCAG.Cohomology.UnboundedHigherDirectImage.isZero_homologyDerivedPushforward_of_isBasis
    (projToSpecCoeff R n).toLRSHom.toShHom (Spec (CommRingCat.of R)).isBasis_affineOpens E i
    fun V hV ↦ ?_
  have := isLE_derivedPreimageSections_obj_of_isZero_hgroup (projToSpecCoeff R n) V (n + 1)
    (fun F _ q hq ↦ isZero_Hgroup_preimage_projToSpecCoeff R n V hV F q hq) E hcoh b hE
  refine DerivedCategory.isZero_of_isLE _ (b + ((n + 1 : ℕ) : ℤ) - 1) i ?_
  push_cast
  lia

/-- The amplitude bound for `Rp_*` with no derived category in the statement. For a complex
`K` of `𝒪_{ℙⁿ_R}`-modules with quasi-coherent cohomology vanishing above degree `b` and a
K-injective resolution `K ⟶ I`, the complex `p_*I` has vanishing cohomology above degree
`b + n`. -/
theorem isZero_homology_modulePushforward_projToSpecCoeff
    (K I : CochainComplex (AlgebraicGeometry.Proj (polyGrading R n)).Modules ℤ)
    (hqc : ∀ m : ℤ, (K.homology m).IsQuasicoherent) (b : ℤ)
    (hle : ∀ m : ℤ, b < m → IsZero (K.homology m))
    (s : K ⟶ I) (hI : I.IsKInjective) (hs : QuasiIso s) (m : ℤ) (hm : b + n < m) :
    IsZero ((((Scheme.Modules.pushforward (projToSpecCoeff R n)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).homology m) := by
  let X := AlgebraicGeometry.Proj (polyGrading R n)
  have hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient X.Modules
        (ComplexShape.up ℤ)).obj K))).IsQuasicoherent := fun j ↦
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (DCAG.Duality.homologyQhObjIso K j).symm (hqc j)
  have hEle : (DerivedCategory.Qh.obj ((HomotopyCategory.quotient X.Modules
      (ComplexShape.up ℤ)).obj K)).IsLE b := by
    rw [DerivedCategory.isLE_iff]
    exact fun j hj ↦ (hle j hj).of_iso (DCAG.Duality.homologyQhObjIso K j)
  have : ((DCAG.Duality.derivedPushforward (projToSpecCoeff R n)).obj (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K))).IsLE (b + n) :=
    isLE_derivedPushforward_projToSpecCoeff_standard R n _ hcoh b hEle
  have hbase : IsZero ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of R)).Modules m).obj
      ((DCAG.Duality.derivedPushforward (projToSpecCoeff R n)).obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K)))) :=
    DerivedCategory.isZero_of_isLE _ (b + n) m hm
  exact hbase.of_iso (((DerivedCategory.homologyFunctor _ m).mapIso
      (DCAG.Duality.derivedPushforwardObjIso (projToSpecCoeff R n) s hI hs) ≪≫
    (DerivedCategory.homologyFunctorFactors _ m).app _).symm)

end Standard

/-- `Rp_*` has cohomological amplitude `≤ n` on complexes with quasi-coherent cohomology, at
any chosen model of the derived categories. For `E` in `D(𝒪_{ℙⁿ_R})` with quasi-coherent
cohomology living in degrees `≤ b`, `Rp_*E` lives in degrees `≤ b + n`. -/
theorem isLE_derivedPushforward_projToSpecCoeff
    [HasDerivedCategory.{w} (AlgebraicGeometry.Proj (polyGrading R n)).Modules]
    [HasDerivedCategory.{w} (Spec (CommRingCat.of R)).Modules]
    (E : DerivedCategory (AlgebraicGeometry.Proj (polyGrading R n)).Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor
      (AlgebraicGeometry.Proj (polyGrading R n)).Modules j).obj E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) :
    ((derivedPushforward.{w} (projToSpecCoeff R n)).obj E).IsLE (b + n) :=
  isLE_derivedPushforward_of_modulePushforward (projToSpecCoeff R n) n
    (isZero_homology_modulePushforward_projToSpecCoeff R n) E hcoh b hE

/-! ### The twisted inverse image -/

/-- The twisted inverse image of `p : ℙⁿ_R ⟶ Spec R` carries `D^{≥ b}_QCoh` into
`D^{≥ b - n}_QCoh`. If `K ∈ D_QCoh(𝒪_{Spec R})` lives in degrees `≥ b`, then `p^×K` lives in
degrees `≥ b - n`. -/
theorem isGE_twistedInverseImageProjToSpec
    (K : DCAG.Duality.quasiCoherentDerivedCategory (Spec (.of R))) (b : ℤ)
    (hK : K.obj.IsGE b) :
    ((DCAG.ProjectiveSpace.Cohomology.twistedInverseImageProjToSpec R n).obj K).obj.IsGE
      (b - n) :=
  DCAG.Duality.isGE_rightAdjoint_obj _ _
    (DCAG.ProjectiveSpace.Cohomology.quasiCoherentDerivedPushforwardProjToSpecCoeffAdjunction
      R n) n (isLE_derivedPushforward_projToSpecCoeff R n) K b hK

end DCAG.Duality.ProjCoeff
