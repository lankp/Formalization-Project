/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/ModelComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.FieldExtension

/-!
# Cohomology on the homogeneous spectrum of a polynomial ring

Let `R` be a commutative ring.

## Main definitions

* `DCAG.ProjectiveCohomology.basicOpenXAtUniverse`: the standard opens `D₊(Tᵢ)` of `Proj R[T₀, …,
  Tₙ]`.

## Main results

* `DCAG.Cohomology.SchemeIso.isZero_Hgroup_iff_pushforward_of_isIso`,
  `DCAG.Cohomology.SchemeIso.isZero_Hgroup_pullback_iff`: the vanishing of cohomology is invariant
  under isomorphisms of schemes.
* `DCAG.ProjectiveCohomology.isZero_Hgroup_proj_of_lt`: the cohomology of a quasi-coherent module on
  `Proj R[T₀, …, Tₙ]` vanishes above the degree `n`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.CechSheaf

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Cohomology.SchemeIso

/-- For an isomorphism `f : X ⟶ Y`, `Hᵍ(X, ℳ) = 0` if and only if `Hᵍ(Y, f_* ℳ) = 0`. -/
public theorem isZero_Hgroup_iff_pushforward_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    (M : X.Modules) (q : ℕ) :
    IsZero (Hgroup X.ringCatSheaf ⊤ q M) ↔
      IsZero (Hgroup Y.ringCatSheaf ⊤ q ((Scheme.Modules.pushforward f).obj M)) := by
  refine Iff.trans
    (DCAG.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
      X.ringCatSheaf ⊤ q M).symm
    (Iff.trans ?_ (DCAG.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup
      Y.ringCatSheaf ⊤ q ((Scheme.Modules.pushforward f).obj M)))
  exact ⟨fun h ↦ IsZero.of_iso
      ((DCAG.ProjectiveCohomology.isZero_restrictScalars_iff
        (f.app (⊤ : Y.Opens)).hom _).mpr h)
      (rightDerivedEvaluationTopPushforwardIso f M q).symm,
    fun h ↦ (DCAG.ProjectiveCohomology.isZero_restrictScalars_iff
      (f.app (⊤ : Y.Opens)).hom _).mp
      (IsZero.of_iso h (rightDerivedEvaluationTopPushforwardIso f M q))⟩

/-- For an isomorphism of schemes, the direct image of the inverse image of a module is this module.
-/
public def pushforwardPullbackIso {X Y : Scheme.{u}} (e : X ≅ Y) (F : Y.Modules) :
    (Scheme.Modules.pushforward e.hom).obj ((Scheme.Modules.pullback e.hom).obj F) ≅ F :=
  (DCAG.Modules.pushforwardIsoPullbackInv e).app _ ≪≫
    ((Scheme.Modules.pullbackEquivOfIso e).unitIso.app F).symm

/-- For an isomorphism `e : X ≅ Y`, `Hᵍ(X, e^* ℱ) = 0` if and only if `Hᵍ(Y, ℱ) = 0`. -/
public theorem isZero_Hgroup_pullback_iff {X Y : Scheme.{u}} (e : X ≅ Y) (F : Y.Modules)
    (q : ℕ) :
    IsZero (Hgroup X.ringCatSheaf ⊤ q ((Scheme.Modules.pullback e.hom).obj F)) ↔
      IsZero (Hgroup Y.ringCatSheaf ⊤ q F) := by
  refine (isZero_Hgroup_iff_pushforward_of_isIso e.hom
    ((Scheme.Modules.pullback e.hom).obj F) q).trans ?_
  exact ((Hfunctor Y.ringCatSheaf ⊤ q).mapIso (pushforwardPullbackIso e F)).isZero_iff

end DCAG.Cohomology.SchemeIso

namespace DCAG.ProjectiveCohomology

/-! ### The standard coordinate opens of `Proj R[T₀, …, Tₙ]` as a Čech cover -/

section ProjModel

variable (R : Type u) [CommRing R]

/-- The grading of `R[T₀, …, Tₙ]` by the total degree; reducible, for instance search. -/
public abbrev polyGrading (n : ℕ) :
    ℕ → Submodule R (MvPolynomial (Fin (n + 1)) R) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- The standard opens `D₊(Tᵢ)` of `Proj R[T₀, …, Tₙ]`, indexed in the universe of `R`. -/
public def basicOpenXAtUniverse (n : ℕ) (i : ULift.{u} (Fin (n + 1))) :
    (AlgebraicGeometry.Proj
      (polyGrading R n)).Opens :=
  Proj.basicOpen (polyGrading R n)
    (MvPolynomial.X i.down)

/-- The standard opens cover `Proj R[T₀, …, Tₙ]`. -/
public theorem iSup_basicOpenXAtUniverse_eq_top (n : ℕ) :
    (⨆ i, basicOpenXAtUniverse R n i) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← DCAG.ProjectiveChart.iSup_basicOpen_X_eq_top R n]
  exact iSup_le fun i => le_iSup_of_le (ULift.up i) le_rfl

/-- A finite intersection of standard opens of `Proj R[T₀, …, Tₙ]` is affine. -/
public theorem isAffineOpen_iInf_basicOpenXAtUniverse (n r : ℕ)
    (s : Fin (r + 1) → ULift.{u} (Fin (n + 1))) :
    IsAffineOpen (⨅ k, basicOpenXAtUniverse R n (s k)) :=
  isAffineOpen_iInf_basicOpen_X R (fun k => (s k).down)

/-- The twisting sheaves on `Proj R[T₀, …, Tₙ]` are quasi-coherent. -/
public theorem isQuasicoherent_twistingSheaf (n : ℕ) (d : ℤ) :
    (ProjectiveSpectrum.Proj.twistingSheaf
      (polyGrading R n) d).IsQuasicoherent := by
  have h : DCAG.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj
        (polyGrading R n)).presheaf
      (structureSheafRing
        (AlgebraicGeometry.Proj
          (polyGrading R n)).toRingedSpace).property
      (ProjectiveSpectrum.Proj.twistingSheaf
        (polyGrading R n) d) :=
    ProjectiveSpectrum.Proj.projectiveSpace_isInvertible_twistingSheaf R (n + 1) d
  exact DCAG.SheafOfModules.Scheme.isQuasicoherent_of_isInvertible
    (AlgebraicGeometry.Proj (polyGrading R n))
    (ProjectiveSpectrum.Proj.twistingSheaf
      (polyGrading R n) d)

/-- The cohomology of a quasi-coherent module on `Proj R[T₀, …, Tₙ]` vanishes above the degree `n`.
-/
public theorem isZero_Hgroup_proj_of_lt (n : ℕ)
    (F : (AlgebraicGeometry.Proj
      (polyGrading R n)).Modules) [F.IsQuasicoherent]
    (q : ℕ) (hq : n < q) :
    IsZero (Hgroup (AlgebraicGeometry.Proj
      (polyGrading R n)).ringCatSheaf ⊤ q F) := by
  have hdiag : IsAffineHom (pullback.diagonal (terminal.from (AlgebraicGeometry.Proj
    (polyGrading R n)))) := inferInstance
  exact @DCAG.Cohomology.FiniteCover.isZero_Hgroup_of_finite_affine_cover
    (AlgebraicGeometry.Proj (polyGrading R n)) hdiag F
    inferInstance _
    (fun i : Fin (n + 1) =>
      Proj.basicOpen (polyGrading R n) (MvPolynomial.X i))
    (fun i => Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X R i) one_pos) ⊤
    (DCAG.ProjectiveChart.iSup_basicOpen_X_eq_top R n) q (by lia)

end ProjModel

end DCAG.ProjectiveCohomology

end
