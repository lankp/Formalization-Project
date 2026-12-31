/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteDirectImageCoherent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.MorphismsOfSchemes.Duality.RightAdjointPushforward.AffineSections

/-!
# Direct images along a finite morphism

Let `f : X ⟶ S` be a finite morphism of schemes and `F` a quasi-coherent module on `X`.

* `DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isFiniteType_pushforward_of_isFinite`: `f_* F`
  is of finite type if `F` is.
* `DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_pushforward_of_isFinite`: `f_* F` is
  coherent if `S` is locally Noetherian and `F` is coherent.
* `DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.isZero_higherDirectImage_of_isFinite`: `R^p f_*
  F = 0` for `p > 0`.
* `AlgebraicGeometry.FiniteDirectImageCoherent.isCoherent_higherDirectImage_of_isFinite`: all the
  higher direct images of a coherent module are coherent if `S` is locally Noetherian.

## References

* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentTFAE

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.FiniteDirectImageCoherent

/-- The module `specModule F hU` is the module of sections of `F` over the affine open `U`. -/
noncomputable def specModuleIsoSections {X : Scheme.{u}} (F : X.Modules) (U : X.affineOpens) :
    specModule F U.2 ≅ ModuleCat.of Γ(X, U.1) Γ(F, U.1) :=
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  moduleSpecΓFunctor.mapIso
      ((Scheme.Modules.restrictFunctorComp U.2.isoSpec.inv U.1.ι).app F).symm ≪≫
    AlgebraicGeometry.moduleSpecSectionsIso F U

/-- Let `F` be a quasi-coherent module whose sections over an affine open `U` form a finite module.
On `U`, `F` is the sheaf associated with a finite module. -/
theorem isFiniteTildeOn_of_moduleFinite_sections {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] (U : X.affineOpens) (h : Module.Finite Γ(X, U.1) Γ(F, U.1)) :
    IsFiniteTildeOn F U.1 U.2 :=
  have : Module.Finite Γ(X, U.1) (specModule F U.2) :=
    Module.Finite.equiv (specModuleIsoSections F U).toLinearEquiv.symm
  isFiniteTildeOn_of_finite_specModule F U.1 U.2 this

/-- Let `f` be a finite morphism and `F` a quasi-coherent module of finite type.  The sections of
`f_* F` over an affine open form a finite module. -/
theorem moduleFinite_sections_pushforward_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (V : S.affineOpens) :
    Module.Finite Γ(S, V.1) Γ((Scheme.Modules.pushforward f).obj F, V.1) := by
  let _ : Algebra Γ(S, V.1) Γ(X, f ⁻¹ᵁ V.1) := (f.app V.1).hom.toAlgebra
  have hAB : Module.Finite Γ(S, V.1) Γ(X, f ⁻¹ᵁ V.1) := IsFinite.finite_app f V.1 V.2
  let _ : Module Γ(X, f ⁻¹ᵁ V.1) Γ((Scheme.Modules.pushforward f).obj F, V.1) :=
    inferInstanceAs (Module Γ(X, f ⁻¹ᵁ V.1) Γ(F, f ⁻¹ᵁ V.1))
  have : Module.Finite Γ(X, f ⁻¹ᵁ V.1) Γ((Scheme.Modules.pushforward f).obj F, V.1) :=
    AlgebraicGeometry.moduleFinite_sections_on_affine F _ (V.2.preimage f)
  have : IsScalarTower Γ(S, V.1) Γ(X, f ⁻¹ᵁ V.1)
      Γ((Scheme.Modules.pushforward f).obj F, V.1) :=
    ⟨fun x y z => by rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_smul]; rfl⟩
  exact Module.Finite.trans Γ(X, f ⁻¹ᵁ V.1) _

/-- The direct image of a quasi-coherent module of finite type along a finite morphism is of finite
type. -/
theorem isFiniteType_pushforward_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ((Scheme.Modules.pushforward f).obj F).IsFiniteType :=
  isFiniteType_of_cover_isFiniteTildeOn _ (fun V : S.affineOpens ↦ V.1)
    (TopologicalSpace.IsOpenCover.mk (iSup_affineOpens_eq_top S)) (fun V ↦ V.2) fun V ↦
      isFiniteTildeOn_of_moduleFinite_sections _ V
        (moduleFinite_sections_pushforward_of_isFinite f F V)

/-- The direct image of a coherent module along a finite morphism to a locally Noetherian scheme is
coherent. -/
@[instance,
  stacks 01Y6 "the direct image is coherent",
  ega "III 3.2.2" "finite case",
  ega "III 4.8.6" "scheme case"]
theorem isCoherent_pushforward_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    [IsLocallyNoetherian S] (F : X.Modules) [F.IsCoherent] :
    ((Scheme.Modules.pushforward f).obj F).IsCoherent := by
  obtain ⟨hqc, hft⟩ := isQuasicoherent_isFiniteType_of_isCoherent F
  have := isFiniteType_pushforward_of_isFinite f F
  exact CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType _

/-- The higher direct images of a quasi-coherent module along a finite morphism vanish in positive
degrees. -/
@[stacks 01Y6 "the higher direct images vanish"]
theorem isZero_higherDirectImage_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    (F : X.Modules) [F.IsQuasicoherent] (p : ℤ) (hp : 0 < p) :
    IsZero (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F) :=
  DCAG.Cohomology.Affine.isZero_rightDerived_pushforward_of_isAffineHom f F p hp

/-- The higher direct images of a coherent module along a finite morphism to a locally Noetherian
scheme are coherent. -/
@[instance,
  ega "II 7.3.12" "finite morphisms",
  ega "III 2.2.1" "clause (i), special case",
  ega "III 2.4.1" "Clause (i), special case",
  ega "III 3.2.1" "finite morphisms",
  ega "III 6.7.9" "special case"]
theorem isCoherent_higherDirectImage_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    [IsLocallyNoetherian S] (F : X.Modules) [F.IsCoherent] (p : ℤ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F).IsCoherent := by
  obtain ⟨hqc, -⟩ := isQuasicoherent_isFiniteType_of_isCoherent F
  obtain rfl | hp := eq_or_ne p 0
  · exact (CoherentAbelian.isCoherent_higherDirectImage_zero_iff f F).2
      (isCoherent_pushforward_of_isFinite f F)
  · refine DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_isZero ?_
    rcases hp.lt_or_gt with hp | hp
    exacts [DCAG.AlgebraicGeometry.HigherDirectImage.isZero_higherDirectImage_of_neg f F p hp,
      isZero_higherDirectImage_of_isFinite f F p hp]

/-- The right derived functors `R^i f_*`, `i : ℕ`, of the direct image along a finite morphism to a
locally Noetherian scheme take coherent modules to coherent modules. -/
@[instance]
theorem isCoherent_rightDerived_of_isFinite {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    [IsLocallyNoetherian S] (F : X.Modules) [F.IsCoherent] (i : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerived i).obj F).IsCoherent :=
  have := isCoherent_higherDirectImage_of_isFinite f F (i : ℤ)
  DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := S.ringCatSheaf)
    ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) i).app F)

end DCAG.AlgebraicGeometry.FiniteDirectImageCoherent

end
