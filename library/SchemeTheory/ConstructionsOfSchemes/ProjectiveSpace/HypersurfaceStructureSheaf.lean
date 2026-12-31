/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Kaehler.Basic
public import Preliminaries.DividedPowerAlgebra.Crystalline.Differentials.Connection
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerShortExact
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PushforwardUnit
public import SchemeTheory.CohomologyOfSchemes.AmpleCohomologicalCriterion.IdealSubobject
public import SchemeTheory.CohomologyOfSchemes.CanonicalTwist
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionSections
public import SchemeTheory.CohomologyOfSchemes.FullSupport.Basic
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.CohomologyOfSchemes.HypersurfaceCohomology
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.KoszulContractionStalk
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.TwistStalkModule
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistRank.TensorProduct
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.RegularSectionIdealSequence

/-!
# The cohomology of the structure sheaf of a hypersurface of small degree

Let `R` be a domain and `Z ⊆ ℙⁿ_R` the zero scheme of a nonzero section of `𝒪(d)` with
`0 < d ≤ n`.  The sequence `0 ⟶ 𝒪(-d) ⟶ 𝒪 ⟶ 𝒪_Z ⟶ 0` and the vanishing of the cohomology of
`𝒪(-d)` give `Γ(Z, 𝒪_Z) = R` and `H^q(Z, 𝒪_Z) = 0` for `q > 0`.  AxiomMath compares the dimensions
of the cohomology groups when `R` is a field.

## Main results

* `AlgebraicGeometry.exists_shortExact_unit_of_ker_eq_zeroScheme`: the sequence
  `0 ⟶ M ⟶ 𝒪_X ⟶ i_*𝒪_Z ⟶ 0` of the zero scheme `Z` of a regular section of an invertible module `L`
  with inverse `M`.
* `DCAG.ProjectiveSpace.Cohomology.exists_shortExact_twistingSheaf_neg`: the sequence
  `0 ⟶ 𝒪(-d) ⟶ 𝒪 ⟶ 𝒪_Z ⟶ 0` of a hypersurface of degree `d`.
* `DCAG.ProjectiveSpace.Cohomology.isZero_rightDerived_sections_of_ker_eq_zeroScheme`: the
  higher cohomology of `𝒪_Z` vanishes.
* `DCAG.ProjectiveSpace.Cohomology.bijective_appTop_of_ker_eq_zeroScheme`: restriction of
  functions from `ℙⁿ_R` to `Z` is bijective.

## References

* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.ProjectiveSpace.Cohomology.hypersurfaceModulesMonoidal

namespace AlgebraicGeometry

/-- **The sequence of the zero scheme of a regular section, with its maps.**  Let `L` and `M` be
invertible modules on a scheme `X`, `s` a regular section of `L`, `α : M ⊗ L ≅ 𝒪_X`, and
`i : Z ⟶ X` a closed immersion whose ideal is that of the zero scheme of `s`.  Then
`0 ⟶ M ⟶ 𝒪_X ⟶ i_*𝒪_Z ⟶ 0` is exact, where the first morphism is multiplication by `s` followed by
`α` and the second is restriction of functions.  AxiomMath's
`AlgebraicGeometry.shortExact_zeroScheme_ideal_of_tensorIsoUnit` [Stacks, Tag 0C6K] is the
sequence for the zero scheme itself. -/
theorem exists_shortExact_unit_of_ker_eq_zeroScheme (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (α : (M ⊗ L : X.Modules) ≅ SheafOfModules.unit X.ringCatSheaf)
    {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (hi : i.ker = zeroScheme X L (s.eval (op ⊤))) :
    ∃ (f : M ⟶ SheafOfModules.unit X.ringCatSheaf)
      (g : SheafOfModules.unit X.ringCatSheaf ⟶
        (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))
      (w : f ≫ g = 0),
      f = ((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) ≫ α.hom ∧
      g = SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom ∧
      (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨w₀, hse⟩ := shortExact_zeroScheme_ideal_of_tensorIsoUnit X L s hs M α
  generalize zeroScheme X L (s.eval (op ⊤)) = J at hi w₀ hse
  have hker : J.subschemeι.ker = i.ker := J.ker_subschemeι.trans hi.symm
  have hφ := IsClosedImmersion.lift_fac J.subschemeι i hker.le
  have := IsClosedImmersion.isIso_lift J.subschemeι i hker
  generalize IsClosedImmersion.lift J.subschemeι i hker.le = φ at hφ this
  subst hφ
  let u : (SheafOfModules.unit J.subscheme.ringCatSheaf : J.subscheme.Modules) ⟶
    (Scheme.Modules.pushforward φ).obj (SheafOfModules.unit Z.ringCatSheaf) :=
      SheafOfModules.unitToPushforwardObjUnit φ.toRingCatSheafHom
  have : IsIso u := DCAG.Chow.isIso_unitToPushforwardObjUnit_of_isIso φ
  let e := asIso u
  let g : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
    (Scheme.Modules.pushforward (φ ≫ J.subschemeι)).obj (SheafOfModules.unit Z.ringCatSheaf) :=
      SheafOfModules.unitToPushforwardObjUnit (φ ≫ J.subschemeι).toRingCatSheafHom
  let γ := (Scheme.Modules.pushforward J.subschemeι).mapIso e ≪≫
    (Scheme.Modules.pushforwardComp φ J.subschemeι).app (SheafOfModules.unit Z.ringCatSheaf)
  have hγ : g = SheafOfModules.unitToPushforwardObjUnit J.subschemeι.toRingCatSheafHom ≫ γ.hom :=
    DCAG.AmpleCohomologicalCriterion.unitToPushforwardObjUnit_comp φ J.subschemeι
  have w : (((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) ≫ α.hom) ≫ g = 0 := by
    rw [hγ]
    exact (Category.assoc _ _ _).symm.trans ((w₀ =≫ _).trans zero_comp)
  refine ⟨_, g, w, rfl, rfl, ShortComplex.shortExact_of_iso ?_ hse⟩
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) γ
    ((Category.id_comp _).trans (Category.comp_id _).symm) ((Category.id_comp _).trans hγ)

end AlgebraicGeometry

namespace DCAG.ProjectiveSpace.Cohomology

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **The sequence of a hypersurface.**  Let `R` be a domain, `F` a nonzero form of degree `d` in
`n + 1` variables over `R`, and `i : Z ⟶ ℙⁿ_R` a closed immersion whose ideal is that of the zero
scheme of `F`, as a section of `𝒪(d)`.  Then `0 ⟶ 𝒪(-d) ⟶ 𝒪 ⟶ i_*𝒪_Z ⟶ 0` is exact, where the first
morphism is multiplication by `F` and the second is restriction of functions. -/
theorem exists_shortExact_twistingSheaf_neg [IsDomain R] {d : ℕ} (F : polyGrading R n d)
    (hF : (F : MvPolynomial (Fin (n + 1)) R) ≠ 0) {Z : Scheme.{u}}
    (i : Z ⟶ AlgebraicGeometry.Proj (polyGrading R n)) [IsClosedImmersion i]
    (hi : i.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading R n))
      (twistingSheafModule (polyGrading R n) d) (degreeSection (polyGrading R n) d F)) :
    ∃ (s : (twistingSheafModule (polyGrading R n) d).sections)
      (f : twistingSheafModule (polyGrading R n) (-d) ⟶
        SheafOfModules.unit (AlgebraicGeometry.Proj (polyGrading R n)).ringCatSheaf)
      (g : SheafOfModules.unit (AlgebraicGeometry.Proj (polyGrading R n)).ringCatSheaf ⟶
        (AlgebraicGeometry.Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))
      (w : f ≫ g = 0),
      s.eval (op ⊤) = degreeSection (polyGrading R n) d F ∧
      f = ((ρ_ (twistingSheafModule (polyGrading R n) (-d))).inv ≫
          twistingSheafModule (polyGrading R n) (-d) ◁
            (twistingSheafModule (polyGrading R n) d).unitHomEquiv.symm s) ≫
        (twistNegTensorIsoUnit (polyGrading R n)
          (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R) d).hom ∧
      g = SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom ∧
      (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨s, ht⟩ : ∃ s : (twistingSheafModule (polyGrading R n) d).sections,
      s.eval (op ⊤) = degreeSection (polyGrading R n) d F :=
    ⟨_, DCAG.PresheafOfModules.sectionOfTop_val_top
      (twistingSheafModule (polyGrading R n) (d : ℤ)).val (degreeSection (polyGrading R n) d F)⟩
  have hs : s.eval (op ⊤) ≠ 0 := ht ▸ degreeSection_ne_zero R n d F hF
  obtain ⟨f, g, w, hf, hg, hse⟩ := AlgebraicGeometry.exists_shortExact_unit_of_ker_eq_zeroScheme
    (AlgebraicGeometry.Proj (polyGrading R n)) (twistingSheafModule (polyGrading R n) d) s
    (AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero _ s hs)
    (twistingSheafModule (polyGrading R n) (-d))
    (twistNegTensorIsoUnit (polyGrading R n)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R) d)
    i (hi.trans (congrArg _ ht).symm)
  exact ⟨s, f, g, w, ht, hf, hg, hse⟩

open DCAG.TorAmplitude.FaithfullyFlat (isZero_restrictScalars_iff)

variable [IsDomain R] {d : ℤ} (hd : 0 < d) (hn : d ≤ n)
  (s : (twistingSheafModule (polyGrading R n) d).sections) (hs : s.eval (op ⊤) ≠ 0)

include hd hn hs in
/-- Let `s` be a nonzero section of `𝒪(d)` on `ℙⁿ_R` with `0 < d ≤ n` and `ι` the inclusion of its
zero scheme `Z`.  There is a morphism `𝒪 ⟶ ι_*𝒪_Z` that induces isomorphisms on all cohomology
groups. -/
theorem exists_forall_isIso_rightDerived_map :
    ∃ g : SheafOfModules.unit (AlgebraicGeometry.Proj (polyGrading R n)).ringCatSheaf ⟶
      (AlgebraicGeometry.Scheme.Modules.pushforward
        (zeroScheme (AlgebraicGeometry.Proj (polyGrading R n))
          (twistingSheafModule (polyGrading R n) d) (s.eval (op ⊤))).subschemeι).obj
        (SheafOfModules.unit (zeroScheme (AlgebraicGeometry.Proj (polyGrading R n))
          (twistingSheafModule (polyGrading R n) d) (s.eval (op ⊤))).subscheme.ringCatSheaf),
      ∀ q, IsIso (((DCAG.Cohomology.sectionsFunctor
        (AlgebraicGeometry.Proj (polyGrading R n)) ⊤).rightDerived q).map g) := by
  have hgen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R
  obtain ⟨f, g, w, hse⟩ := AlgebraicGeometry.exists_shortExact_zeroScheme_unit_of_isRegularSection
    (AlgebraicGeometry.Proj (polyGrading R n)) (twistingSheafModule (polyGrading R n) d) s
    (AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero
      (twistingSheafModule (polyGrading R n) d) s hs)
    (twistingSheafModule (polyGrading R n) (-d)) (twistNegTensorIsoUnit (polyGrading R n) hgen d)
  have hz (q : ℕ) := (isZero_restrictScalars_iff (coeffScalar R n) _).1
    (isZero_twistCohomology_of_neg_le R n (-d) (by lia) (by lia) q)
  exact ⟨g, fun q ↦ DCAG.Cohomology.RightDerivedDelta.isIso_rightDerived_map_g hse
    (DCAG.Cohomology.sectionsFunctor (AlgebraicGeometry.Proj (polyGrading R n)) ⊤) q (hz q)
    (hz (q + 1))⟩

variable {Z : Scheme.{u}} (i : Z ⟶ AlgebraicGeometry.Proj (polyGrading R n)) [IsClosedImmersion i]
  (hi : i.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading R n))
    (twistingSheafModule (polyGrading R n) d) (s.eval (op ⊤)))

include hd hn hs hi in
/-- **The higher cohomology of the structure sheaf of a hypersurface of degree `d ≤ n`
vanishes.** -/
theorem isZero_rightDerived_sections_of_ker_eq_zeroScheme {q : ℕ} (hq : 0 < q) :
    IsZero (((DCAG.Cohomology.sectionsFunctor Z ⊤).rightDerived q).obj
      (SheafOfModules.unit Z.ringCatSheaf)) := by
  have hex := exists_forall_isIso_rightDerived_map R n hd hn s hs
  generalize zeroScheme (AlgebraicGeometry.Proj (polyGrading R n))
    (twistingSheafModule (polyGrading R n) d) (s.eval (op ⊤)) = J at hex hi
  obtain ⟨g, hg⟩ := hex
  have hP : IsZero (((DCAG.Cohomology.sectionsFunctor
      (AlgebraicGeometry.Proj (polyGrading R n)) ⊤).rightDerived q).obj
        (SheafOfModules.unit (AlgebraicGeometry.Proj (polyGrading R n)).ringCatSheaf)) :=
    ((isZero_restrictScalars_iff (coeffScalar R n) _).1
      (isZero_twistCohomology R n 0 q (by lia))).of_iso
      (((DCAG.Cohomology.sectionsFunctor
        (AlgebraicGeometry.Proj (polyGrading R n)) ⊤).rightDerived q).mapIso
        (DCAG.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit
          (polyGrading R n)).symm)
  have := hg q
  have hJ := (DCAG.Cohomology.ClosedImmersion.isZero_rightDerived_sectionsFunctor_pushforward_iff
    J.subschemeι _ q).1 (hP.of_iso (asIso (((DCAG.Cohomology.sectionsFunctor
      (AlgebraicGeometry.Proj (polyGrading R n)) ⊤).rightDerived q).map g)).symm)
  have hker : J.subschemeι.ker = i.ker := J.ker_subschemeι.trans hi.symm
  have hφ : IsClosedImmersion.lift J.subschemeι i hker.le ≫ J.subschemeι = i :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift J.subschemeι i hker.le) :=
    IsClosedImmersion.isIso_of_ker_eq i J.subschemeι _ hφ hker.symm
  let e : Z ≅ J.subscheme := asIso (IsClosedImmersion.lift J.subschemeι i hker.le)
  exact (DCAG.Cohomology.ClosedImmersion.isZero_rightDerived_sectionsFunctor_pushforward_iff
    e.hom _ q).1 (hJ.of_iso (((DCAG.Cohomology.sectionsFunctor J.subscheme ⊤).rightDerived
      q).mapIso (DCAG.Morphisms.pushforwardStructureSheafIsoUnit e)))

include hd hn hs hi in
/-- **The functions on a hypersurface of degree `d ≤ n` in `ℙⁿ_R` are those of `ℙⁿ_R`**, hence the
elements of `R`. -/
theorem bijective_appTop_of_ker_eq_zeroScheme : Function.Bijective i.appTop.hom := by
  have hex := exists_forall_isIso_rightDerived_map R n hd hn s hs
  generalize zeroScheme (AlgebraicGeometry.Proj (polyGrading R n))
    (twistingSheafModule (polyGrading R n) d) (s.eval (op ⊤)) = J at hex hi
  obtain ⟨g, hg⟩ := hex
  have hJ : Function.Bijective J.subschemeι.appTop.hom := by
    have := hg 0
    let F := DCAG.Cohomology.sectionsFunctor (AlgebraicGeometry.Proj (polyGrading R n)) ⊤
    have : IsIso (F.map g) := (NatIso.isIso_map_iff F.rightDerivedZeroIsoSelf g).1 this
    let E := (asIso (F.map g)).toLinearEquiv
    exact bijective_of_addEquiv_smul J.subschemeι.appTop.hom E.symm.toAddEquiv
      fun r x ↦ E.symm.map_smul r x
  have hker : J.subschemeι.ker = i.ker := J.ker_subschemeι.trans hi.symm
  have hφ : IsClosedImmersion.lift J.subschemeι i hker.le ≫ J.subschemeι = i :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsIso (IsClosedImmersion.lift J.subschemeι i hker.le) :=
    IsClosedImmersion.isIso_of_ker_eq i J.subschemeι _ hφ hker.symm
  rw [← hφ, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  have : IsIso (IsClosedImmersion.lift J.subschemeι i hker.le).appTop :=
    inferInstanceAs (IsIso ((IsClosedImmersion.lift J.subschemeι i hker.le).app ⊤))
  exact ((ConcreteCategory.isIso_iff_bijective
    (IsClosedImmersion.lift J.subschemeι i hker.le).appTop).1 this).comp hJ

end DCAG.ProjectiveSpace.Cohomology
