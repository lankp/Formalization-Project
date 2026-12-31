/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/HypersurfaceCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.DerivedCategories.RightDerivedDelta
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCanonical
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackAlgebraIso
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import Preliminaries.SheavesOfModules.SectionOfTop
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars
public import SchemeTheory.CohomologyOfSchemes.ProjSaturation.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistDegreeOneCover.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.Divisors.ProjChartKernel.Basic
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.Divisors.ZeroSchemeExactSequenceTwist
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Local
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# The cohomology of a hypersurface in projective space

Let `Z ⊆ ℙⁿ_k` be the hypersurface of a nonzero homogeneous polynomial of degree `d` over a field
`k`.  The exact sequence `0 ⟶ 𝒪(-d) ⟶ 𝒪 ⟶ i_* 𝒪_Z ⟶ 0` gives `H^q(Z, 𝒪_Z) ≅ H^{q+1}(ℙⁿ_k, 𝒪(-d))` if
`H^q(ℙⁿ_k, 𝒪)` and `H^{q+1}(ℙⁿ_k, 𝒪)` are zero, and `H^q(Z, 𝒪_Z) ≅ H^q(ℙⁿ_k, 𝒪)` if
`H^q(ℙⁿ_k, 𝒪(-d))` and `H^{q+1}(ℙⁿ_k, 𝒪(-d))` are zero.

## Main results

* `exists_shortExact_zeroScheme_unit_of_isRegularSection`: the exact sequence of a regular section.
* `nonempty_structureSheafCohomologyIsoTwistCohomology`: the first isomorphism.
* `nonempty_structureSheafCohomologyIsoTwistCohomologyZero`: the second isomorphism.
* `finrank_structureSheafCohomology_eq_finrank_twistCohomology_neg`: the dimensions in the first
  case.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01CD, 01MT, 01WY, 02OQ, 0C6K
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TopologicalSpace
open DCAG.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)
open DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover (twistMultiplicationIso)

universe u w

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard

/-- The tensor product of modules on a scheme as a monoidal structure. -/
local instance DCAG.ProjectiveSpace.Cohomology.hypersurfaceModulesMonoidal
    (X : AlgebraicGeometry.Scheme.{u}) : MonoidalCategory X.Modules :=
  DCAG.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

namespace AlgebraicGeometry

/-- The inverse image of the structure sheaf is the structure sheaf. -/
def pullbackObjUnitIsoUnit {Z X : Scheme.{u}} (i : Z ⟶ X) :
    (Scheme.Modules.pullback i).obj (SheafOfModules.unit X.ringCatSheaf) ≅
      SheafOfModules.unit Z.ringCatSheaf :=
  DCAG.PullbackAlgebra.pullbackUnitIso i.toLRSHom.toShHom

/-- The zero scheme of the zero section is the whole scheme. -/
theorem zeroScheme_zero (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    zeroScheme X L (0 : Γ(L, ⊤)) = ⊥ := by
  refine le_antisymm (Scheme.IdealSheafData.le_def.2 fun U ↦ ?_) bot_le
  refine le_trans (Scheme.IdealSheafData.ideal_ofIdeals_le _ U) ?_
  rw [Ideal.span_le]
  rintro a ⟨φ, rfl⟩
  simp

/-- A composite that is zero stays zero after an isomorphism of the middle term. -/
private theorem comp_eq_zero_of_isoMiddle {C : Type*} [Category C] [Limits.HasZeroMorphisms C]
    {A B B' D D' : C} (f : A ⟶ B) (g : B ⟶ D) (w : f ≫ g = 0) (α : B ≅ B') (γ : D ⟶ D') :
    (f ≫ α.hom) ≫ α.inv ≫ g ≫ γ = 0 := by
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, w, zero_comp]

/-- If `M ⊗ L` is trivial, then its inverse image on the zero scheme of a section of `L` is the
structure sheaf. -/
def zeroSchemePullbackIsoUnit (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (M : X.Modules) (α : (M ⊗ L : X.Modules) ≅ SheafOfModules.unit X.ringCatSheaf) :
    (Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj
        (M ⊗ L : X.Modules) ≅
      (SheafOfModules.unit (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf :
        (zeroScheme X L (s.eval (op ⊤))).subscheme.Modules) :=
  (Scheme.Modules.pullback (zeroScheme X L (s.eval (op ⊤))).subschemeι).mapIso α ≪≫
    pullbackObjUnitIsoUnit (zeroScheme X L (s.eval (op ⊤))).subschemeι

/-- Let `s` be a regular section of an invertible module `L` with zero scheme `i : Z ⟶ X`, and `M`
an invertible module with `M ⊗ L ≅ 𝒪_X`.  There is an exact sequence `0 ⟶ M ⟶ 𝒪_X ⟶ i_* 𝒪_Z ⟶ 0`. -/
theorem exists_shortExact_zeroScheme_unit_of_isRegularSection (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : L.sections)
    (hs : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s) (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (α : (M ⊗ L : X.Modules) ≅ SheafOfModules.unit X.ringCatSheaf) :
    ∃ (f : M ⟶ SheafOfModules.unit X.ringCatSheaf)
        (g : SheafOfModules.unit X.ringCatSheaf ⟶
          (Scheme.Modules.pushforward (zeroScheme X L (s.eval (op ⊤))).subschemeι).obj
            (SheafOfModules.unit
              (zeroScheme X L (s.eval (op ⊤))).subscheme.ringCatSheaf))
        (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨w₀, hse⟩ := shortExact_zeroScheme_twist_of_isRegularSection X L s hs M
  refine ⟨((ρ_ M).inv ≫ M ◁ L.unitHomEquiv.symm s) ≫ α.hom,
    α.inv ≫ (Scheme.Modules.pullbackPushforwardAdjunction
        (zeroScheme X L (s.eval (op ⊤))).subschemeι).unit.app (M ⊗ L) ≫
      (Scheme.Modules.pushforward (zeroScheme X L (s.eval (op ⊤))).subschemeι).map
        (zeroSchemePullbackIsoUnit X L s M α).hom,
    comp_eq_zero_of_isoMiddle _ _ w₀ α _, ?_⟩
  refine ShortComplex.shortExact_of_iso ?_ hse
  exact ShortComplex.isoMk (Iso.refl _) α
    ((Scheme.Modules.pushforward (zeroScheme X L (s.eval (op ⊤))).subschemeι).mapIso
      (zeroSchemePullbackIsoUnit X L s M α)) (Category.id_comp _)
    (Iso.hom_inv_id_assoc α _)

/-- The cohomology of the structure sheaf of a closed subscheme `i : Z ⟶ X` over a field is the
cohomology on `X` of the direct image of the structure sheaf of the closed subscheme of the ideal of
`i`. -/
def structureSheafCohomologyIsoCohomologyOverFieldSubscheme (k : Type u) [Field k]
    {X Z : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (i : Z ⟶ X) [IsClosedImmersion i]
    (J : X.IdealSheafData) (hJ : i.ker = J) (q : ℕ) :
    structureSheafCohomology (i ≫ p) q ≅
      cohomologyOverField k p ((Scheme.Modules.pushforward J.subschemeι).obj
        (SheafOfModules.unit J.subscheme.ringCatSheaf)) q :=
  have hjker : J.subschemeι.ker = i.ker := J.ker_subschemeι.trans hJ.symm
  have hφ : IsClosedImmersion.lift J.subschemeι i (le_of_eq hjker) ≫ J.subschemeι = i :=
    IsClosedImmersion.lift_fac _ _ _
  have _hiso : IsIso (IsClosedImmersion.lift J.subschemeι i (le_of_eq hjker)) :=
    IsClosedImmersion.isIso_of_ker_eq i J.subschemeι _ hφ hjker.symm
  let e : Z ≅ J.subscheme := asIso (IsClosedImmersion.lift J.subschemeι i (le_of_eq hjker))
  have hcomp : i ≫ p = e.hom ≫ (J.subschemeι ≫ p) :=
    (congrArg (fun m ↦ m ≫ p) hφ.symm).trans (Category.assoc _ _ _)
  structureSheafCohomologyIsoCohomologyOverField k (i ≫ p) q ≪≫
    eqToIso (congrArg (fun m ↦ cohomologyOverField k m (SheafOfModules.unit Z.ringCatSheaf) q)
      hcomp) ≪≫
    cohomologyOverFieldPushforwardIso k e.hom (J.subschemeι ≫ p)
      (SheafOfModules.unit Z.ringCatSheaf) q ≪≫
    cohomologyOverFieldIso k (J.subschemeι ≫ p)
      (DCAG.Morphisms.pushforwardStructureSheafIsoUnit e) q ≪≫
    cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k J.subschemeι p
      (SheafOfModules.unit J.subscheme.ringCatSheaf) q

end AlgebraicGeometry

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

section Twist

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The isomorphism `𝒪(-d) ⊗ 𝒪(d) ≅ 𝒪` on `Proj S`, for a graded ring `S` generated in degree one.
-/
def twistNegTensorIsoUnit (hgen : Algebra.adjoin (𝒮 0) ((𝒮 1 : Set S)) = ⊤) (d : ℤ) :
    (twistingSheafModule 𝒮 (-d) ⊗ twistingSheafModule 𝒮 d :
        (AlgebraicGeometry.Proj 𝒮).Modules) ≅
      SheafOfModules.unit (AlgebraicGeometry.Proj 𝒮).ringCatSheaf :=
  twistMultiplicationIso 𝒮
      (DCAG.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top 𝒮 hgen) (-d) d ≪≫
    eqToIso (congrArg (twistingSheaf 𝒮) (neg_add_cancel d)) ≪≫
      DCAG.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit 𝒮

end Twist

end AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.ProjectiveSpace.Cohomology

open AlgebraicGeometry.ProjectiveSpectrum.Proj

/-! ### The section of a homogeneous polynomial -/

/-- Over a domain the section of `𝒪(d)` on `ℙⁿ` given by a nonzero homogeneous polynomial is
nonzero. -/
theorem degreeSection_ne_zero (R : Type u) [CommRing R] [IsDomain R] (n d : ℕ)
    (F : polyGrading R n d) (hF : (F : MvPolynomial (Fin (n + 1)) R) ≠ 0) :
    degreeSection (polyGrading R n) d F ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero_of_degreeSection_eq_zero (polyGrading R n) F h
    (X_mem_one R n 0)
  rcases mul_eq_zero.1 hm with hx | hx
  · exact pow_ne_zero m (MvPolynomial.X_ne_zero (R := R) (0 : Fin (n + 1))) hx
  · exact hF hx

/-! ### Vanishing over the global functions -/

/-- A module is zero if it is zero after restriction of scalars. -/
private theorem isZero_of_isZero_restrictScalars {R' S' : Type u} [Ring R'] [Ring S']
    (f : R' →+* S') (A : ModuleCat.{u} S')
    (h : IsZero ((ModuleCat.restrictScalars f).obj A)) : IsZero A :=
  have hs : Subsingleton ((ModuleCat.restrictScalars f).obj A) :=
    ModuleCat.subsingleton_of_isZero h
  have : Subsingleton A := hs
  ModuleCat.isZero_of_subsingleton A

/-- If `H^q(ℙⁿ_k, 𝒪(d))` is zero as a vector space, then it is zero as a module over the global
functions. -/
theorem isZero_rightDerived_sections_twistingSheaf (k : Type u) [Field k] (n q : ℕ) (d : ℤ)
    (h : IsZero (twistCohomology k n d q)) :
    IsZero (((DCAG.Cohomology.sectionsFunctor
        (AlgebraicGeometry.Proj (polyGrading k n)) ⊤).rightDerived q).obj
      (twistingSheafModule (polyGrading k n) d)) :=
  isZero_of_isZero_restrictScalars (coeffScalar k n) _ h

/-- If `H^q(ℙⁿ_k, 𝒪)` is zero as a vector space, then it is zero as a module over the global
functions. -/
theorem isZero_rightDerived_sections_unit (k : Type u) [Field k] (n q : ℕ)
    (h : IsZero (twistCohomology k n 0 q)) :
    IsZero (((DCAG.Cohomology.sectionsFunctor
        (AlgebraicGeometry.Proj (polyGrading k n)) ⊤).rightDerived q).obj
      (SheafOfModules.unit (AlgebraicGeometry.Proj (polyGrading k n)).ringCatSheaf)) :=
  (isZero_of_isZero_restrictScalars (coeffScalar k n) _ h).of_iso
    (((DCAG.Cohomology.sectionsFunctor
      (AlgebraicGeometry.Proj (polyGrading k n)) ⊤).rightDerived q).mapIso
        (DCAG.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit
          (polyGrading k n)).symm)

/-! ### The two isomorphisms -/

section Boundary

variable (k : Type u) [Field k] (n : ℕ)

/-- For the zero scheme `i : Z ⟶ ℙⁿ_k` of a nonzero section of `𝒪(d)` one has
`H^q(ℙⁿ_k, i_* 𝒪_Z) ≅ H^{q+1}(ℙⁿ_k, 𝒪(-d))` if `H^q(ℙⁿ_k, 𝒪)` and `H^{q+1}(ℙⁿ_k, 𝒪)` are zero. -/
theorem nonempty_iso_rightDerived_pushforward_unit_zeroScheme (q : ℕ) (d : ℤ)
    (s : (twistingSheafModule (polyGrading k n) d).sections)
    (hs : s.eval (op ⊤) ≠ 0) (h₁ : IsZero (twistCohomology k n 0 q))
    (h₂ : IsZero (twistCohomology k n 0 (q + 1))) :
    Nonempty (((DCAG.Cohomology.sectionsFunctor
          (AlgebraicGeometry.Proj (polyGrading k n)) ⊤).rightDerived q).obj
        ((AlgebraicGeometry.Scheme.Modules.pushforward
            (zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
              (twistingSheafModule (polyGrading k n) d) (s.eval (op ⊤))).subschemeι).obj
          (SheafOfModules.unit (zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
                (twistingSheafModule (polyGrading k n) d)
                (s.eval (op ⊤))).subscheme.ringCatSheaf :
            (zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
              (twistingSheafModule (polyGrading k n) d)
              (s.eval (op ⊤))).subscheme.Modules)) ≅
      ((DCAG.Cohomology.sectionsFunctor
          (AlgebraicGeometry.Proj (polyGrading k n)) ⊤).rightDerived (q + 1)).obj
        (twistingSheafModule (polyGrading k n) (-d))) := by
  have hgen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) k
  obtain ⟨f, g, w, hse⟩ := AlgebraicGeometry.exists_shortExact_zeroScheme_unit_of_isRegularSection
    (AlgebraicGeometry.Proj (polyGrading k n)) (twistingSheafModule (polyGrading k n) d) s
    (AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero
      (twistingSheafModule (polyGrading k n) d) s hs)
    (twistingSheafModule (polyGrading k n) (-d)) (twistNegTensorIsoUnit (polyGrading k n) hgen d)
  exact DCAG.Cohomology.RightDerivedDelta.nonempty_iso_rightDerived hse
    (DCAG.Cohomology.sectionsFunctor (AlgebraicGeometry.Proj (polyGrading k n)) ⊤) q
    (isZero_rightDerived_sections_unit k n q h₁)
    (isZero_rightDerived_sections_unit k n (q + 1) h₂)

/-- For the zero scheme `i : Z ⟶ ℙⁿ_k` of a nonzero section of `𝒪(d)` one has
`H^q(ℙⁿ_k, 𝒪) ≅ H^q(ℙⁿ_k, i_* 𝒪_Z)` if `H^q(ℙⁿ_k, 𝒪(-d))` and `H^{q+1}(ℙⁿ_k, 𝒪(-d))` are zero. -/
theorem nonempty_iso_rightDerived_unit_pushforward_unit_zeroScheme (q : ℕ) (d : ℤ)
    (s : (twistingSheafModule (polyGrading k n) d).sections)
    (hs : s.eval (op ⊤) ≠ 0) (h₁ : IsZero (twistCohomology k n (-d) q))
    (h₂ : IsZero (twistCohomology k n (-d) (q + 1))) :
    Nonempty (((DCAG.Cohomology.sectionsFunctor
          (AlgebraicGeometry.Proj (polyGrading k n)) ⊤).rightDerived q).obj
        (SheafOfModules.unit (AlgebraicGeometry.Proj (polyGrading k n)).ringCatSheaf) ≅
      ((DCAG.Cohomology.sectionsFunctor
          (AlgebraicGeometry.Proj (polyGrading k n)) ⊤).rightDerived q).obj
        ((AlgebraicGeometry.Scheme.Modules.pushforward
            (zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
              (twistingSheafModule (polyGrading k n) d) (s.eval (op ⊤))).subschemeι).obj
          (SheafOfModules.unit (zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
                (twistingSheafModule (polyGrading k n) d)
                (s.eval (op ⊤))).subscheme.ringCatSheaf :
            (zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
              (twistingSheafModule (polyGrading k n) d)
              (s.eval (op ⊤))).subscheme.Modules))) := by
  have hgen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) k
  obtain ⟨f, g, w, hse⟩ := AlgebraicGeometry.exists_shortExact_zeroScheme_unit_of_isRegularSection
    (AlgebraicGeometry.Proj (polyGrading k n)) (twistingSheafModule (polyGrading k n) d) s
    (AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero
      (twistingSheafModule (polyGrading k n) d) s hs)
    (twistingSheafModule (polyGrading k n) (-d)) (twistNegTensorIsoUnit (polyGrading k n) hgen d)
  have := DCAG.Cohomology.RightDerivedDelta.isIso_rightDerived_map_g hse
    (DCAG.Cohomology.sectionsFunctor (AlgebraicGeometry.Proj (polyGrading k n)) ⊤) q
    (isZero_rightDerived_sections_twistingSheaf k n q (-d) h₁)
    (isZero_rightDerived_sections_twistingSheaf k n (q + 1) (-d) h₂)
  exact ⟨asIso (((DCAG.Cohomology.sectionsFunctor
    (AlgebraicGeometry.Proj (polyGrading k n)) ⊤).rightDerived q).map g)⟩

/-- A nonzero homogeneous polynomial of degree `d` defines a nonzero section of `𝒪(d)` with the same
zero scheme. -/
private theorem exists_section_eval_ne_zero_ideal_eq (d : ℕ) (F : polyGrading k n d)
    (hF : (F : MvPolynomial (Fin (n + 1)) k) ≠ 0)
    (J : (AlgebraicGeometry.Proj (polyGrading k n)).IdealSheafData)
    (hker : J = zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
      (twistingSheafModule (polyGrading k n) (d : ℤ))
      (degreeSection (polyGrading k n) d F)) :
    ∃ s : (twistingSheafModule (polyGrading k n) (d : ℤ)).sections, s.eval (op ⊤) ≠ 0 ∧
      J = zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
        (twistingSheafModule (polyGrading k n) (d : ℤ)) (s.eval (op ⊤)) :=
  have ht := DCAG.PresheafOfModules.sectionOfTop_val_top
    (twistingSheafModule (polyGrading k n) (d : ℤ)).val (degreeSection (polyGrading k n) d F)
  ⟨_, ht ▸ degreeSection_ne_zero k n d F hF, hker.trans (congrArg _ ht).symm⟩

/-- Let `Z ⊆ ℙⁿ_k` be the hypersurface of a nonzero homogeneous polynomial of degree `d`.  Then
`H^q(Z, 𝒪_Z) ≅ H^{q+1}(ℙⁿ_k, 𝒪(-d))` if `H^q(ℙⁿ_k, 𝒪)` and `H^{q+1}(ℙⁿ_k, 𝒪)` are zero. -/
theorem nonempty_structureSheafCohomologyIsoTwistCohomology (q d : ℕ)
    {Z : AlgebraicGeometry.Scheme.{u}}
    (i : Z ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [AlgebraicGeometry.IsClosedImmersion i]
    (F : polyGrading k n d) (hF : (F : MvPolynomial (Fin (n + 1)) k) ≠ 0)
    (hker : i.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
      (twistingSheafModule (polyGrading k n) (d : ℤ))
      (degreeSection (polyGrading k n) d F))
    (h₁ : IsZero (twistCohomology k n 0 q)) (h₂ : IsZero (twistCohomology k n 0 (q + 1))) :
    Nonempty (AlgebraicGeometry.structureSheafCohomology (i ≫ projToSpecCoeff k n) q ≅
      twistCohomology k n (-(d : ℤ)) (q + 1)) := by
  obtain ⟨s, hs, hJ⟩ := exists_section_eval_ne_zero_ideal_eq k n d F hF i.ker hker
  obtain ⟨δ⟩ := nonempty_iso_rightDerived_pushforward_unit_zeroScheme k n q (d : ℤ) s hs h₁ h₂
  exact ⟨AlgebraicGeometry.structureSheafCohomologyIsoCohomologyOverFieldSubscheme k
      (projToSpecCoeff k n) i _ hJ q ≪≫
    cohomologyOverFieldIsoRestrictScalarsCoeffScalar k n _ q ≪≫
    (ModuleCat.restrictScalars.{u} (coeffScalar k n)).mapIso δ⟩

/-- Let `Z ⊆ ℙⁿ_k` be the hypersurface of a nonzero homogeneous polynomial of degree `d`.  Then
`H^q(Z, 𝒪_Z) ≅ H^q(ℙⁿ_k, 𝒪)` if `H^q(ℙⁿ_k, 𝒪(-d))` and `H^{q+1}(ℙⁿ_k, 𝒪(-d))` are zero. -/
theorem nonempty_structureSheafCohomologyIsoTwistCohomologyZero (q d : ℕ)
    {Z : AlgebraicGeometry.Scheme.{u}}
    (i : Z ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [AlgebraicGeometry.IsClosedImmersion i]
    (F : polyGrading k n d) (hF : (F : MvPolynomial (Fin (n + 1)) k) ≠ 0)
    (hker : i.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
      (twistingSheafModule (polyGrading k n) (d : ℤ))
      (degreeSection (polyGrading k n) d F))
    (h₁ : IsZero (twistCohomology k n (-(d : ℤ)) q))
    (h₂ : IsZero (twistCohomology k n (-(d : ℤ)) (q + 1))) :
    Nonempty (AlgebraicGeometry.structureSheafCohomology (i ≫ projToSpecCoeff k n) q ≅
      twistCohomology k n 0 q) := by
  obtain ⟨s, hs, hJ⟩ := exists_section_eval_ne_zero_ideal_eq k n d F hF i.ker hker
  obtain ⟨ρ⟩ := nonempty_iso_rightDerived_unit_pushforward_unit_zeroScheme k n q (d : ℤ) s hs
    h₁ h₂
  exact ⟨AlgebraicGeometry.structureSheafCohomologyIsoCohomologyOverFieldSubscheme k
      (projToSpecCoeff k n) i _ hJ q ≪≫
    cohomologyOverFieldIsoRestrictScalarsCoeffScalar k n _ q ≪≫
    (ModuleCat.restrictScalars.{u} (coeffScalar k n)).mapIso ρ.symm ≪≫
    (ModuleCat.restrictScalars.{u} (coeffScalar k n)).mapIso
      (((DCAG.Cohomology.sectionsFunctor
          (AlgebraicGeometry.Proj (polyGrading k n)) ⊤).rightDerived q).mapIso
        (DCAG.AlgebraicGeometry.ProjEulerSequence.twistingSheafZeroIsoUnit
          (polyGrading k n)).symm)⟩

/-- For the hypersurface `Z ⊆ ℙⁿ_k` of a nonzero homogeneous polynomial of degree `d` the dimensions
of `H^q(Z, 𝒪_Z)` and `H^{q+1}(ℙⁿ_k, 𝒪(-d))` are equal if `H^q(ℙⁿ_k, 𝒪)` and `H^{q+1}(ℙⁿ_k, 𝒪)` are
zero. -/
theorem finrank_structureSheafCohomology_eq_finrank_twistCohomology_neg (q d : ℕ)
    {Z : AlgebraicGeometry.Scheme.{u}} (i : Z ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    [AlgebraicGeometry.IsClosedImmersion i]
    (F : polyGrading k n d) (hF : (F : MvPolynomial (Fin (n + 1)) k) ≠ 0)
    (hker : i.ker = zeroScheme (AlgebraicGeometry.Proj (polyGrading k n))
      (twistingSheafModule (polyGrading k n) (d : ℤ))
      (degreeSection (polyGrading k n) d F))
    (h₁ : IsZero (twistCohomology k n 0 q)) (h₂ : IsZero (twistCohomology k n 0 (q + 1))) :
    Module.finrank k (AlgebraicGeometry.structureSheafCohomology (i ≫ projToSpecCoeff k n) q) =
      Module.finrank k (twistCohomology k n (-(d : ℤ)) (q + 1)) :=
  (nonempty_structureSheafCohomologyIsoTwistCohomology k n q d i F hF hker h₁
    h₂).some.toLinearEquiv.finrank_eq

end Boundary

end DCAG.ProjectiveSpace.Cohomology
