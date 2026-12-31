/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/SerreComputation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cech.ComplexComparison
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.ModuleValuedAlternatingComparison
public import Preliminaries.DerivedCategories.RestrictScalarsHomology
public import SchemeTheory.CohomologyOfSchemes.ChartSectionsLinear
public import SchemeTheory.CohomologyOfSchemes.OrderedCechMonomialModel
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.CechCohomologyIso
public import SchemeTheory.CohomologyOfSchemes.TwistCechComplex

public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.SliceScalarAction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The cohomology of the twisting sheaves

Let `R` be a ring, `n = m + 1`, and `d : ℤ`.  The cohomology `H^q(ℙⁿ_R, 𝒪(d))` is an `R`-module by
the structure morphism.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.twistCohomology`: the `R`-module `H^q(ℙⁿ_R, 𝒪(d))`.
* `DCAG.ProjectiveSpace.Cohomology.twistCohomologyIsoLaurentHomology`: its isomorphism with the
  homology of the Čech complex in monomials.
* `DCAG.ProjectiveSpace.Cohomology.SerreTwistCohomology`: the values of the cohomology in all
  degrees.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.serreTwistCohomology`: the cohomology is the part of degree `d`
  of `R[T₀, …, Tₙ]` in degree zero, the dual of the part of degree `-n - 1 - d` in degree `n`, and
  zero in the other degrees.

## References

* [Stacks Project, Tag 01XU](https://stacks.math.columbia.edu/tag/01XU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.CechSheaf DCAG.ProjectiveCohomology

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] HasDerivedCategory.standard

namespace DCAG.ProjectiveSpace.Cohomology

/-! ### The coefficients as scalars on the Čech cochains -/

/-- The structure sheaf of `ℙⁿ_R` as a sheaf of rings; reducible, for the unification of module
categories. -/
abbrev projRingSheaf (R : Type u) [CommRing R] (n : ℕ) :=
  (sheafCompose (Opens.grothendieckTopology ↑(ProjectiveSpectrum.top (polyGrading R n)))
      (forget₂ CommRingCat RingCat)).obj
    (ProjectiveSpectrum.Proj.structureSheaf (polyGrading R n))

/-- The homomorphism from `R` to the global sections of the structure sheaf of `ℙⁿ_R`. -/
def coeffScalar (R : Type u) [CommRing R] (n : ℕ) : R →+* SectionRing (projRingSheaf R n) ⊤ :=
  coeffToGlobalSections R n

/-- The isomorphism of the sections of `𝒪(d)` over a standard open with the coefficients of Laurent
monomials is `R`-linear. -/
theorem chartSectionsAddEquivTwistChart_coeffScalar_smul (R : Type u) [CommRing R] (n : ℕ)
    (d : ℤ) (s : Finset (Fin (n + 1))) (hs : s.Nonempty) (r : R)
    (x : ToType ((abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)).obj
      (op (ProjectiveSpectrum.basicOpen (polyGrading R n) (chartDenom R n s))))) :
    chartSectionsAddEquivTwistChart R n d s hs
        (letI := sectionsModuleOfLE
          (⊤ : Opens ↑(ProjectiveSpectrum.top (polyGrading R n)))
          (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)
          (W := ProjectiveSpectrum.basicOpen (polyGrading R n) (chartDenom R n s)) le_top
         coeffScalar R n r • x)
      = r • chartSectionsAddEquivTwistChart R n d s hs x :=
  (congrArg (chartSectionsAddEquivTwistChart R n d s hs)
      (smul_sectionsModuleOfLE (⊤ : Opens ↑(ProjectiveSpectrum.top (polyGrading R n)))
        (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)
        (W := ProjectiveSpectrum.basicOpen (polyGrading R n) (chartDenom R n s)) le_top
        (coeffScalar R n r) x)).trans
    (chartSectionsAddEquivTwistChart_smul R n d s hs r x)

/-! ### The cohomology of a twist as an `R`-module -/

/-- The `R`-module `H^q(ℙⁿ_R, 𝒪(d))`. -/
abbrev twistCohomology (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (q : ℕ) : ModuleCat.{u} R :=
  (ModuleCat.restrictScalars.{u} (coeffScalar R n)).obj
    (((DCAG.Cohomology.sectionsFunctor (AlgebraicGeometry.Proj (polyGrading R n))
        ⊤).rightDerived q).obj (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d))

/-- The ordered Čech complex of `𝒪(d)` for the standard covering of `ℙⁿ_R`. -/
abbrev twistOrderedComplex (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :=
  orderedModuleComplex (⊤ : (AlgebraicGeometry.Proj (polyGrading R n)).Opens)
    (basicOpenXAtUniverse R n) (iSup_basicOpenXAtUniverse_eq_top R n).symm
    (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)

/-- The isomorphism of the cohomology of `𝒪(d)` with the homology of the ordered Čech complex, over
the ring of global functions. -/
def sheafCohomologyIsoOrderedHomology (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (q : ℕ) :
    (((DCAG.Cohomology.sectionsFunctor (AlgebraicGeometry.Proj (polyGrading R n))
          ⊤).rightDerived q).obj (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)) ≅
      (twistOrderedComplex R n d).homology q :=
  (DCAG.ProjectiveCohomology.cechHomologyIsoRightDerivedTwistingSheaf R n d q).trans
    (orderedCechHomologyModuleIso (⊤ : (AlgebraicGeometry.Proj (polyGrading R n)).Opens)
      (basicOpenXAtUniverse R n) (iSup_basicOpenXAtUniverse_eq_top R n).symm
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d) q).symm

/-- The isomorphism of the `R`-module `H^q(ℙⁿ_R, 𝒪(d))` with the homology of the ordered Čech
complex. -/
def twistCohomologyIsoOrderedHomology (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (q : ℕ) :
    twistCohomology R n d q ≅
      (((ModuleCat.restrictScalars.{u} (coeffScalar R n)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (twistOrderedComplex R n d)).homology q :=
  (ModuleCat.restrictScalars.{u} (coeffScalar R n)).mapIso
      (sheafCohomologyIsoOrderedHomology R n d q) ≪≫
    (DCAG.Homology.RestrictScalars.restrictScalarsHomologyIso (coeffScalar R n)
      (twistOrderedComplex R n d) q).symm

/-! ### The monomial model of the ordered Čech complex, `R`-linearly -/

/-- The isomorphism of a term of the ordered Čech complex with the coefficients of Laurent monomials
is `R`-linear. -/
theorem ordInterChartAddEquiv_coeffScalar_smul (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ)
    (i : CechCochains.OrdIndex (I := ULift.{u} (Fin (n + 1))) p) (r : R)
    (u : twistInterSections R n d i.1) :
    letI := sectionsModuleOfLE (⊤ : Opens ↑(ProjectiveSpectrum.top (polyGrading R n)))
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)
      (W := CechCochains.inter (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
        (basicOpenXAtUniverse R n) i.1) le_top
    ordInterChartAddEquiv R n d p i (coeffScalar R n r • u)
      = r • ordInterChartAddEquiv R n d p i u := by
  have hres := res_smul (⊤ : Opens ↑(ProjectiveSpectrum.top (polyGrading R n)))
    (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)
    (W := ProjectiveSpectrum.basicOpen (polyGrading R n)
      (chartDenom R n (Finset.image (chartIndices i.1) Finset.univ)))
    (W' := CechCochains.inter (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
      (basicOpenXAtUniverse R n) i.1)
    le_top le_top
    (inter_eq_basicOpen_chartDenom R n p i.1 (strictMono_chartIndices i.2).injective).ge
    (coeffScalar R n r) u
  let e : twistChart R n d (↑(Finset.image (chartIndices i.1) Finset.univ) : Set (Fin (n + 1)))
      ≃ₗ[R] twistChart R n d (Set.range (chartIndices i.1)) :=
    LinearEquiv.ofEq _ _ (congrArg (twistChart R n d)
      (coe_image_univ_eq_range (chartIndices i.1)))
  exact (congrArg e ((congrArg (chartSectionsAddEquivTwistChart R n d
        (Finset.image (chartIndices i.1) Finset.univ)
        (image_univ_nonempty (chartIndices i.1))) hres).trans
      (chartSectionsAddEquivTwistChart_coeffScalar_smul R n d
        (Finset.image (chartIndices i.1) Finset.univ)
        (image_univ_nonempty (chartIndices i.1)) r _))).trans (e.map_smul r _)

/-- The isomorphism of `R`-modules of the ordered Čech cochains of `𝒪(d)` with the cochains in
monomials. -/
def twistOrdCochainLinearEquiv (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ) :
    (((ModuleCat.restrictScalars.{u} (coeffScalar R n)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (twistOrderedComplex R n d)).X p ≃ₗ[R]
      laurentCechCochains R n d p where
  toFun := twistOrdCochainEquiv R n d p
  map_add' := (twistOrdCochainEquiv R n d p).map_add
  invFun := (twistOrdCochainEquiv R n d p).symm
  left_inv := (twistOrdCochainEquiv R n d p).left_inv
  right_inv := (twistOrdCochainEquiv R n d p).right_inv
  map_smul' r s := by
    refine (ordChartEquiv R n d p).injective ?_
    refine ((ordChartEquiv_twistOrdCochainEquiv R n d p _).trans ?_).trans
      (((ordChartEquiv R n d p).map_smul r (twistOrdCochainEquiv R n d p s)).trans
        (congrArg (fun z => r • z)
          (ordChartEquiv_twistOrdCochainEquiv R n d p s))).symm
    refine funext fun i => ?_
    exact ordInterChartAddEquiv_coeffScalar_smul R n d p (ordIndexUp n p i) r
      (s (ordIndexUp n p i))

/-- The isomorphism of the ordered Čech cochains of `𝒪(d)` with the cochains in monomials, in the
category of `R`-modules. -/
def twistOrdCochainModuleIso (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (p : ℕ) :
    (((ModuleCat.restrictScalars.{u} (coeffScalar R n)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (twistOrderedComplex R n d)).X p ≅
      ModuleCat.of R (laurentCechCochains R n d p) :=
  LinearEquiv.toModuleIso (twistOrdCochainLinearEquiv R n d p)

/-- The isomorphism of the ordered Čech complex of `𝒪(d)` with the Čech complex in monomials. -/
def twistOrderedComplexIsoLaurent (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) :
    ((ModuleCat.restrictScalars.{u} (coeffScalar R n)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (twistOrderedComplex R n d) ≅ laurentCechComplex R n d :=
  HomologicalComplex.Hom.isoOfComponents (twistOrdCochainModuleIso R n d) fun {i j} hij => by
    obtain rfl : i + 1 = j := hij
    rw [laurentCechComplex_d]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun s => ?_
    have hd : (twistOrderedComplex R n d).d i (i + 1)
        = ordModuleDiff (⊤ : (AlgebraicGeometry.Proj (polyGrading R n)).Opens)
          (basicOpenXAtUniverse R n) (iSup_basicOpenXAtUniverse_eq_top R n).symm
          (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d) i :=
      orderedModuleComplex_d _ _ _ _ i
    have hD : ConcreteCategory.hom
          ((((ModuleCat.restrictScalars.{u} (coeffScalar R n)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj (twistOrderedComplex R n d)).d i (i + 1)) s
        = CechCochains.ordD (X := TopCat.of (AlgebraicGeometry.Proj (polyGrading R n)))
          (basicOpenXAtUniverse R n)
          (abSections (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d)) i s :=
      congrArg (fun m => ConcreteCategory.hom
        ((ModuleCat.restrictScalars.{u} (coeffScalar R n)).map m) s) hd
    exact (twistOrdCochainEquiv_ordD R n d i s).symm.trans
      (congrArg (twistOrdCochainEquiv R n d (i + 1)) hD.symm)

/-- The isomorphism of `H^q(ℙⁿ_R, 𝒪(d))` with the homology of the Čech complex in monomials. -/
def twistCohomologyIsoLaurentHomology (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (q : ℕ) :
    twistCohomology R n d q ≅ (laurentCechComplex R n d).homology q :=
  twistCohomologyIsoOrderedHomology R n d q ≪≫
    HomologicalComplex.homologyMapIso (twistOrderedComplexIsoLaurent R n d) q

/-! ### The three cases -/

/-- The values of the cohomology of `𝒪(d)` on `ℙⁿ_R` for `n = m + 1`: the part of degree `d` of
`R[T₀, …, Tₙ]` in degree zero, the dual of the part of degree `-n - 1 - d` in degree `n`, and zero
in the other degrees. -/
structure SerreTwistCohomology (R : Type u) [CommRing R] (m : ℕ) (d : ℤ) where
  /-- `H⁰(ℙⁿ_R, 𝒪(d))` is the degree-`d` part of `R[T₀, …, Tₙ]`. -/
  degreeZero : twistCohomology R (m + 1) d 0 ≅
    ModuleCat.of R (twistChart R (m + 1) d (∅ : Set (Fin (m + 1 + 1))))
  /-- `H^q(ℙⁿ_R, 𝒪(d)) = 0` for `q ≠ 0, n`. -/
  vanishing : ∀ q : ℕ, q + 1 ≠ m + 1 → IsZero (twistCohomology R (m + 1) d (q + 1))
  /-- `Hⁿ(ℙⁿ_R, 𝒪(d))` is `Hom_R((R[T₀, …, Tₙ])_{-n-1-d}, R)`. -/
  degreeTop : twistCohomology R (m + 1) d (m + 1) ≅
    ModuleCat.of R (twistChart R (m + 1) (-d - (((m + 1 : ℕ) : ℤ) + 1))
      (∅ : Set (Fin (m + 1 + 1))) →ₗ[R] R)
  /-- The degree-zero case with the polynomials written as homogeneous polynomials. -/
  degreeZeroPolynomial : 0 ≤ d → (twistCohomology R (m + 1) d 0 ≅
    ModuleCat.of R (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R d.toNat))
  /-- The top-degree case with the polynomials written as homogeneous polynomials. -/
  degreeTopPolynomial : d ≤ -((m + 1 : ℕ) : ℤ) - 1 → (twistCohomology R (m + 1) d (m + 1) ≅
    ModuleCat.of R (MvPolynomial.homogeneousSubmodule (Fin (m + 1 + 1)) R
      (-d - (((m + 1 : ℕ) : ℤ) + 1)).toNat →ₗ[R] R))

/-- **Stacks 01XU.** For `n = m + 1`, the cohomology of `𝒪(d)` on `ℙⁿ_R` is the part of degree `d`
of `R[T₀, …, Tₙ]` in degree zero, the dual of the part of degree `-n - 1 - d` in degree `n`, and
zero in the other degrees. -/
@[stacks 01XU, ega "III 2.1.13" "more general", sga "7 XIX 1.2" "special case"]
def serreTwistCohomology (R : Type u) [CommRing R] (m : ℕ) (d : ℤ) :
    SerreTwistCohomology R m d where
  degreeZero := twistCohomologyIsoLaurentHomology R (m + 1) d 0 ≪≫ homologyZeroIso R m d
  vanishing _ hq := (twistCohomologyIsoLaurentHomology R (m + 1) d _).isZero_iff.2
    (isZero_homology_laurentCechComplex hq)
  degreeTop := twistCohomologyIsoLaurentHomology R (m + 1) d (m + 1) ≪≫ homologyTopIso R m d
  degreeZeroPolynomial hd := twistCohomologyIsoLaurentHomology R (m + 1) d 0 ≪≫
    homologyZeroIso R m d ≪≫ (twistChartEmptyLinearEquiv (R := R) (m + 1) hd).toModuleIso
  degreeTopPolynomial hd := twistCohomologyIsoLaurentHomology R (m + 1) d (m + 1) ≪≫
    homologyTopIso R m d ≪≫
      (twistChartEmptyLinearEquiv (R := R) (m + 1)
        (d := -d - (((m + 1 : ℕ) : ℤ) + 1)) (by lia)).dualMap.symm.toModuleIso

end DCAG.ProjectiveSpace.Cohomology

end
