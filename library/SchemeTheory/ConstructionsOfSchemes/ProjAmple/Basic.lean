/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjAmple/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistSection.NonvanishingEq
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.Divisors.ProjClosedSubschemeKernel
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleTensorPower.Basic

/-!
# The sheaf `𝒪(1)` on `Proj` of a ring generated in degree one is ample

Let `𝒮` be a graded ring such that `Proj 𝒮` is quasi-compact and covered by the opens `D₊(f)` with
`f` of degree one. Then `𝒪(1)` is ample; in particular `𝒪(1)` on `ℙⁿ_R` is ample for every ring `R`.

## Main results

* `isAmple_of_forall_exists_affine_nonvanishingOpen`: an invertible module `L` on a quasi-compact
  scheme is ample if every point lies in an affine nonvanishing locus of a global section of `L`.
* `isAmple_twistingModule_one`: if `Proj 𝒮` is quasi-compact and covered by the opens `D₊(f)` with
  `f` of degree one, then `𝒪(1)` is ample.

## References

* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- An invertible module `L` on a quasi-compact scheme is ample if every point lies in an affine
nonvanishing locus of a global section of `L`. -/
theorem isAmple_of_forall_exists_affine_nonvanishingOpen (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hcpt : CompactSpace X)
    (h : ∀ x : X, ∃ s : L.sections,
        x ∈ DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) L s ∧
          IsAffineOpen (DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) L s)) :
    IsAmple X L := by
  refine ⟨hcpt, fun x ↦ ?_⟩
  obtain ⟨s, hxs, haff⟩ := h x
  have e := DCAG.SheafOfModules.TensorPower.tensorPowerOneIso X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L
  have hnv : DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace)
        (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L ((1 : ℕ) : ℤ))
        (_root_.SheafOfModules.sectionsMap e.symm.hom s)
      = DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) L s :=
    DCAG.SheafOfModules.nonvanishingOpen_sectionsMap (X := X.toRingedSpace) e.symm s
  exact ⟨1, le_refl 1, _root_.SheafOfModules.sectionsMap e.symm.hom s, hnv.ge hxs,
    Eq.mp (congrArg (IsAffineOpen (X := X)) hnv).symm haff⟩

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.ProjAmple

section Graded

variable {S σ : Type u} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [DCAG.SheafOfModules.IsInvertible
    (AlgebraicGeometry.Proj 𝒮).toRingedSpace.presheaf
    (structureSheafRing (AlgebraicGeometry.Proj 𝒮).toRingedSpace).property
    (DCAG.ProjTwistSection.twistingModule 𝒮 1)]

/-- If `Proj 𝒮` is quasi-compact and covered by the opens `D₊(f)` with `f` of degree one, then
`𝒪(1)` is ample. -/
theorem isAmple_twistingModule_one
    (hcpt : CompactSpace (AlgebraicGeometry.Proj 𝒮))
    (hcov : ∀ x : ProjectiveSpectrum.top 𝒮,
      ∃ g : S, g ∈ 𝒮 1 ∧ x ∈ ProjectiveSpectrum.basicOpen 𝒮 g) :
    AlgebraicGeometry.Scheme.Modules.IsAmple (AlgebraicGeometry.Proj 𝒮)
      (DCAG.ProjTwistSection.twistingModule 𝒮 1) := by
  have hSt : DCAG.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj 𝒮).toRingedSpace.presheaf
      (structureSheafRing (AlgebraicGeometry.Proj 𝒮).toRingedSpace).property
      (DCAG.ProjTwistSection.twistingModule 𝒮 1) := inferInstance
  refine AlgebraicGeometry.Scheme.Modules.isAmple_of_forall_exists_affine_nonvanishingOpen
    _ _ hcpt fun x ↦ ?_
  obtain ⟨g, hg, hxg⟩ := hcov x
  have key := DCAG.ProjTwistSection.nonvanishingOpen_homogeneousSection_eq_basicOpen
    𝒮 g hg hcov
  exact ⟨DCAG.ProjTwistSection.homogeneousSection 𝒮 g hg, key.ge hxg,
    Eq.mp (congrArg (IsAffineOpen (X := AlgebraicGeometry.Proj 𝒮)) key).symm
      (DCAG.AlgebraicGeometry.ProjDegreeOne.isAffineOpen_basicOpen_degreeOne 𝒮 g hg)⟩

end Graded

section ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

/-- `ℙⁿ_R` is quasi-compact: its structure morphism to `Spec` of the degree-zero part is
quasi-compact, because a polynomial ring in finitely many variables is of finite type over that
degree-zero part (`MvPolynomial.finiteType_of_homogeneousSubmodule_zero`), and the base is
quasi-compact. -/
public theorem compactSpace_proj_polyGrading :
    CompactSpace (AlgebraicGeometry.Proj
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :=
  AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace
    (AlgebraicGeometry.Proj.toSpecZero
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))

/-- Every point of `ℙⁿ_R` lies in the standard open of a degree-one element, namely of one of the
homogeneous coordinates: those standard opens already cover, by [Stacks, Tag 01NG]. -/
@[ega "II 3.1.6" "special case"]
public theorem exists_mem_basicOpen_degreeOne_polyGrading
    (x : ProjectiveSpectrum.top (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)) :
    ∃ g, g ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1 ∧
      x ∈ ProjectiveSpectrum.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) g := by
  have hx : x ∈ (⨆ i : Fin (n + 1),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X i)) := by
    rw [DCAG.ProjectiveChart.iSup_basicOpen_X_eq_top R n]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨MvPolynomial.X i, DCAG.ProjectiveChart.X_mem_degree_one R i, hi⟩

/-- The sheaf `𝒪(1)` on `ℙⁿ_R` is invertible. -/
instance isInvertible_twistingModule_one_polyGrading :
    DCAG.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).toRingedSpace.presheaf
      (structureSheafRing (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).toRingedSpace).property
      (DCAG.ProjTwistSection.twistingModule
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 1) :=
  AlgebraicGeometry.ProjectiveSpectrum.Proj.projectiveSpace_isInvertible_twistingSheaf
    R (n + 1) 1

/-- **`𝒪(1)` is an ample invertible sheaf on `ℙⁿ_R`, for every commutative ring `R`.** This is
the sentence the source's proof of the quotient-of-twists clause of [Stacks, Tag 01YS] opens
with, and it holds for the reason the source gives: projective space is covered by the standard
affine opens `D₊(Tᵢ)`, which are the nonvanishing loci of the coordinates viewed as global
sections of `𝒪(1)`. -/
public theorem isAmple_twistingModule_one_polyGrading :
    AlgebraicGeometry.Scheme.Modules.IsAmple
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
      (DCAG.ProjTwistSection.twistingModule
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) 1) :=
  isAmple_twistingModule_one _ (compactSpace_proj_polyGrading R n)
    (exists_mem_basicOpen_degreeOne_polyGrading R n)

end ProjectiveSpace

end DCAG.ProjAmple

end
