/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/CanonicalSectionNonvanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.Basic
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.InvertibleSheaf
public import SchemeTheory.Divisors.NormalSheafEvaluation
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.Varieties.AmpleCurve.Basic
public import SchemeTheory.Varieties.ComponentIntersectionDimensionOne.Basic
public import SchemeTheory.Varieties.ProjectiveSpaceSections.Preimage

/-!
# The nonvanishing locus of the canonical section

Let `D` be an effective Cartier divisor on a scheme `X`. The canonical section of `𝒪_X(D)` generates
it exactly at the points outside `D`.

## Main definitions

* `DCAG.Divisors.canonicalSections`: the canonical section, as a compatible family of sections.

## Main results

* `DCAG.Divisors.stacksIsInvertible_invertibleSheaf`
* `DCAG.Divisors.nonvanishingLocus_canonicalSections`

## References

* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 01WT](https://stacks.math.columbia.edu/tag/01WT)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0A27](https://stacks.math.columbia.edu/tag/0A27)
* [Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace (sheafifyUnit)

universe u

namespace DCAG.SheafOfModules

variable {X : Scheme.{u}} (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))

/-- The pairing given by the evaluation of the dual of `M` maps `a ⊗ b` to `a b`. -/
theorem tensorPairing_evaluationIso
    [IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property M]
    (W : Opens X.carrier)
    (a : (dualSheaf X.presheaf (structureSheafRing X.toRingedSpace).property M).val.obj (op W))
    (b : M.val.obj (op W)) :
    tensorPairing (Scheme.evaluationIso X M) W a b
      = evalSection X.presheaf M.val
          (SheafOfModules.unit (structureSheafRing X.toRingedSpace)).val (op W) a b :=
  evaluation_toSheafify X.presheaf (structureSheafRing X.toRingedSpace).property M (op W) a b

end DCAG.SheafOfModules

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D : X.IdealSheafData)

/-- The canonical section of `𝒪_X(D)`, as the family of its restrictions. -/
noncomputable def canonicalSections : (invertibleSheaf D).sections :=
  DCAG.SheafOfModules.sectionsOfTop (X := X.toRingedSpace) (invertibleSheaf D)
    (canonicalSection D)

/-- The canonical section over an open `W` is the inclusion of the ideal sheaf in the functions. -/
theorem evalSection_canonicalSections (W : Opens X.carrier)
    (b : (negativeTwist D).val.obj (op W)) :
    DCAG.SheafOfModules.evalSection X.presheaf (negativeTwist D).val
        (SheafOfModules.unit (structureSheafRing X.toRingedSpace)).val (op W)
        ((canonicalSections D).eval (op W)) b
      = ((idealInclusion D).val.app (op W)).hom b := rfl

/-- The inverse of `kernelIdealSheafIso D` is compatible with the inclusions in `𝒪_X`. -/
theorem idealInclusion_val_app_kernelIdealSheafIso_inv (W : Opens X.carrier)
    (z : (kernelIdealSheaf D).val.obj (op W)) :
    ((idealInclusion D).val.app (op W)).hom
        ((kernelIdealSheafIso D).inv.val.app (op W) z) = kernelSection D z :=
  congrArg (fun φ : kernelIdealSheaf D ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace) ↦
      (φ.val.app (op W)).hom z)
    (IsLimit.conePointUniqueUpToIso_inv_comp
      (kernelIsKernel (structureSheafHomOfIdealSheafData D))
      (_root_.SheafOfModules.kerIsLimit (structureSheafHomOfIdealSheafData D))
      WalkingParallelPair.zero)

/-- The isomorphism `kernelIdealSheafIso D` is compatible with the inclusions in `𝒪_X`. -/
theorem kernelSection_kernelIdealSheafIso_hom (W : Opens X.carrier)
    (b : (negativeTwist D).val.obj (op W)) :
    kernelSection D ((kernelIdealSheafIso D).hom.val.app (op W) b)
      = ((idealInclusion D).val.app (op W)).hom b :=
  congrArg (fun φ : DCAG.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom ⟶
        SheafOfModules.unit (structureSheafRing X.toRingedSpace) ↦ (φ.val.app (op W)).hom b)
    (IsLimit.conePointUniqueUpToIso_hom_comp
      (kernelIsKernel (structureSheafHomOfIdealSheafData D))
      (_root_.SheafOfModules.kerIsLimit (structureSheafHomOfIdealSheafData D))
      WalkingParallelPair.zero)

/-- The function `1` on `W` is given by a section of the ideal sheaf if and only if its restriction
to `D` is zero. -/
theorem exists_idealInclusion_eq_unitSection_iff (W : Opens X.carrier) :
    (∃ b : (negativeTwist D).val.obj (op W),
        ((idealInclusion D).val.app (op W)).hom b
          = DCAG.SheafOfModules.unitSection X.toRingedSpace W) ↔
      (1 : Γ(X, W)) ∈ RingHom.ker (D.subschemeι.app W).hom := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun h ↦
    ⟨(kernelIdealSheafIso D).inv.val.app (op W) (mkKernelSection D 1 h), ?_⟩⟩
  · have h := kernelSection_mem D ((kernelIdealSheafIso D).hom.val.app (op W) b)
    rwa [kernelSection_kernelIdealSheafIso_hom, hb] at h
  · exact (idealInclusion_val_app_kernelIdealSheafIso_inv D W _).trans
      (kernelSection_mkKernelSection D 1 h)

/-- A point has a neighborhood on which the restriction of `1` to `D` is zero if and only if it lies
outside `D`. -/
theorem exists_one_mem_ker_iff_notMem_supportSet (x : X) :
    (∃ (W : Opens X.carrier) (_ : x ∈ W),
        (1 : Γ(X, W)) ∈ RingHom.ker (D.subschemeι.app W).hom) ↔ x ∉ D.supportSet := by
  constructor
  · rintro ⟨W, hxW, h1⟩ hx
    obtain ⟨-, ⟨U, hU, rfl⟩, hxU, hUW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
    have h2 := mem_ker_app_res D (show U ≤ W from hUW) h1
    rw [map_one, D.ker_subschemeι_app ⟨U, hU⟩] at h2
    rw [Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := ⟨U, hU⟩) hxU,
      Scheme.mem_zeroLocus_iff] at hx
    exact hx 1 h2 (by rw [X.basicOpen_one]; exact hxU)
  · intro hx
    obtain ⟨-, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    obtain ⟨g, hxg, htop⟩ := exists_basicOpen_ideal_eq_top D ⟨V, hV⟩ x hxV hx
    refine ⟨(X.affineBasicOpen (U := ⟨V, hV⟩) g).1, hxg,
      mem_ker_app_of_ideal_eq_span D (X.affineBasicOpen (U := ⟨V, hV⟩) g).2 (by simp [htop])⟩

section EffectiveCartier

variable [hD : IsEffectiveCartierDivisor D]

/-- The sheaf `𝒪_X(D)` is invertible over the structure presheaf. -/
instance stacksIsInvertible_invertibleSheaf :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property (invertibleSheaf D) :=
  DCAG.SheafOfModules.isInvertible_of_tensorIsoUnit X.sheaf.obj
    (structureSheafRing X.toRingedSpace).property (invertibleSheaf D) (negativeTwist D)
    (invertibleSheafPairing' D)

/-- The canonical section generates `𝒪_X(D)` at a point if and only if `1` is a section of the ideal
sheaf near the point. -/
theorem mem_nonvanishingLocus_canonicalSections_iff (x : X) :
    x ∈ DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) (invertibleSheaf D)
        (canonicalSections D) ↔
      ∃ (W : Opens X.carrier) (_ : x ∈ W) (b : (negativeTwist D).val.obj (op W)),
        ((idealInclusion D).val.app (op W)).hom b
          = DCAG.SheafOfModules.unitSection X.toRingedSpace W := by
  have := stacksIsInvertible_negativeTwist D
  exact (DCAG.SheafOfModules.mem_nonvanishingLocus_iff
    (X := X.toRingedSpace) (L := invertibleSheaf D) (N := negativeTwist D)
    (DCAG.SheafOfModules.Scheme.evaluationIso X (negativeTwist D))
    (canonicalSections D) x).trans
    (exists_congr fun W ↦ exists_congr fun _ ↦ exists_congr fun b ↦
      Eq.congr_left
        ((DCAG.SheafOfModules.tensorPairing_evaluationIso (negativeTwist D) W
            ((canonicalSections D).eval (op W)) b).trans
          (evalSection_canonicalSections D W b)))

/-- The canonical section generates `𝒪_X(D)` exactly outside `D`. -/
theorem nonvanishingLocus_canonicalSections :
    DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) (invertibleSheaf D)
        (canonicalSections D) = (D.supportSet)ᶜ := by
  ext x
  rw [mem_nonvanishingLocus_canonicalSections_iff, Set.mem_compl_iff,
    ← exists_one_mem_ker_iff_notMem_supportSet]
  exact exists_congr fun W ↦ exists_congr fun _ ↦
    exists_idealInclusion_eq_unitSection_iff D W

/-- The open on which the canonical section generates `𝒪_X(D)` is the complement of `D`. -/
theorem nonvanishingChart_canonicalSections :
    (DCAG.ProjectiveSpaceSections.nonvanishingChart (invertibleSheaf D)
      (canonicalSections D) : Set X) = (D.supportSet)ᶜ :=
  nonvanishingLocus_canonicalSections D

end EffectiveCartier

end DCAG.Divisors

end
