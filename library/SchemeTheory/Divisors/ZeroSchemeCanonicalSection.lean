/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/ZeroSchemeCanonicalSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import SchemeTheory.Divisors.ZeroSchemeRegular

/-!
# The zero scheme of the canonical section

Let `D` be an effective Cartier divisor on a scheme `X`. The zero scheme of the canonical section of
`𝒪_X(D)` is `D`, and this section is regular.

## Main definitions

* `DCAG.Divisors.evalPairing`: the pairing of `𝒪_X(D)` with the ideal sheaf of `D`.

## Main results

* `DCAG.Divisors.zeroScheme_canonicalSection'`
* `DCAG.Divisors.isRegularSection_canonicalSections`

## References

* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 02OR](https://stacks.math.columbia.edu/tag/02OR)
* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk)

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D : X.IdealSheafData)

/-- The sheaf `𝒪_X(D)` as a module on the scheme `X`. -/
noncomputable abbrev modulesInvertibleSheaf : X.Modules := invertibleSheaf D

/-- The function given by a section of the ideal sheaf of `D`. -/
noncomputable abbrev idealInclusionValue (V : Opens X.carrier)
    (b : (negativeTwist D).val.obj (op V)) : Γ(X, V) :=
  ((idealInclusion D).val.app (op V)).hom b

/-- The pairing of a section of `𝒪_X(D)` with one of the ideal sheaf of `D`. -/
noncomputable abbrev evalPairing (V : Opens X.carrier) (z : Γ(modulesInvertibleSheaf D, V))
    (b : (negativeTwist D).val.obj (op V)) : Γ(X, V) :=
  DCAG.SheafOfModules.evalSection X.presheaf (negativeTwist D).val
    (SheafOfModules.unit (structureSheafRing X.toRingedSpace)).val (op V) z b

/-- The pairing is linear in the section of `𝒪_X(D)`. -/
theorem evalPairing_smul (V : Opens X.carrier) (c : Γ(X, V))
    (z : Γ(modulesInvertibleSheaf D, V)) (b : (negativeTwist D).val.obj (op V)) :
    evalPairing D V (c • z) b = c • evalPairing D V z b :=
  DCAG.SheafOfModules.evalSection_smul_left X.presheaf (negativeTwist D).val
    (SheafOfModules.unit (structureSheafRing X.toRingedSpace)).val (op V) c z b

/-- The pairing with the canonical section is the inclusion of the ideal sheaf in the functions. -/
theorem evalPairing_canonicalSections (V : Opens X.carrier)
    (b : (negativeTwist D).val.obj (op V)) :
    evalPairing D V ((canonicalSections D).eval (op V)) b = idealInclusionValue D V b :=
  evalSection_canonicalSections D V b

/-- Over an affine open, the ideal of `D` consists of the functions given by the sections of the
ideal sheaf. -/
theorem mem_ideal_iff_exists_idealInclusionValue (V : X.affineOpens) (t : Γ(X, V.1)) :
    t ∈ D.ideal V ↔
      ∃ b : (negativeTwist D).val.obj (op V.1), idealInclusionValue D V.1 b = t := by
  rw [← D.ker_subschemeι_app V]
  refine ⟨fun ht ↦ ⟨(kernelIdealSheafIso D).inv.val.app (op V.1) (mkKernelSection D t ht),
    (idealInclusion_val_app_kernelIdealSheafIso_inv D V.1 _).trans
      (kernelSection_mkKernelSection D t ht)⟩, ?_⟩
  rintro ⟨b, rfl⟩
  have h := kernelSection_mem D ((kernelIdealSheafIso D).hom.val.app (op V.1) b)
  rwa [kernelSection_kernelIdealSheafIso_hom] at h

/-- The value of `canonicalSections D` on `X` is the canonical section. -/
theorem canonicalSections_eval_top :
    (canonicalSections D).eval (op (⊤ : Opens X.carrier)) = canonicalSection D :=
  DCAG.SheafOfModules.sectionsOfTop_eval_top (invertibleSheaf D) (canonicalSection D)

variable [hD : IsEffectiveCartierDivisor D]

/-- If a generator `w` of `𝒪_X(D)` over an affine open `V` has pairing `1` with a section of the
ideal sheaf, then the zero scheme of the canonical section and `D` have the same ideal over `V`. -/
theorem ideal_zeroScheme_canonicalSection_eq_of_evalPairing_eq_one (V : X.affineOpens)
    (w : Γ(modulesInvertibleSheaf D, V.1)) (v : (negativeTwist D).val.obj (op V.1))
    (hone : evalPairing D V.1 w v = 1)
    (hbij : Function.Bijective fun c : Γ(X, V.1) ↦ c • w) :
    (zeroScheme X (modulesInvertibleSheaf D) (canonicalSection D)).ideal V = D.ideal V := by
  obtain ⟨r, hr⟩ := hbij.2 ((canonicalSections D).eval (op V.1))
  have hr' : r • w = (canonicalSections D).eval (op V.1) := hr
  have hpair : ∀ b, idealInclusionValue D V.1 b = r * evalPairing D V.1 w b := fun b ↦ by
    rw [← evalPairing_canonicalSections, ← hr', evalPairing_smul, smul_eq_mul]
  have hzs : (zeroScheme X (modulesInvertibleSheaf D) (canonicalSection D)).ideal V
      = Ideal.span {r} := by
    let e := LinearEquiv.ofBijective
      (LinearMap.toSpanSingleton Γ(X, V.1) Γ(modulesInvertibleSheaf D, V.1) w) hbij
    exact zeroScheme_ideal_of_trivialization X (modulesInvertibleSheaf D) (canonicalSection D)
      V e.symm _ (by
        change e.symm ((canonicalSections D).eval (op V.1)) = r
        rw [← hr']; exact e.symm_apply_apply _)
  rw [hzs]
  refine le_antisymm (Ideal.span_le.mpr ?_) fun t ht ↦ ?_
  · rintro t ht
    rcases Set.mem_singleton_iff.mp ht with rfl
    refine (mem_ideal_iff_exists_idealInclusionValue D V _).mpr ⟨v, ?_⟩
    rw [hpair, hone, mul_one]
  · obtain ⟨b, rfl⟩ := (mem_ideal_iff_exists_idealInclusionValue D V t).mp ht
    rw [hpair]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

/-- Every point has an affine neighborhood over which the zero scheme of the canonical section and
`D` have the same ideal. -/
theorem exists_affineOpen_ideal_zeroScheme_canonicalSection_eq (x : X) :
    ∃ V : X.affineOpens, x ∈ V.1 ∧
      (zeroScheme X (modulesInvertibleSheaf D) (canonicalSection D)).ideal V = D.ideal V := by
  have hlocal : ∀ z : X.toRingedSpace.carrier, IsLocalRing (ringStalk X.toRingedSpace z) :=
    fun z ↦ X.isLocalRing z
  have hinv := stacksIsInvertible_negativeTwist D
  obtain ⟨W, hxW, w, v, hwv⟩ :=
    DCAG.SheafOfModules.exists_tensorPairing_eq_unitSection
      (DCAG.SheafOfModules.Scheme.evaluationIso X (negativeTwist D)) x
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.isOpen
  have hVW' : V ≤ W := hVW
  refine ⟨⟨V, hV⟩, hxV, ?_⟩
  refine ideal_zeroScheme_canonicalSection_eq_of_evalPairing_eq_one D ⟨V, hV⟩
    ((modulesInvertibleSheaf D).presheaf.map (homOfLE hVW').op w)
    ((negativeTwist D).val.map (homOfLE hVW').op v) ?_ ?_
  · refine (DCAG.SheafOfModules.tensorPairing_evaluationIso (negativeTwist D) V _ _).symm.trans
      ((DCAG.SheafOfModules.tensorPairing_res
        (DCAG.SheafOfModules.Scheme.evaluationIso X (negativeTwist D))
        (homOfLE hVW') w v).symm.trans ?_)
    rw [hwv]
    exact map_one ((structureSheafRing X.toRingedSpace).obj.map (homOfLE hVW').op).hom
  · exact DCAG.SheafOfModules.bijective_smul_of_tensorPairing_eq_unitSection _ W w v hwv V hVW'

/-- The zero scheme of the canonical section of `𝒪_X(D)` is `D`. -/
@[stacks 01X0 "zeroScheme_canonicalSection"]
theorem zeroScheme_canonicalSection' :
    zeroScheme X (modulesInvertibleSheaf D) (canonicalSection D) = D := by
  choose V hV hideal using exists_affineOpen_ideal_zeroScheme_canonicalSection_eq D
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top V
    (top_le_iff.mp fun z _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hV z⟩) hideal

/-- The zero scheme of the value of `canonicalSections D` on `X` is `D`. -/
theorem zeroScheme_canonicalSections :
    zeroScheme X (modulesInvertibleSheaf D) ((canonicalSections D).eval (op ⊤)) = D := by
  rw [canonicalSections_eval_top, zeroScheme_canonicalSection' D]

/-- The canonical section of `𝒪_X(D)` is regular. -/
@[stacks 01X0 "canonical_section_regular"]
theorem isRegularSection_canonicalSections :
    IsRegularSection X.sheaf.obj X.ringCatSheaf.property (canonicalSections D) := by
  refine (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X
    (modulesInvertibleSheaf D) (canonicalSections D)).mp ?_
  rwa [zeroScheme_canonicalSections D]

end DCAG.Divisors

end
