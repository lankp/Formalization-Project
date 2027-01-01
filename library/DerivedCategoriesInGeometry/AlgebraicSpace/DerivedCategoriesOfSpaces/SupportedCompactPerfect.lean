/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedCompactPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectCompactQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedClassicalGenerator
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import Preliminaries.Tags.StacksAttribute

/-!
# Compact objects of `D_{QCoh,T}(𝒪_X)` are the perfect ones

Let `X` be a quasi-compact and quasi-separated algebraic space over a scheme `S` and let
`T ⊆ |X|` be a closed subset such that `|X| ∖ T` is quasi-compact. Stacks 0AED says that an
object of `D_{QCoh,T}(𝒪_X)` is compact in `D_{QCoh,T}(𝒪_X)` if and only if it is perfect as an
object of `D(𝒪_X)`.

## Main results

* `AlgebraicGeometry.Space.isCompactObject_iff_isPerfect_of_supported`: the compact objects of
  `D_{QCoh,T}(𝒪_X)` are the perfect complexes with support in `T` ([Stacks, Tag 0AED]).

## References

* [Stacks Project, Tag 0AED](https://stacks.math.columbia.edu/tag/0AED)
* [Stacks Project, Tag 0AEC](https://stacks.math.columbia.edu/tag/0AEC)
* [Stacks Project, Tag 09M8](https://stacks.math.columbia.edu/tag/09M8)
* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Stacks 0AED.** Let `S` be a scheme, `X` a quasi-compact and quasi-separated algebraic space
over `S`, and `T ⊆ |X|` a closed subset such that `|X| ∖ T` is quasi-compact. An object of
`D_{QCoh,T}(𝒪_X)` is compact (in `D_{QCoh,T}(𝒪_X)`) if and only if it is perfect as an object of
`D(𝒪_X)`.

`D_{QCoh,T}(𝒪_X)` is the full subcategory of `D_QCoh(𝒪_X)` of the objects whose cohomology
sheaves are supported on `T` (`AlgebraicGeometry.Space.quasicoherentDerivedSupportedOn`, with
support as in Stacks 08GF); compactness is `CategoryTheory.IsCompactObject` (Stacks 07LS) in that
category, for direct sums indexed by the universe `u` of the site. -/
@[stacks 0AED]
theorem isCompactObject_iff_isPerfect_of_supported (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : IsCompact Tᶜ)
    (E : (quasicoherentDerivedSupportedOn X T).FullSubcategory) :
    IsCompactObject.{u} E ↔ (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect E.obj.obj := by
  have := isGrothendieckAbelian_modules_ringUniverse B S hS X.1 X.2
  have := enoughInjectives_modules_ringUniverse B S hS X.1 X.2
  have := hasCoproducts_quasicoherentDerivedCategory_ringUniverse B S hS X.1 X.2
  have := fun J : Type u ↦
    isClosedUnderColimitsOfShape_quasicoherentDerivedSupportedOn X T hT J
  have hcomp : ∀ F : (quasicoherentDerivedSupportedOn X T).FullSubcategory,
      (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect F.obj.obj → IsCompactObject.{u} F :=
    fun F hF ↦ isCompactObject_of_fullyFaithful (ObjectProperty.ι _) F
      (isCompactObject_of_isPerfect X hXqc hXqs F.obj hF)
  refine ⟨fun hE ↦ ?_, hcomp E⟩
  obtain ⟨P, hP, hPq, hPs, hdet⟩ :=
    exists_isPerfect_generator_of_supported B S hS X hXqc hXqs T hT hTc
  let P' : (quasicoherentDerivedSupportedOn X T).FullSubcategory := ⟨⟨P, hPq⟩, hPs⟩
  have hgen : (ObjectProperty.singleton P').IsWeakTriangulatedGenerator :=
    isWeakTriangulatedGenerator_singleton_quasicoherentDerivedSupportedOn X T P'
      fun E hEs h ↦ (hdet E hEs).2 h
  have h := CategoryTheory.Pretriangulated.triangEnvelope_eq_isCompactObject_of_locallySmall P'
    (hcomp P' hP) hgen
  let Φ := quasicoherentDerivedSupportedOnι X T
  obtain ⟨_, _⟩ :=
    @perfectProperty_inverseImage_isTriangulated_isStableUnderRetracts B S hS _ _ _ _ _ _ _ X Φ
      (inferInstance : Φ.CommShift ℤ) (inferInstance : Φ.IsTriangulated)
  have hle : (ObjectProperty.singleton P').triangEnvelope ≤
      (perfectProperty B S hS X).inverseImage Φ := by
    rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.singleton_le_iff]
    exact hP
  exact hle _ (h ▸ hE)

end AlgebraicGeometry.Space

end
