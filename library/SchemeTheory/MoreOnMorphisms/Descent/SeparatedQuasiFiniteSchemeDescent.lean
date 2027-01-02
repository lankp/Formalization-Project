/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SeparatedQuasiFiniteSchemeDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import SchemeTheory.Descent.AffineBaseLocality
public import SchemeTheory.Descent.OpenSubsetFpqc
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.MoreOnGroupoidSchemes.Descent.IndQuasiAffineFpqcEffective
public import SchemeTheory.MoreOnMorphisms.IndQuasiAffineSeparated
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# Effective descent of separated and locally quasi-finite morphisms

Let `f : X ⟶ S` be surjective, flat and quasi-compact.  A descent datum relative to `f` whose
structure morphism `V ⟶ X` is ind-quasi-affine is effective, in particular if it is separated,
locally quasi-finite and locally of finite type.

## Main results

* `AlgebraicGeometry.DescentDatum.isEffective_of_affineBaseCase`: for a property stable under base
  change, effectivity over all affine bases implies effectivity over all bases.
* `AlgebraicGeometry.DescentDatum.isEffective_of_isIndQuasiAffineHom_of_mem_fpqcPrecoverage`,
  `AlgebraicGeometry.DescentDatum.isEffective_of_isIndQuasiAffineHom_of_quasiCompact`: descent data
  that are ind-quasi-affine are effective, for an fpqc covering and for a surjective, flat and
  quasi-compact morphism.
* `AlgebraicGeometry.DescentDatum.isEffective_of_isSeparated_of_locallyQuasiFinite`: descent data
  that are separated and locally quasi-finite are effective.

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry.DescentDatum

/-- Let `P` be a property of morphisms that is stable under base change.  Suppose that every descent
datum with `P`, relative to a surjective, flat and quasi-compact morphism to an affine scheme, is
effective.  Then the same holds over an arbitrary base. -/
theorem isEffective_of_affineBaseCase {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {S X : Scheme.{u}} {f : X ⟶ S}
    [Surjective f] [Flat f] [QuasiCompact f]
    (H : ∀ (S' X' : Scheme.{u}) (f' : X' ⟶ S') [IsAffine S'] [Surjective f'] [Flat f']
      [QuasiCompact f'] (D' : DescentDatum f'), P D'.over.hom → DescentData.IsEffective D')
    (D : DescentDatum f) (hP : P D.over.hom) : DescentData.IsEffective D := by
  refine isEffective_of_forall_exists_restrictOpen D fun v ↦ ?_
  obtain ⟨U, hU, hvU, -⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
    (X := S) (x := (D.over.hom ≫ f).base v) (U := ⊤) trivial
  refine ⟨(D.over.hom ≫ f) ⁻¹ᵁ U, D.isTransitionInvariant_preimage_base U, hvU, ?_⟩
  have : IsAffine U.toScheme := hU
  have : Surjective (f ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict f U).flip inferInstance
  have : Flat (f ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict f U).flip inferInstance
  have : QuasiCompact (f ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict f U).flip inferInstance
  obtain ⟨Q⟩ := nonempty_descended_of_isEffective
    (H U.toScheme (f ⁻¹ᵁ U).toScheme (f ∣_ U) (D.restrictBaseOpen U)
      (MorphismProperty.of_isPullback (D.isPullback_restrictBaseOpenProj U) hP))
  exact (Descended.ofRestrictBaseOpen D U Q).isEffective

/-- Let `f : X ⟶ S` be a morphism that is an fpqc covering. Then every descent datum relative to `f`
whose structure morphism is ind-quasi-affine is effective ([Stacks, Tag 0APK] for one morphism). See
also [SGA 1, VIII 7.8], [SGA 1, VIII 7.9], [SGA 3, VIII 1.7.2], [SGA 3, IX 2.3], [SGA 3, X 5.4],
[SGA 3, XXIV 3.11.2]. -/
theorem isEffective_of_isIndQuasiAffineHom_of_mem_fpqcPrecoverage {S X : Scheme.{u}}
    {f : X ⟶ S} (hcov : Presieve.singleton f ∈ Scheme.fpqcPrecoverage S) (D : DescentDatum f)
    (hiqa : IsIndQuasiAffineHom D.over.hom) : DescentData.IsEffective D := by
  have hfam : Presieve.ofArrows (fun _ : ULift.{u} Unit ↦ X) (fun _ ↦ f) ∈
      Scheme.fpqcPrecoverage S := by
    rw [DescentData.ofArrows_const_eq_singleton]
    exact hcov
  exact DescentData.isEffective_of_isFamilyEffective
    (DescentData.isFamilyEffective_of_reindex (D := D) (Equiv.ulift (α := Unit))
      (DescentData.isFamilyEffective_of_forall_isIndQuasiAffineHom
        (fun _ : ULift.{u} Unit ↦ f) hfam (D.reindex (Equiv.ulift (α := Unit))) fun _ ↦ hiqa))

/-- Let `f : X ⟶ S` be surjective, flat and quasi-compact.  Then every descent datum relative to `f`
whose structure morphism is ind-quasi-affine is effective.  See also [SGA 1, VIII 7.8],
[SGA 1, VIII 7.9], [SGA 3, X 5.4], [SGA 3, XI 4.2]. -/
@[stacks 0APK "a covering by one surjective flat quasi-compact morphism, any base"]
theorem isEffective_of_isIndQuasiAffineHom_of_quasiCompact {S X : Scheme.{u}} {f : X ⟶ S}
    [Surjective f] [Flat f] [QuasiCompact f] (D : DescentDatum f)
    (hiqa : IsIndQuasiAffineHom D.over.hom) : DescentData.IsEffective D :=
  isEffective_of_affineBaseCase (P := @IsIndQuasiAffineHom)
    (fun _ _ f' _ _ _ _ D' h' ↦
      isEffective_of_isIndQuasiAffineHom_of_mem_fpqcPrecoverage
        f'.singleton_mem_fpqcPrecoverage D' h')
    D hiqa

/-- Let `f : X ⟶ S` be surjective, flat and quasi-compact.  Then every descent datum relative to `f`
whose structure morphism is separated, locally quasi-finite and locally of finite type is effective.
See also [SGA 3, X 5.4]. -/
@[stacks 02W8 "the scheme-descent-datum form, for a single quasi-compact chart"]
theorem isEffective_of_isSeparated_of_locallyQuasiFinite {S X : Scheme.{u}} {f : X ⟶ S}
    [Surjective f] [Flat f] [QuasiCompact f] (D : DescentDatum f)
    (hsep : IsSeparated D.over.hom) (hqf : LocallyQuasiFinite D.over.hom)
    (hft : LocallyOfFiniteType D.over.hom) : DescentData.IsEffective D :=
  have := hsep
  have := hqf
  have := hft
  isEffective_of_isIndQuasiAffineHom_of_quasiCompact D
    (isIndQuasiAffineHom_of_isSeparated_of_locallyQuasiFinite D.over.hom)

end AlgebraicGeometry.DescentDatum
