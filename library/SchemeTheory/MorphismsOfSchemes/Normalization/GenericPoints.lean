/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/GenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute

/-!
# The spectra of the residue fields at the generic points

For a scheme `X`, the canonical morphism to `X` from the disjoint union of the spectra of the
residue fields at the generic points of the irreducible components is dominant. The generic points
of an open subscheme are the generic points of `X` in it.

## Main definitions

* `AlgebraicGeometry.Scheme.genericPointResidueSpectrum`: the disjoint union of the spectra.
* `AlgebraicGeometry.Scheme.fromGenericPointResidueFields`: its morphism to `X`.
* `AlgebraicGeometry.Scheme.genericPointsInOpenEquiv`: the generic points of `X` in an open `U` are
  the generic points of `U`.

## Main results

* `AlgebraicGeometry.Scheme.genericPointResidueSpectrum_finite_irreducibleComponents`: a
  quasi-compact open of the disjoint union has finitely many irreducible components.
* `AlgebraicGeometry.Scheme.fromGenericPointResidueFields_isDominant`: the morphism is dominant.

## References

* [Stacks Project, Tag 035M](https://stacks.math.columbia.edu/tag/035M)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme

/-- **Stacks 035M.** The disjoint union of the spectra of the residue fields at the generic points
of the irreducible components of `X`. -/
@[stacks 035M "the source scheme"]
noncomputable def genericPointResidueSpectrum (X : Scheme.{u}) : Scheme.{u} :=
  ∐ fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))

/-- **Stacks 035M.** The canonical morphism to `X` from the disjoint union of the spectra of the
residue fields at its generic points. -/
@[stacks 035M "the morphism"]
noncomputable def fromGenericPointResidueFields (X : Scheme.{u}) :
    genericPointResidueSpectrum X ⟶ X :=
  Sigma.desc fun η : genericPoints X ↦ X.fromSpecResidueField η.1

/-- The restriction of `fromGenericPointResidueFields` to the summand of `η` is the canonical
morphism `Spec κ(η) ⟶ X`. -/
@[simp, reassoc]
theorem genericPointResidueSpectrum_ι_fromGenericPointResidueFields (X : Scheme.{u})
    (η : genericPoints X) :
    Sigma.ι (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))) η ≫
      fromGenericPointResidueFields X = X.fromSpecResidueField η.1 := Sigma.ι_comp_desc _ _

/-- A generic point of `X` in an open `U` is a generic point of `U`. -/
private theorem mk_mem_genericPoints {X : Scheme.{u}} {U : X.Opens} (η : genericPoints X)
    (hη : η.1 ∈ U) : (⟨η.1, hη⟩ : (U : Set X)) ∈ genericPoints (U : Set X) := by
  rw [genericPoints, Set.mem_ofPred_eq,
    Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton]
  exact preimage_mem_irreducibleComponents η.2 U.isOpen.isOpenEmbedding_subtypeVal
    ⟨η.1, subset_closure (Set.mem_singleton _), ⟨⟨η.1, hη⟩, rfl⟩⟩

/-- A generic point of an open `U` of `X` is a generic point of `X`. -/
private theorem coe_mem_genericPoints {X : Scheme.{u}} {U : X.Opens}
    (η : genericPoints (U : Set X)) : η.1.1 ∈ genericPoints X := by
  let C := genericPoints.component η
  let j : U → X := fun x => x.1
  obtain ⟨D, hD, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure (j '' C.1)) (C.2.1.image j continuous_subtype_val.continuousOn).closure
  have hCsub : C.1 ⊆ j ⁻¹' D := fun x hx ↦ hsub (subset_closure ⟨x, hx, rfl⟩)
  have hmeet : (D ∩ Set.range (fun x : U => (x : X))).Nonempty := by
    obtain ⟨x, hx⟩ := C.2.1.nonempty
    exact ⟨x.1, hCsub hx, x, rfl⟩
  have hpre := preimage_mem_irreducibleComponents hD U.isOpen.isOpenEmbedding_subtypeVal hmeet
  have hCeq : j ⁻¹' D = C.1 := Set.Subset.antisymm (C.2.2 hpre.1 hCsub) hCsub
  let ξ : genericPoints X := genericPoints.ofComponent ⟨D, hD⟩
  have hξU : ξ.1 ∈ U := by
    change (ξ.1 : X) ∈ (U : Set X)
    rw [(genericPoints.isGenericPoint_ofComponent ⟨D, hD⟩).mem_open_set_iff U.isOpen]
    simpa using hmeet
  suffices h : (⟨⟨ξ.1, hξU⟩, mk_mem_genericPoints ξ hξU⟩ : genericPoints (U : Set X)) = η from
    h ▸ ξ.2
  refine genericPoints.component_injective (Subtype.ext ?_)
  change closure {⟨ξ.1, hξU⟩} = C.1
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton]
  change j ⁻¹' (genericPoints.component ξ).1 = C.1
  rw [genericPoints.component_ofComponent, hCeq]

/-- The generic points of `X` in an open subscheme `U` are the generic points of `U`. -/
noncomputable def genericPointsInOpenEquiv (X : Scheme.{u}) (U : X.Opens) :
    {η : genericPoints X // η.1 ∈ U} ≃ genericPoints (U : Set X) where
  toFun η := ⟨⟨η.1.1, η.2⟩, by exact mk_mem_genericPoints η.1 η.2⟩
  invFun η := ⟨⟨η.1.1, by exact coe_mem_genericPoints η⟩, η.1.2⟩

/-- The generic point of `U` given by a generic point `η` of `X` in `U` is `η`. -/
@[simp]
theorem genericPointsInOpenEquiv_val (X : Scheme.{u}) (U : X.Opens)
    (η : {η : genericPoints X // η.1 ∈ U}) :
    ((genericPointsInOpenEquiv X U) η).1.1 = η.1.1 := rfl

/-- The generic point of `X` given by a generic point `η` of `U` is `η`. -/
theorem genericPointsInOpenEquiv_symm_val (X : Scheme.{u}) (U : X.Opens)
    (η : genericPoints (U : Set X)) :
    ((genericPointsInOpenEquiv X U).symm η).1.1 = η.1.1 := rfl

/-- Every quasi-compact open of the disjoint union of the spectra of the residue fields at the
generic points has finitely many irreducible components. -/
theorem genericPointResidueSpectrum_finite_irreducibleComponents (X : Scheme.{u})
    (U : (genericPointResidueSpectrum X).Opens)
    (hU : IsCompact (U : Set (genericPointResidueSpectrum X))) :
    (irreducibleComponents U).Finite := by
  let e := sigmaMk (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))
  obtain ⟨s, t, hs, _, heq⟩ := (e.isCompact_preimage.mpr hU).sigma_exists_finite_sigma_eq
  have hfin : (U : Set (genericPointResidueSpectrum X)).Finite := by
    rw [← e.image_preimage (U : Set (genericPointResidueSpectrum X)), ← heq]
    exact (hs.sigma fun _ _ ↦ Set.toFinite _).image e
  have : Finite U := hfin
  exact Set.toFinite _

/-- The morphism `fromGenericPointResidueFields` is dominant. -/
instance fromGenericPointResidueFields_isDominant (X : Scheme.{u}) :
    IsDominant (fromGenericPointResidueFields X) := by
  rw [isDominant_iff, denseRange_iff_closure_range]
  apply Set.eq_univ_iff_forall.mpr
  intro x
  have hsub : genericPoints X ⊆ Set.range (fromGenericPointResidueFields X) := by
    intro η hη
    let η' : genericPoints X := ⟨η, hη⟩
    refine ⟨sigmaMk (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1)))
      ⟨η', (default : Spec (.of (X.residueField η'.1)))⟩, ?_⟩
    rw [sigmaMk_mk]
    change (Sigma.ι (fun η : genericPoints X ↦ Spec (.of (X.residueField η.1))) η' ≫
      fromGenericPointResidueFields X) default = η
    rw [genericPointResidueSpectrum_ι_fromGenericPointResidueFields,
      X.fromSpecResidueField_apply]
  have hcl := closure_mono hsub
  rw [genericPoints.closure] at hcl
  exact hcl (Set.mem_univ x)

end AlgebraicGeometry.Scheme
