/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/IsoOverDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import SchemeTheory.MorphismsOfSchemes.Birational.ClosedDenseOpenIso
public import SchemeTheory.Varieties.Morphisms.Birational.RestrictOpen
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FiniteOverDenseOpen
public import Preliminaries.Tags.StacksAttribute

/-!
# A birational morphism is an isomorphism over a dense open

## Main results

* `AlgebraicGeometry.finite_irreducibleComponents_opens`: an open of a scheme with finitely many
  irreducible components has finitely many irreducible components.
* `AlgebraicGeometry.exists_dense_open_isIso_morphismRestrict_of_isBirational`: a birational
  morphism, quasi-compact or separated, is an isomorphism over a dense open of the target under a
  finiteness condition.

## References

* [Stacks Project, Tag 0BAJ](https://stacks.math.columbia.edu/tag/0BAJ)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An open of a scheme with finitely many irreducible components has finitely many irreducible
components. -/
theorem finite_irreducibleComponents_opens {X : Scheme.{u}}
    [Finite (irreducibleComponents X)] (U : X.Opens) :
    Finite (irreducibleComponents U.toScheme) := by
  have hX : Finite (genericPoints X) := Finite.of_equiv _ (genericPoints.equiv (α := X)).symm
  have hU : Topology.IsOpenEmbedding U.ι.base := U.ι.isOpenEmbedding
  have hUgen : Finite (genericPoints U.toScheme) := by
    refine Finite.of_injective
      (fun η : genericPoints U.toScheme ↦
        (⟨U.ι η.1, hU.mem_genericPoints η.2⟩ : genericPoints X)) ?_
    intro a b hab
    exact Subtype.ext (hU.injective (congrArg (fun z : genericPoints X ↦ (z : X)) hab))
  exact Finite.of_equiv _ (genericPoints.equiv (α := U.toScheme))

/-- Let `f : X ⟶ Y` be a birational morphism, quasi-compact or separated, of schemes with finitely
many irreducible components. If `f` is locally of finite presentation, or locally of finite type
with `Y` reduced, then it is an isomorphism over a dense open of `Y` ([Stacks, Tag 0BAJ]). -/
@[stacks 0BAJ]
theorem exists_dense_open_isIso_morphismRestrict_of_isBirational
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Finite (irreducibleComponents X)] [Finite (irreducibleComponents Y)]
    (hf : IsBirational f) (hqc_or_sep : QuasiCompact f ∨ IsSeparated f)
    (hfin : (LocallyOfFiniteType f ∧ IsReduced Y) ∨ LocallyOfFinitePresentation f) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧ IsIso (f ∣_ V) := by
  have hLFT : LocallyOfFiniteType f := by
    rcases hfin with ⟨h, -⟩ | h
    · exact h
    · have := h; infer_instance
  have hX : (genericPoints X).Finite := genericPoints.finite (Set.toFinite _)
  have hY : (genericPoints Y).Finite := genericPoints.finite (Set.toFinite _)
  obtain ⟨V, hVdense, hVfin⟩ := exists_dense_open_isFinite f hX hY
    (preimage_genericPoints_eq_genericPoints_of_isBirational f hf) hqc_or_sep
  have : IsFinite (f ∣_ V) := hVfin
  have := finite_irreducibleComponents_opens (f ⁻¹ᵁ V)
  have := finite_irreducibleComponents_opens V
  have hfin' : (LocallyOfFiniteType (f ∣_ V) ∧ IsReduced V.toScheme) ∨
      LocallyOfFinitePresentation (f ∣_ V) := by
    rcases hfin with ⟨-, h⟩ | h
    · have := h
      exact Or.inl ⟨inferInstance, inferInstance⟩
    · have := h
      exact Or.inr inferInstance
  obtain ⟨W, hWdense, hWiso⟩ := exists_dense_open_isIso_morphismRestrict_of_isIntegralHom
    (f ∣_ V) (hf.morphismRestrict V) hfin'
  refine ⟨V.ι ''ᵁ W, ?_, ?_⟩
  · have hVrange : DenseRange V.ι.base := by rwa [DenseRange, Scheme.Opens.range_ι]
    simpa only [Scheme.Hom.coe_image] using hVrange.dense_image V.ι.continuous hWdense
  · exact (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictRestrict f V W).hom).mp hWiso

end AlgebraicGeometry
