/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricComponentCountConstant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.CoveringFibres
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricallyIrreducibleSubscheme
public import SchemeTheory.MoreOnMorphisms.GenericFibre.ReductionToDomainBase
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibrePoints

/-!
# Closures of the components of the generic fibre

Let `f : X ⟶ Y` be a morphism of finite type to an irreducible scheme with generic point `η`, and
let `C` be a geometrically irreducible component of the fibre `X_η`. Then the closure of `C` in `X`
has geometrically irreducible fibres over a nonempty open subset of `Y`. If all components are
geometrically irreducible, their closures cover the geometric fibres over such an open subset.

## Main results

* `AlgebraicGeometry.exists_opens_isIrreducible_geometricFiber_closure`
* `AlgebraicGeometry.exists_opens_geometricFiber_covered_by_isIrreducible`

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Y` be a morphism of finite type to an irreducible scheme with generic point `η`,
and let `C` be a geometrically irreducible component of `X_η`. Over an open neighbourhood of `η`,
the trace of the closure of `C` on `X_y ⊗ K` is irreducible for every field extension `K` of `κ(y)`.
-/
theorem exists_opens_isIrreducible_geometricFiber_closure {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IrreducibleSpace Y] [LocallyOfFiniteType f] [QuasiCompact f] (η : Y)
    (hη : IsGenericPoint η Set.univ) (C : irreducibleComponents (f.fiber η))
    (hC : GeometricallyIrreducible ((Scheme.IdealSheafData.vanishingIdeal
      ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩).subschemeι ≫
        f.fiberToSpecResidueField η)) :
    ∃ W : Y.Opens, η ∈ W ∧ ∀ y ∈ W, ∀ (K : Type u) [Field K]
      (q : Spec (.of K) ⟶ Spec (Y.residueField y)),
      IsIrreducible (pullback.fst (f.fiberToSpecResidueField y) q ⁻¹'
        (f.fiberι y ⁻¹' closure (f.fiberι η '' C.1))) := by
  let T : Closeds X := ⟨closure (f.fiberι η '' C.1), isClosed_closure⟩
  let i := (Scheme.IdealSheafData.vanishingIdeal T).subschemeι
  have hi (y : Y) : Set.range (i.fiberMapComp f y) =
      f.fiberι y ⁻¹' closure (f.fiberι η '' C.1) := by
    rw [Scheme.Hom.range_fiberMapComp, Scheme.IdealSheafData.range_subschemeι_vanishingIdeal,
      Closeds.coe_mk]
  have hiff (y : Y) : GeometricallyIrreducible ((i ≫ f).fiberToSpecResidueField y) ↔
      ∀ (K : Type u) [Field K] (q : Spec (.of K) ⟶ Spec (Y.residueField y)),
        IsIrreducible (pullback.fst (f.fiberToSpecResidueField y) q ⁻¹'
          (f.fiberι y ⁻¹' closure (f.fiberι η '' C.1))) := by
    rw [← Scheme.Hom.fiberMapComp_fiberToSpecResidueField, geometricallyIrreducible_comp_iff, hi]
  have hCη : f.fiberι η ⁻¹' closure (f.fiberι η '' C.1) = C.1 := by
    rw [← (f.fiberι η).isEmbedding.closure_eq_preimage_closure_image,
      (isClosed_of_mem_irreducibleComponents C.1 C.2).closure_eq]
  have : GeometricallyIrreducible ((i ≫ f).fiberToSpecResidueField η) := by
    rw [hiff, hCη]
    simpa [Scheme.IdealSheafData.range_subschemeι] using
      (geometricallyIrreducible_comp_iff _ _).1 hC
  obtain ⟨W, ⟨w⟩, hW⟩ := exists_open_geometricallyIrreducible_restrict (i ≫ f) η hη
  exact ⟨W, hη.mem_of_isOpen_of_nonempty W.2 ⟨w.1, w.2⟩, fun y hy ↦
    (hiff y).1 ((geometricallyIrreducible_morphismRestrict_iff_forall (i ≫ f) W).1 hW ⟨y, hy⟩)⟩

/-- If all components of the generic fibre are geometrically irreducible, then over an open
neighbourhood `W` of the generic point the closures of these components cover `X_y ⊗ K` by
irreducible subsets, for every `y` in `W` and every field extension `K` of `κ(y)`. -/
theorem exists_opens_geometricFiber_covered_by_isIrreducible {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IrreducibleSpace Y] [LocallyOfFiniteType f] [QuasiCompact f] (η : Y)
    (hη : IsGenericPoint η Set.univ)
    (h : ∀ C : irreducibleComponents (f.fiber η),
      GeometricallyIrreducible ((Scheme.IdealSheafData.vanishingIdeal
        ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩).subschemeι ≫
          f.fiberToSpecResidueField η)) :
    ∃ W : Y.Opens, η ∈ W ∧ ∀ y ∈ W, ∀ (K : Type u) [Field K]
      (q : Spec (.of K) ⟶ Spec (Y.residueField y)),
      letI S (C : irreducibleComponents (f.fiber η)) :=
        pullback.fst (f.fiberToSpecResidueField y) q ⁻¹'
          (f.fiberι y ⁻¹' closure (f.fiberι η '' C.1))
      (∀ C, IsClosed (S C) ∧ IsIrreducible (S C)) ∧ ⋃ C, S C = Set.univ := by
  have := (finite_irreducibleComponents_fiber f η).to_subtype
  choose V hηV hV using fun C ↦ exists_opens_isIrreducible_geometricFiber_closure f η hη C (h C)
  obtain ⟨W, hWo, hW, hcover⟩ := exists_open_fiber_covered_by_closures f η hη
    (fun C : irreducibleComponents (f.fiber η) ↦ C.1)
    fun x ↦ ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩
  refine ⟨⟨W ∩ ⋂ C, V C, hWo.inter (isOpen_iInter_of_finite fun C ↦ (V C).2)⟩,
    ⟨hη.mem_of_isOpen_of_nonempty hWo hW, Set.mem_iInter.2 hηV⟩, fun y ⟨hyW, hyV⟩ K _ q ↦
    ⟨fun C ↦ ⟨?_, hV C y (Set.mem_iInter.1 hyV C) K q⟩,
      Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (hcover y hyW _)⟩⟩
  exact (isClosed_closure.preimage (f.fiberι y).continuous).preimage
    (pullback.fst (f.fiberToSpecResidueField y) q).continuous

end AlgebraicGeometry
