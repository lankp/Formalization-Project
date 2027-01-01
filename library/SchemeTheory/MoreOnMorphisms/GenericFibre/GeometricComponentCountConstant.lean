/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricComponentCountConstant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.ComponentClosure
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricallyIrreducible
public import SchemeTheory.MoreOnMorphisms.IrreducibleComponents
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.ComponentCount

/-!
# The number of geometric irreducible components of the fibres

The number of geometric irreducible components of the fibres of a morphism of finite type is
constant on a nonempty open subset of the closure of any point of the target.

## Main results

* `AlgebraicGeometry.exists_open_geometricIrreducibleComponentCount_eq`: this number is constant on
  a nonempty open subset of the closure of each point, for a morphism of finite type ([Stacks, Tag
  055A]).

## References

* [Stacks Project, Lemma 37.27.6 (Tag 055A)](https://stacks.math.columbia.edu/tag/055A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]

/-- A fibre has at most as many irreducible components as the geometric fibre. -/
private theorem ncard_irreducibleComponents_le_geometricIrreducibleComponentCount (y : Y) :
    (irreducibleComponents (f.fiber y)).ncard ≤ geometricIrreducibleComponentCount f y := by
  let K := SeparableClosure (Y.residueField y)
  rw [(finite_irreducibleComponents_fiber f y).cast_ncard_eq,
    ← encard_irreducibleComponents_geometricFiber f y K]
  exact (Set.encard_mono (surjOn_irreducibleComponents_baseChange (Y.residueField y) K (f.fiber y)
    (f.fiberToSpecResidueField y))).trans (Set.encard_image_le _ _)

/-- If the components of the generic fibre are geometrically irreducible, the number of geometric
irreducible components of the fibres is constant near the generic point. -/
private theorem exists_opens_geometricIrreducibleComponentCount_eq_of_components
    [IrreducibleSpace Y] (η : Y) (hη : IsGenericPoint η Set.univ)
    (h : ∀ C : irreducibleComponents (f.fiber η),
      GeometricallyIrreducible ((Scheme.IdealSheafData.vanishingIdeal
        ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩).subschemeι ≫
          f.fiberToSpecResidueField η)) :
    ∃ W : Y.Opens, η ∈ W ∧ ∃ n : ℕ, ∀ y ∈ W, geometricIrreducibleComponentCount f y = n := by
  have := (finite_irreducibleComponents_fiber f η).to_subtype
  obtain ⟨V, hηV, hV⟩ := exists_opens_ncard_irreducibleComponents_fiber_le f η hη
  obtain ⟨W, hηW, hW⟩ := exists_opens_geometricFiber_covered_by_isIrreducible f η hη h
  refine ⟨V ⊓ W, ⟨hηV, hηW⟩, (irreducibleComponents (f.fiber η)).ncard, fun y ⟨hyV, hyW⟩ ↦
    le_antisymm ?_ ((Nat.cast_le.2 (hV y hyV)).trans
      (ncard_irreducibleComponents_le_geometricIrreducibleComponentCount f y))⟩
  obtain ⟨hS, hcover⟩ := hW y hyW (SeparableClosure (Y.residueField y))
    (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) _)))
  exact encard_irreducibleComponents_le_of_isClosed_cover (fun C ↦ (hS C).1) (fun C ↦ (hS C).2)
    hcover

/-- The number of geometric irreducible components of the fibres is constant near the generic point
of an irreducible scheme. -/
private theorem exists_opens_geometricIrreducibleComponentCount_eq_of_irreducibleSpace
    [IrreducibleSpace Y] :
    ∃ V : Y.Opens, (V : Set Y).Nonempty ∧
      ∃ n : ℕ∞, ∀ y ∈ V, geometricIrreducibleComponentCount f y = n := by
  obtain ⟨V, Y', g, -, -, -, _, _, -, hcomp⟩ :=
    exists_finite_etale_cover_geometricallyIrreducible_components f
  let k := g ≫ V.ι
  have hη := genericPoint_spec Y'
  obtain ⟨W, hηW, n, hn⟩ := exists_opens_geometricIrreducibleComponentCount_eq_of_components
    (pullback.snd f k) (genericPoint Y') hη (hcomp _ hη)
  refine ⟨⟨k '' W, k.isOpenMap _ W.2⟩, ⟨_, _, hηW, rfl⟩, n, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← hn y hy, geometricIrreducibleComponentCount_pullback, Function.comp_apply]

/-- **Tag 055A**: the number of geometric irreducible components of the fibres of a morphism of
finite type is constant on a nonempty open subset of the closure of any point of the target. -/
@[stacks 055A]
theorem exists_open_geometricIrreducibleComponentCount_eq (y : Y) :
    ∃ V : Opens (closure ({y} : Set Y)), Nonempty V ∧
      ∃ n : ℕ∞, ∀ z : V, geometricIrreducibleComponentCount f z.1.1 = n := by
  let i := (Scheme.IdealSheafData.vanishingIdeal (X := Y)
    ⟨closure {y}, isClosed_closure⟩).subschemeι
  have hrange : Set.range i = closure {y} :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal _
  let e := i.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have := Subtype.irreducibleSpace (isIrreducible_singleton (x := y)).closure
  have := e.irreducibleSpace_iff.2 this
  obtain ⟨U, ⟨u, hu⟩, n, hn⟩ :=
    exists_opens_geometricIrreducibleComponentCount_eq_of_irreducibleSpace (pullback.snd f i)
  refine ⟨⟨e.symm ⁻¹' U, U.2.preimage e.symm.continuous⟩, ⟨⟨e u, by simpa using hu⟩⟩, n, ?_⟩
  rintro ⟨z, hz⟩
  have hiz : i (e.symm z) = z := congrArg Subtype.val (e.apply_symm_apply z)
  rw [← hn _ hz, geometricIrreducibleComponentCount_pullback, Function.comp_apply, hiz]

end AlgebraicGeometry
