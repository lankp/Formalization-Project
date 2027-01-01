/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricallyConnectedFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Connected.CardComponents
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.IrreducibleFibres
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.FibreConnectedness
public import SchemeTheory.MoreOnMorphisms.ConnectedComponents
public import SchemeTheory.MoreOnMorphisms.GenericFibre.ComponentClosure
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricallyIrreducible
public import SchemeTheory.MorphismsOfSchemes.GeometricComponents

/-!
# Geometrically connected fibres near the generic point

A morphism of finite type to an irreducible scheme `Y` whose fibre over the generic point is
geometrically connected has geometrically connected fibres over a nonempty open subscheme of `Y`.

## Main results

* `AlgebraicGeometry.exists_open_geometricallyConnected_restrict`: if the generic fibre is
  geometrically connected, so are the fibres over a nonempty open subscheme ([Stacks, Tag 055G]).

## References

* [Stacks Project, Lemma 37.28.4 (Tag 055G)](https://stacks.math.columbia.edu/tag/055G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.ConnectedComponentSection

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace Y] [LocallyOfFiniteType f]
  [QuasiCompact f] (η : Y)

omit [IrreducibleSpace Y] in
/-- If two components of the generic fibre meet, then over an open neighbourhood of the generic
point their closures meet in every fibre. -/
private theorem exists_opens_closure_inter_nonempty (hη : IsGenericPoint η Set.univ) :
    ∃ V : Y.Opens, η ∈ V ∧ ∀ y ∈ V, ∀ C D : irreducibleComponents (f.fiber η),
      (C.1 ∩ D.1).Nonempty → ∃ x : f.fiber y,
        f.fiberι y x ∈ closure (f.fiberι η '' C.1) ∩ closure (f.fiberι η '' D.1) := by
  have := (finite_irreducibleComponents_fiber f η).to_subtype
  have h (p : {p : irreducibleComponents (f.fiber η) × irreducibleComponents (f.fiber η) //
      (p.1.1 ∩ p.2.1).Nonempty}) : ∃ V : Y.Opens, η ∈ V ∧
        (V : Set Y) ⊆ f '' (closure (f.fiberι η '' p.1.1.1) ∩ closure (f.fiberι η '' p.1.2.1)) := by
    obtain ⟨x, hx₁, hx₂⟩ := p.2
    simpa using exists_opens_subset_image_inter f hη
      ⟨closure (f.fiberι η '' p.1.1.1) ∩ closure (f.fiberι η '' p.1.2.1),
        isClosed_closure.inter isClosed_closure⟩ ⊤
      ⟨f.fiberι η x, ⟨⟨subset_closure ⟨x, hx₁, rfl⟩, subset_closure ⟨x, hx₂, rfl⟩⟩, trivial⟩,
        f.apply_fiberι η x⟩
  choose V hηV hV using h
  refine ⟨⟨⋂ p, V p, isOpen_iInter_of_finite fun p ↦ (V p).2⟩, Set.mem_iInter.2 hηV,
    fun y hy C D hCD ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hV ⟨(C, D), hCD⟩ (Set.mem_iInter.1 hy ⟨(C, D), hCD⟩)
  obtain ⟨x, rfl⟩ : x ∈ Set.range (f.fiberι y) := by rwa [f.range_fiberι]
  exact ⟨x, hx⟩

/-- If the generic fibre is geometrically connected and its components are geometrically
irreducible, the fibres over an open neighbourhood of the generic point are geometrically connected.
-/
private theorem exists_opens_geometricallyConnected_fiber_of_components
    (hη : IsGenericPoint η Set.univ) [GeometricallyConnected (f.fiberToSpecResidueField η)]
    (h : ∀ C : irreducibleComponents (f.fiber η),
      GeometricallyIrreducible ((Scheme.IdealSheafData.vanishingIdeal
        ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩).subschemeι ≫
          f.fiberToSpecResidueField η)) :
    ∃ W : Y.Opens, η ∈ W ∧ ∀ y ∈ W, GeometricallyConnected (f.fiberToSpecResidueField y) := by
  have := (finite_irreducibleComponents_fiber f η).to_subtype
  have : ConnectedSpace (f.fiber η) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f.fiberToSpecResidueField η)
  obtain ⟨V, hηV, hV⟩ := exists_opens_closure_inter_nonempty f η hη
  obtain ⟨W, hηW, hW⟩ := exists_opens_geometricFiber_covered_by_isIrreducible f η hη h
  refine ⟨V ⊓ W, ⟨hηV, hηW⟩, fun y ⟨hyV, hyW⟩ ↦ ?_⟩
  let q := Spec.map (CommRingCat.ofHom
    (algebraMap (Y.residueField y) (SeparableClosure (Y.residueField y))))
  obtain ⟨hS, hcover⟩ := hW y hyW (SeparableClosure (Y.residueField y)) q
  have hpath := reflTransGen_inter_nonempty_of_isClosed_cover
    (S := fun C : irreducibleComponents (f.fiber η) ↦ C.1)
    (fun C ↦ isClosed_of_mem_irreducibleComponents C.1 C.2)
    (by rw [← Set.sUnion_eq_iUnion, sUnion_irreducibleComponents]) fun C ↦ C.2.1.nonempty
  have hpre := IsPreconnected.iUnion_of_reflTransGen (fun C ↦ (hS C).2.isConnected.isPreconnected)
    fun C D ↦ (hpath C D).lift id fun C D hCD ↦ by
      obtain ⟨x, hxC, hxD⟩ := hV y hyV C D hCD
      obtain ⟨z, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback x
        (Classical.arbitrary (Spec (.of (SeparableClosure (Y.residueField y)))))
        (Subsingleton.elim (f.fiberToSpecResidueField y x) (q _))
      exact ⟨z, hxC, hxD⟩
  rw [hcover] at hpre
  obtain ⟨x⟩ := (inferInstance : Nonempty (f.fiber η))
  obtain ⟨z, -⟩ := (hS ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩).2.nonempty
  exact (geometricallyConnected_iff_connectedSpace_baseChange (Y.residueField y)
    (SeparableClosure (Y.residueField y)) (f.fiberToSpecResidueField y)).2
      { isPreconnected_univ := hpre, toNonempty := ⟨z⟩ }

/-- **Tag 055G**: a morphism of finite type to an irreducible scheme whose fibre over the generic
point is geometrically connected has geometrically connected fibres over a nonempty open
subscheme. -/
@[stacks 055G]
theorem exists_open_geometricallyConnected_restrict (hη : IsGenericPoint η Set.univ)
    [GeometricallyConnected (f.fiberToSpecResidueField η)] :
    ∃ V : Y.Opens, Nonempty V ∧ GeometricallyConnected (f ∣_ V) := by
  obtain ⟨V, Y', g, -, -, -, _, _, -, hcomp⟩ :=
    exists_finite_etale_cover_geometricallyIrreducible_components f
  let k := g ≫ V.ι
  have hsq := IsPullback.of_hasPullback f k
  have hη' := genericPoint_spec Y'
  have hkη : k (genericPoint Y') = η :=
    (apply_genericPoint_of_isOpenMap k k.isOpenMap).trans ((genericPoint_spec Y).eq hη)
  have : GeometricallyConnected ((pullback.snd f k).fiberToSpecResidueField (genericPoint Y')) :=
    (geometricallyConnected_fiber_iff_of_isPullback hsq _).2 (hkη ▸ inferInstance)
  obtain ⟨W, hηW, hW⟩ := exists_opens_geometricallyConnected_fiber_of_components
    (pullback.snd f k) (genericPoint Y') hη' (hcomp _ hη')
  refine ⟨⟨k '' W, k.isOpenMap _ W.2⟩, ⟨⟨_, _, hηW, rfl⟩⟩, ?_⟩
  rw [GeometricallyConnected.iff_geometricallyConnected_fiber]
  rintro ⟨_, y, hy, rfl⟩
  exact (geometricallyConnected_fiber_iff_of_isPullback (isPullback_morphismRestrict f _).flip _).2
    ((geometricallyConnected_fiber_iff_of_isPullback hsq y).1 (hW y hy))

end AlgebraicGeometry
