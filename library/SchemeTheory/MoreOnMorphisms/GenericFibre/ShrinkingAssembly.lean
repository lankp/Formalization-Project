/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ShrinkingAssembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.BaseRestriction
public import SchemeTheory.MoreOnMorphisms.GenericFibre.DenseFibreShrinking
public import SchemeTheory.MoreOnMorphisms.GenericFibre.FibreOfOpenRestriction
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.Topology

/-!
# Geometric irreducibility of nearby fibres through a common dense open

Let `X` and `X'` be of finite type over an irreducible scheme `Y`, and let `U ⊆ X` and `U' ⊆ X'` be
open subschemes which are isomorphic over `Y` and dense in the generic fibres. If `X'` has
geometrically irreducible fibres, so has `X` over a nonempty open of `Y`.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_fiber_iso_iff`: geometric irreducibility of a fibre is
  invariant under isomorphisms over the base.
* `AlgebraicGeometry.exists_open_geometricallyIrreducible_of_denseOpenIso`

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An isomorphism of the sources of two morphisms with the same target identifies their fibres over
any point of the target, hence transports geometric irreducibility of a fibre. -/
theorem geometricallyIrreducible_fiber_iso_iff {U U' Y : Scheme.{u}} {g : U ⟶ Y}
    {g' : U' ⟶ Y} (e : U ≅ U') (he : e.hom ≫ g' = g) (y : Y) :
    GeometricallyIrreducible (g.fiberToSpecResidueField y) ↔
      GeometricallyIrreducible (g'.fiberToSpecResidueField y) := by
  subst he
  have hiso : IsPullback e.inv g' (e.hom ≫ g') (𝟙 Y) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hsq : IsPullback (g'.fiberι y ≫ e.inv) (g'.fiberToSpecResidueField y) (e.hom ≫ g')
      (Y.fromSpecResidueField y) := by
    simpa using (isPullback_fiberι_fiberToSpecResidueField g' y).paste_horiz hiso
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have key := MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIrreducible)
    hsq.isoPullback.hom (pullback.snd (e.hom ≫ g') (Y.fromSpecResidueField y))
  rw [hsq.isoPullback_hom_snd] at key
  exact key.symm

/-- Let `f : X ⟶ Y` and `f' : X' ⟶ Y` be finite type morphisms onto an irreducible base with generic
point `η`, where the fibres of `f'` over an open neighbourhood `W` of `η` are geometrically
irreducible. Let `U ⊆ X` and `U' ⊆ X'` be opens which are isomorphic over `Y` and whose traces on
the fibres over `η` are dense. Then `f` has geometrically irreducible fibres over a nonempty open
subscheme of `Y`. -/
theorem exists_open_geometricallyIrreducible_of_denseOpenIso {X X' Y : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y) [IrreducibleSpace Y] [LocallyOfFiniteType f] [QuasiCompact f]
    [LocallyOfFiniteType f'] [QuasiCompact f'] (U : X.Opens) (U' : X'.Opens)
    (e : U.toScheme ≅ U'.toScheme) (he : e.hom ≫ (U'.ι ≫ f') = U.ι ≫ f) {η : Y}
    (hη : IsGenericPoint η Set.univ) {W : Y.Opens} (hηW : η ∈ W)
    (hW : ∀ y ∈ W, GeometricallyIrreducible (f'.fiberToSpecResidueField y))
    (hU : Dense ((f.fiberι η ⁻¹ᵁ U : (f.fiber η).Opens) : Set ↥(f.fiber η)))
    (hU' : Dense ((f'.fiberι η ⁻¹ᵁ U' : (f'.fiber η).Opens) : Set ↥(f'.fiber η))) :
    ∃ V : Y.Opens, Nonempty V ∧ GeometricallyIrreducible (f ∣_ V) := by
  obtain ⟨V₁, hV₁o, hV₁ne, hV₁⟩ := exists_open_dense_fiber_preimage f U η hη hU
  obtain ⟨V₂, hV₂o, hV₂ne, hV₂⟩ := exists_open_dense_fiber_preimage f' U' η hη hU'
  refine ⟨⟨V₁, hV₁o⟩ ⊓ ⟨V₂, hV₂o⟩ ⊓ W, ⟨⟨η, ⟨hη.mem_of_isOpen_of_nonempty hV₁o hV₁ne,
    hη.mem_of_isOpen_of_nonempty hV₂o hV₂ne⟩, hηW⟩⟩,
    (geometricallyIrreducible_morphismRestrict_iff_forall f _).2 ?_⟩
  rintro ⟨v, ⟨hv₁, hv₂⟩, hvW⟩
  have := hW v hvW
  have := GeometricallyIrreducible.irreducibleSpace_of_subsingleton
    (f := f'.fiberToSpecResidueField v)
  refine geometricallyIrreducible_fiberToSpecResidueField_of_dense_opens_comp f v U (hV₁ v hv₁) ?_
  rw [geometricallyIrreducible_fiber_iso_iff e he, ← geometricallyIrreducible_opens_fiber_iff,
    geometricallyIrreducible_dense_open_comp_iff _ _ (hV₂ v hv₂)]
  exact hW v hvW

end AlgebraicGeometry
