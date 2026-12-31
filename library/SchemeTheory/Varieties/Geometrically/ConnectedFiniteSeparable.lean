/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/ConnectedFiniteSeparable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.FieldTheory.Separable
public import SchemeTheory.Varieties.Geometrically.ConnectedBaseChange
public import SchemeTheory.Varieties.Geometrically.ConnectedSeparablyClosed
public import SchemeTheory.Varieties.Geometrically.QuasiCompactOpen
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometric connectedness and finite separable extensions

A scheme over a field is geometrically connected if and only if its base changes to all finite
separable extensions of the field are connected.

## Main results

* `AlgebraicGeometry.geometricallyConnected_iff_forall_finite_separable`: the statement above.

## References

* [Stacks Project, Tag 0389](https://stacks.math.columbia.edu/tag/0389)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

universe u

/-- Let `p i : Y → Z i` be open and closed maps to connected spaces. If every neighbourhood of every
point `x` of `Y` contains the fibre of some `p i` through `x`, then `Y` is connected. -/
private lemma connectedSpace_of_finite_level_fibers {Y : Type*} [TopologicalSpace Y]
    (I : Type*) (Z : I → Type*) [∀ i, TopologicalSpace (Z i)]
    [∀ i, ConnectedSpace (Z i)] (p : ∀ i, Y → Z i)
    (hopen : ∀ i, IsOpenMap (p i)) (hclosed : ∀ i, IsClosedMap (p i))
    (hlocal : ∀ (U : Set Y), IsOpen U → ∀ x ∈ U,
      ∃ i : I, ∀ y, p i y = p i x → y ∈ U)
    [Nonempty Y] : ConnectedSpace Y := by
  rw [connectedSpace_iff_clopen]
  refine ⟨inferInstance, fun U hU ↦ ?_⟩
  by_cases hUempty : U = ∅
  · exact Or.inl hUempty
  right
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hUempty
  obtain ⟨i, hfiber⟩ := hlocal U hU.isOpen x hx
  have himage : IsClopen (p i '' Uᶜ) :=
    ⟨hclosed i Uᶜ hU.compl.isClosed, hopen i Uᶜ hU.compl.isOpen⟩
  rcases isClopen_iff.mp himage with hempty | hfull
  · simpa using Set.image_eq_empty.mp hempty
  · obtain ⟨y, hy, hxy⟩ : p i x ∈ p i '' Uᶜ := hfull.symm ▸ Set.mem_univ _
    exact (hy (hfiber y hxy)).elim

section FiniteLevel

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The morphism from the base change of `X` to `K` to its base change to an intermediate field. -/
private noncomputable def finiteLevelMap (E : IntermediateField k K) :
    pullback f (Spec.map (ofHom (algebraMap k K))) ⟶
      pullback f (Spec.map (ofHom (algebraMap k E))) :=
  (iteratedBaseChangeIso f _ _ _ (specMap_algebraMap_comp k E K)).inv ≫ pullback.fst _ _

private instance (E : IntermediateField k K) : UniversallyOpen (finiteLevelMap f E) := by
  unfold finiteLevelMap
  infer_instance

private instance (E : IntermediateField k K) : Surjective (finiteLevelMap f E) := by
  unfold finiteLevelMap
  infer_instance

private instance [Algebra.IsAlgebraic k K] (E : IntermediateField k K) :
    IsIntegralHom (finiteLevelMap f E) := by
  have : IsIntegralHom (Spec.map (ofHom (algebraMap E K))) :=
    IsIntegralHom.SpecMap_iff.mpr
      (algebraMap_isIntegral_iff.mpr (Algebra.IsIntegral.tower_top k))
  unfold finiteLevelMap
  infer_instance

/-- The morphism between the base changes is compatible with the projections to `X`. -/
private lemma finiteLevelMap_fst (E : IntermediateField k K) :
    finiteLevelMap f E ≫ pullback.fst f _ = pullback.fst f _ := by
  rw [finiteLevelMap, Category.assoc, Iso.inv_comp_eq, iteratedBaseChangeIso_fst]

/-- The morphism between the base changes is compatible with the projections to the spectra. -/
private lemma finiteLevelMap_snd (E : IntermediateField k K) :
    finiteLevelMap f E ≫ pullback.snd f _ =
      pullback.snd f _ ≫ Spec.map (ofHom (algebraMap E K)) := by
  rw [finiteLevelMap, Category.assoc, Iso.inv_comp_eq, iteratedBaseChangeIso_snd_assoc,
    pullback.condition]

/-- A neighbourhood of a point `x` of the base change to an algebraic extension contains the fibre
through `x` over the base change to some finite subextension. -/
private lemma exists_finiteLevelMap_fiber_subset [Algebra.IsAlgebraic k K]
    {U : Set (pullback f (Spec.map (ofHom (algebraMap k K))) : Scheme.{u})} (hU : IsOpen U)
    {x : (pullback f (Spec.map (ofHom (algebraMap k K))) : Scheme.{u})} (hx : x ∈ U) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∀ y, finiteLevelMap f E y = finiteLevelMap f E x → y ∈ U := by
  obtain ⟨W, hWcompact, hWopen, hxW, hWU⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between
      (isCompact_singleton (x := x)) hU (Set.singleton_subset_iff.mpr hx)
  obtain ⟨E, hE, V', _, q, hqfst, hqsnd, hV⟩ :=
    exists_finite_subextension_descending_isCompact_open X f ⟨W, hWopen⟩ hWcompact
  have hq : q = finiteLevelMap f E := pullback.hom_ext
    (hqfst.trans (finiteLevelMap_fst f E).symm) (hqsnd.trans (finiteLevelMap_snd f E).symm)
  have hmem (z) : z ∈ W ↔ finiteLevelMap f E z ∈ V' := by
    rw [← hq]
    exact Set.ext_iff.mp (congrArg SetLike.coe hV) z
  exact ⟨E, hE, fun y hy ↦ hWU ((hmem y).mpr (hy ▸ (hmem x).mp (hxW rfl)))⟩

/-- If the base changes of `X` to all finite separable extensions of `k` are connected, then so is
its base change to a separable closure. -/
private lemma connectedSpace_separableClosure [IsSepClosure k K]
    (h : ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
      [Algebra.IsSeparable k k'],
      ConnectedSpace (pullback f (Spec.map (ofHom (algebraMap k k'))) : Scheme.{u})) :
    ConnectedSpace (pullback f (Spec.map (ofHom (algebraMap k K))) : Scheme.{u}) := by
  have (E : {E : IntermediateField k K // FiniteDimensional k E}) :
      ConnectedSpace (pullback f (Spec.map (ofHom (algebraMap k E.1))) : Scheme.{u}) :=
    have := E.2
    have := Algebra.isSeparable_tower_bot_of_isSeparable k E.1 K
    h E.1
  have : Nonempty (pullback f (Spec.map (ofHom (algebraMap k K))) : Scheme.{u}) :=
    have := this ⟨⊥, inferInstance⟩
    (finiteLevelMap f ⊥).surjective.nonempty
  refine connectedSpace_of_finite_level_fibers
    {E : IntermediateField k K // FiniteDimensional k E} _ (fun E ↦ finiteLevelMap f E.1)
    (fun E ↦ (finiteLevelMap f E.1).isOpenMap) (fun E ↦ (finiteLevelMap f E.1).isClosedMap)
    fun U hU x hx ↦ ?_
  obtain ⟨E, hE, hEU⟩ := exists_finiteLevelMap_fiber_subset f hU hx
  exact ⟨⟨E, hE⟩, hEU⟩

end FiniteLevel

/-- A scheme over a field is geometrically connected if and only if its base changes to all finite
separable extensions are connected. -/
@[stacks 0389, ega "IV 8.4.5" "more general", ega "IV 4.5.17" "more general"]
theorem geometricallyConnected_iff_forall_finite_separable
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    GeometricallyConnected f ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
        [Algebra.IsSeparable k k'],
        ConnectedSpace ↥(pullback f
          (Spec.map (CommRingCat.ofHom (algebraMap k k')))) := by
  refine ⟨fun hf k' _ _ _ _ ↦ hf.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _),
    fun h ↦ ?_⟩
  rw [geometricallyConnected_iff_baseChange_fieldExtension k (SeparableClosure k) f,
    geometricallyConnected_iff_connectedSpace]
  exact connectedSpace_separableClosure f h

end AlgebraicGeometry
