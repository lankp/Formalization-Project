/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/FindingAffineOpens/OpenImmersionCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; proofs; reduced to the declarations
that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Irreducible.GenericPoints
public import Preliminaries.Topology.Sober.Generization

/-!
# A criterion for open immersions

Let `f` be a separated morphism that is an open immersion on each member of an open cover of the
source. If `f` is injective on the generic points of the irreducible components, then `f` is an open
immersion.

## Main results

* `AlgebraicGeometry.isOpenImmersion_of_openCover_source_of_separated_of_genericPoints_injOn`:
  the criterion.
* `AlgebraicGeometry.exists_genericPoint_specializes`: every point is a specialization of a generic
  point.

## References

* [Stacks, Tag 09NG]
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Every point of a scheme is a specialization of the generic point of an irreducible component. -/
lemma exists_genericPoint_specializes {X : Scheme.{u}} (x : X) :
    ∃ η, η ∈ genericPoints X ∧ η ⤳ x := by
  let Z : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  exact ⟨genericPoints.ofComponent Z, (genericPoints.ofComponent Z).2,
    (genericPoints.isGenericPoint_ofComponent Z).specializes mem_irreducibleComponent⟩

/-- A point that an open immersion maps to a generic point is a generic point. -/
lemma mem_genericPoints_of_isOpenImmersion_apply {A B : Scheme.{u}} (f : A ⟶ B)
    [IsOpenImmersion f] {x : A} (hx : f x ∈ genericPoints B) : x ∈ genericPoints A :=
  (mem_genericPoints_iff_forall_specializes_eq x).2 fun _ h ↦ f.isOpenEmbedding.injective
    ((mem_genericPoints_iff_forall_specializes_eq _).1 hx _ (h.map f.continuous))

/-- An open immersion maps generic points to generic points. -/
lemma genericPoints_map_of_openImmersion
    {A B : Scheme.{u}} (j : A ⟶ B) [IsOpenImmersion j]
    {a : A} (ha : a ∈ genericPoints A) : j a ∈ genericPoints B := by
  refine (mem_genericPoints_iff_forall_specializes_eq (j a)).2 fun b hba ↦ ?_
  obtain ⟨a', ha', rfl⟩ := j.isOpenEmbedding.generalizingMap hba
  rw [(mem_genericPoints_iff_forall_specializes_eq a).1 ha a' ha']

/-- The first projection of the diagonal at `a` is `a`. -/
private lemma pullback_fst_diagonal_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (a : X) :
    pullback.fst f f (pullback.diagonal f a) = a := by
  simp only [← Scheme.Hom.comp_apply, pullback.diagonal_fst]
  simp

/-- The second projection of the diagonal at `a` is `a`. -/
private lemma pullback_snd_diagonal_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (a : X) :
    pullback.snd f f (pullback.diagonal f a) = a := by
  simp only [← Scheme.Hom.comp_apply, pullback.diagonal_snd]
  simp

/-- Let `f : X ⟶ Y` be an open immersion on the members of an open cover of `X`, and injective on
generic points. Then every generic point of `X ×_Y X` lies on the diagonal. -/
private lemma mem_range_diagonal_of_mem_genericPoints {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : X.OpenCover) (h𝒰 : ∀ i, IsOpenImmersion (𝒰.f i ≫ f))
    (hinj : Set.InjOn f (genericPoints X)) {η : ↥(pullback f f)}
    (hη : η ∈ genericPoints ↥(pullback f f)) : η ∈ Set.range (pullback.diagonal f) := by
  obtain ⟨i, a, ha⟩ := 𝒰.exists_eq (pullback.fst f f η)
  obtain ⟨j, b, hb⟩ := 𝒰.exists_eq (pullback.snd f f η)
  let m := pullback.map (𝒰.f i ≫ f) (𝒰.f j ≫ f) f f (𝒰.f i) (𝒰.f j) (𝟙 Y) (by simp) (by simp)
  have hm : Set.range m = pullback.fst f f ⁻¹' Set.range (𝒰.f i) ∩
      pullback.snd f f ⁻¹' Set.range (𝒰.f j) := Scheme.Pullback.range_map ..
  have h₁ : IsOpenImmersion (m ≫ pullback.fst f f) := by
    rw [pullback.lift_fst]
    infer_instance
  have h₂ : IsOpenImmersion (m ≫ pullback.snd f f) := by
    rw [pullback.lift_snd]
    infer_instance
  obtain ⟨q, rfl⟩ : η ∈ Set.range m := hm ▸ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hq := mem_genericPoints_of_isOpenImmersion_apply m hη
  have h : pullback.fst f f (m q) = pullback.snd f f (m q) :=
    hinj (genericPoints_map_of_openImmersion (m ≫ pullback.fst f f) hq)
      (genericPoints_map_of_openImmersion (m ≫ pullback.snd f f) hq)
      (congrArg (fun k : pullback f f ⟶ Y ↦ k (m q)) (pullback.condition (f := f) (g := f)))
  obtain ⟨q', hq'⟩ : pullback.diagonal f (pullback.fst f f (m q)) ∈ Set.range m := by
    rw [hm]
    exact ⟨⟨a, ha.trans (pullback_fst_diagonal_apply f _).symm⟩,
      ⟨b, hb.trans (h.symm.trans (pullback_snd_diagonal_apply f _).symm)⟩⟩
  obtain rfl : q' = q := (m ≫ pullback.fst f f).isOpenEmbedding.injective
    ((congrArg (pullback.fst f f) hq').trans (pullback_fst_diagonal_apply f _))
  exact ⟨_, hq'.symm⟩

/-- **[Stacks, Tag 09NG]** Let the separated morphism `f` be an open immersion on the members of an
open cover of the source, and injective on the generic points of the irreducible components. Then
`f` is an open immersion. -/
@[stacks 09NG]
theorem isOpenImmersion_of_openCover_source_of_separated_of_genericPoints_injOn
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] (𝒰 : X.OpenCover)
    (h𝒰 : ∀ i, IsOpenImmersion (𝒰.f i ≫ f))
    (hinj : Set.InjOn f (genericPoints X)) :
    IsOpenImmersion f := by
  refine IsOpenImmersion.of_openCover_source f 𝒰 (fun x x' hxx' ↦ ?_) h𝒰
  obtain ⟨z, rfl, rfl⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := f) x x' hxx'
  obtain ⟨η, hη, hηz⟩ := exists_genericPoint_specializes z
  obtain ⟨w, rfl⟩ := hηz.mem_closed (pullback.diagonal f).isClosedEmbedding.isClosed_range
    (mem_range_diagonal_of_mem_genericPoints f 𝒰 h𝒰 hinj hη)
  exact (pullback_fst_diagonal_apply f w).trans (pullback_snd_diagonal_apply f w).symm

end AlgebraicGeometry
