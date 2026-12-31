/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BirationalCurveFinite/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import SchemeTheory.Varieties.ComponentDegrees.Basic

/-!
# A morphism of proper curves bijective on one-dimensional generic points is finite

Let `k` be a field and let `f : X' ⟶ X` be a morphism over `k` between schemes proper over `k`
of dimension at most one. If `f` maps the generic points of the one-dimensional irreducible
components of `X'` bijectively onto those of `X`, then `f` is finite. This is the first step of the
proof of [Stacks, Tag 0AYU].

## Main results

The elided prefix is `DCAG.AlgebraicGeometry.BirationalCurveFinite`, except for the first.

* `DCAG.Topology.Dimension.topologicalKrullDim_le_zero_of_quasiSober_of_t1Space`: a sober `T1`
  space has Krull dimension at most zero.
* `isClosed_singleton_of_notMem_genericPointsOne`: on a scheme of dimension at most one, a point
  which is not the generic point of a one-dimensional irreducible component is closed.
* `isDiscrete_of_forall_isClosed_singleton`: a closed subset of a Noetherian scheme all of whose
  points are closed is discrete.
* `isDiscrete_preimage_singleton`: every fiber of `f` is discrete.
* `isFinite_of_bijOn_genericPointsOne`: `f` is finite.

## References

* [Stacks Project, Tag 0AYU](https://stacks.math.columbia.edu/tag/0AYU)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.ComponentDegrees

universe u

namespace DCAG.Topology.Dimension

/-- A sober `T1` space has Krull dimension at most zero. -/
theorem topologicalKrullDim_le_zero_of_quasiSober_of_t1Space {S : Type u}
    [TopologicalSpace S] [T1Space S] [QuasiSober S] : topologicalKrullDim S ≤ 0 := by
  refine Order.krullDim_nonpos_iff_forall_isMax.2 fun C D hCD ↦ ?_
  obtain ⟨w, hw⟩ := QuasiSober.sober D.2 D.3
  have hDw : D.carrier = {w} := by
    rw [← isGenericPoint_def.1 hw, (isClosed_singleton (x := w)).closure_eq]
  obtain ⟨c, hc⟩ := C.2.1
  have hcD : c ∈ D.carrier := hCD hc
  rw [hDw, Set.mem_singleton_iff] at hcD
  change D.carrier ⊆ C.carrier
  rw [hDw, ← hcD]
  exact Set.singleton_subset_iff.2 hc

end DCAG.Topology.Dimension

namespace DCAG.AlgebraicGeometry.BirationalCurveFinite

/-! ### Closed points of a scheme of dimension at most one -/

/-- On a scheme of dimension at most one, a point which is not the generic point of a
one-dimensional irreducible component is closed. See also [EGA, II 7.4.3]. -/
theorem isClosed_singleton_of_notMem_genericPointsOne {X : Scheme.{u}}
    (hdim : topologicalKrullDim (X : Type u) ≤ 1) {x : X} (hx : x ∉ genericPointsOne X) :
    IsClosed ({x} : Set X) := by
  by_cases hgen : x ∈ genericPoints (X : Type u)
  · have hz : topologicalKrullDim (closure ({x} : Set X)) ≤ 0 :=
      ENat.WithBot.lt_add_one_iff.mp (by
        simpa using ((topologicalKrullDim_subspace_le _ _).trans hdim).lt_of_ne
          fun h ↦ hx (mem_genericPointsOne_iff.mpr ⟨hgen, h⟩))
    have hxmem : x ∈ closure ({x} : Set X) := subset_closure rfl
    have hsing : closure ({x} : Set X) = {x} := by
      refine Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure
      have hspec : x ⤳ y := specializes_iff_mem_closure.mpr hy
      have heq := DCAG.Topology.Dimension.eq_of_specializes_of_topologicalKrullDim_le_zero hz
        (x := (⟨x, hxmem⟩ : closure ({x} : Set X))) (y := ⟨y, hy⟩)
        ((Topology.IsInducing.subtypeVal (t := closure ({x} : Set X))).specializes_iff.mp hspec)
      exact (congrArg Subtype.val heq).symm
    rw [← hsing]
    exact isClosed_closure
  · refine DCAG.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset
      hdim (T := closure ({x} : Set X)) isClosed_closure ?_ (subset_closure rfl)
    intro C hC hCsub
    have hmax := hC.2 ((isIrreducible_singleton (x := x)).closure) hCsub
    have hCeq : C = closure ({x} : Set X) := Set.Subset.antisymm hCsub hmax
    exact hgen (show closure ({x} : Set X) ∈ irreducibleComponents (X : Type u) from hCeq ▸ hC)

/-- A closed subset of a Noetherian scheme all of whose points are closed is discrete. See also
[EGA, I 6.2.2]. -/
theorem isDiscrete_of_forall_isClosed_singleton {X : Scheme.{u}} [IsNoetherian X]
    {s : Set X} (hs : IsClosed s) (hcl : ∀ x ∈ s, IsClosed ({x} : Set X)) :
    _root_.IsDiscrete s := by
  have : T1Space ↥s := ⟨fun x ↦ by
    have hx : ({x} : Set ↥s) = Subtype.val ⁻¹' ({(x : X)} : Set X) := by
      ext y; simp [Subtype.ext_iff]
    rw [hx]
    exact (hcl x.1 x.2).preimage continuous_subtype_val⟩
  have : QuasiSober ↥s := hs.isClosedEmbedding_subtypeVal.quasiSober
  have hfin : (Set.univ : Set ↥s).Finite :=
    DCAG.Topology.Dimension.finite_of_topologicalKrullDim_le_zero
      DCAG.Topology.Dimension.topologicalKrullDim_le_zero_of_quasiSober_of_t1Space
  have : Finite ↥s := Set.finite_univ_iff.mp hfin
  exact _root_.isDiscrete_iff_discreteTopology.mpr Finite.instDiscreteTopology

/-! ### Fibers under the bijection hypothesis -/

/-- Let `f : X' ⟶ X`, `p : X ⟶ Y` and `p' : X' ⟶ Y` be morphisms with `f ≫ p = p'`. If `p'` is
proper and `p` is separated, then `f` is proper. -/
theorem isProper_of_comp_eq {X' X Y : Scheme.{u}} {f : X' ⟶ X} {p : X ⟶ Y}
    {p' : X' ⟶ Y} [IsProper p'] [IsSeparated p] (hfOver : f ≫ p = p') : IsProper f :=
  have : IsProper (f ≫ p) := by rw [hfOver]; infer_instance
  IsProper.of_comp f p

section Fibres

variable (k : Type u) [Field k] {X' X : Scheme.{u}} (p' : X' ⟶ Spec (.of k))
  (p : X ⟶ Spec (.of k)) [IsProper p'] [IsProper p]

/-- Let `f : X' ⟶ X` be a morphism between proper schemes over a field, with `X'` of dimension at
most one. The fiber of `f` over the generic point of a one-dimensional component of `X` consists of
generic points of one-dimensional components of `X'`. -/
theorem preimage_singleton_subset_genericPointsOne
    (hdimX' : topologicalKrullDim (X' : Type u) ≤ 1) (f : X' ⟶ X) (hfOver : f ≫ p = p')
    {y : X} (hy : y ∈ genericPointsOne X) : f ⁻¹' {y} ⊆ genericPointsOne X' := by
  have : IsProper f := isProper_of_comp_eq hfOver
  intro x hx
  by_contra hxgen
  have hxclosed := isClosed_singleton_of_notMem_genericPointsOne hdimX' hxgen
  have himage : IsClosed (f.base '' ({x} : Set X')) := f.isClosedMap _ hxclosed
  have hyclosed : IsClosed ({y} : Set X) := by
    rw [Set.image_singleton, (Set.mem_singleton_iff.mp hx)] at himage
    simpa using himage
  have hdimy := (mem_genericPointsOne_iff.mp hy).2
  rw [hyclosed.closure_eq] at hdimy
  have hzero : topologicalKrullDim ({y} : Set X) ≤ 0 :=
    DCAG.Topology.Dimension.topologicalKrullDim_le_zero_of_quasiSober_of_t1Space
  rw [hdimy] at hzero
  norm_num at hzero

/-- Let `f : X' ⟶ X` be a morphism over a field between proper schemes of dimension at most one,
which maps the generic points of the one-dimensional components of `X'` bijectively onto those of
`X`. Then every fiber of `f` is discrete. -/
theorem isDiscrete_preimage_singleton
    (hdimX' : topologicalKrullDim (X' : Type u) ≤ 1)
    (hdimX : topologicalKrullDim (X : Type u) ≤ 1)
    (f : X' ⟶ X) (hfOver : f ≫ p = p')
    (hbij : Set.BijOn f (genericPointsOne X') (genericPointsOne X)) (y : X) :
    _root_.IsDiscrete (f ⁻¹' {y}) := by
  have : IsProper f := isProper_of_comp_eq hfOver
  have : IsNoetherian X' := isNoetherian_of_isProper_over_field k p'
  by_cases hy : y ∈ genericPointsOne X
  · have hsub := preimage_singleton_subset_genericPointsOne k p' p hdimX' f hfOver hy
    have hss : (f ⁻¹' {y}).Subsingleton := fun a ha b hb ↦
      hbij.injOn (hsub ha) (hsub hb)
        ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
    have : Subsingleton ↥(f ⁻¹' {y}) := ⟨fun a b ↦ Subtype.ext (hss a.2 b.2)⟩
    exact _root_.isDiscrete_iff_discreteTopology.mpr inferInstance
  · have hyclosed := isClosed_singleton_of_notMem_genericPointsOne hdimX hy
    refine isDiscrete_of_forall_isClosed_singleton (hyclosed.preimage f.continuous) ?_
    intro z hz
    refine isClosed_singleton_of_notMem_genericPointsOne hdimX' fun hzgen ↦ ?_
    exact hy ((Set.mem_singleton_iff.mp hz) ▸ hbij.mapsTo hzgen)

/-- Let `f : X' ⟶ X` be a morphism over a field between proper schemes of dimension at most one. If
`f` maps the generic points of the one-dimensional components of `X'` bijectively onto those of `X`,
then `f` is finite. This is the first step of the proof of [Stacks, Tag 0AYU]. -/
theorem isFinite_of_bijOn_genericPointsOne
    (hdimX' : topologicalKrullDim (X' : Type u) ≤ 1)
    (hdimX : topologicalKrullDim (X : Type u) ≤ 1)
    (f : X' ⟶ X) (hfOver : f ≫ p = p')
    (hbij : Set.BijOn f (genericPointsOne X') (genericPointsOne X)) : IsFinite f :=
  have : IsProper f := isProper_of_comp_eq hfOver
  have : LocallyQuasiFinite f :=
    locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr
      (isDiscrete_preimage_singleton k p' p hdimX' hdimX f hfOver hbij)
  IsFinite.of_isProper_of_locallyQuasiFinite f

end Fibres

end DCAG.AlgebraicGeometry.BirationalCurveFinite
