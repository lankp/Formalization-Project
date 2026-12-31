/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EtaleLocal/QuasiFiniteLocalAtSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import SchemeTheory.Descent.EtaleLocal.Defs
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource

/-!
# Local quasi-finiteness is étale local on source and target

The property is that a morphism is locally of finite type and locally quasi-finite, since Mathlib's
`AlgebraicGeometry.LocallyQuasiFinite` does not include the first condition.

## Main results

* `AlgebraicGeometry.locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget`: this
  statement.

## References

* [Stacks Project, Tag 04R3](https://stacks.math.columbia.edu/tag/04R3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `k ≫ b = a ≫ f` with `a` and `b` étale and `k` locally quasi-finite. Then `a u` is isolated
in the fibre of `f`. -/
private theorem isOpen_singleton_preimage_of_etale_square {X Y U V : Scheme.{u}} {f : X ⟶ Y}
    {a : U ⟶ X} {b : V ⟶ Y} {k : U ⟶ V} [Etale a] [Etale b] [LocallyQuasiFinite k]
    (hcomm : k ≫ b = a ≫ f) (y : Y) (u : U) (hu : f (a u) = y)
    (z : (f ⁻¹' {y} : Set X)) (hz : a u = z.1) :
    IsOpen ({z} : Set (f ⁻¹' {y} : Set X)) := by
  have hbk : ∀ w : U, b (k w) = f (a w) := fun w ↦ by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hcomm]
  have hset : (k ⁻¹' (b ⁻¹' {y}) : Set U) = a ⁻¹' (f ⁻¹' {y}) := by
    ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, hbk w]
  have hD : _root_.IsDiscrete (a ⁻¹' (f ⁻¹' {y}) : Set U) :=
    hset ▸ k.isDiscrete_preimage (b.isDiscrete_preimage_singleton y)
  have huD : u ∈ (a ⁻¹' (f ⁻¹' {y}) : Set U) := by simpa using hu
  have : DiscreteTopology (a ⁻¹' (f ⁻¹' {y}) : Set U) := hD.to_subtype
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp
    (isOpen_discrete ({(⟨u, huD⟩ : (a ⁻¹' (f ⁻¹' {y}) : Set U))} : Set _))
  have hOu : ∀ w (hw : w ∈ (a ⁻¹' (f ⁻¹' {y}) : Set U)), w ∈ O ↔ w = u := fun w hw ↦ by
    simpa [Subtype.ext_iff] using Set.ext_iff.mp hOeq ⟨w, hw⟩
  have huO : u ∈ O := (hOu u huD).2 rfl
  refine isOpen_induced_iff.mpr ⟨a '' O, a.isOpenMap O hO, ?_⟩
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨?_, fun hw ↦ ⟨u, huO, hz.trans (congrArg Subtype.val hw.symm)⟩⟩
  rintro ⟨u', hu'O, hu'w⟩
  have hu'D : u' ∈ (a ⁻¹' (f ⁻¹' {y}) : Set U) := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hu'w]
    exact w.2
  exact Subtype.ext (hu'w.symm.trans ((congrArg a ((hOu u' hu'D).1 hu'O)).trans hz))

/-- Being locally of finite type and locally quasi-finite is étale local on source and target. -/
@[stacks 04R3 "locally quasi-finite"]
theorem locallyOfFiniteType_inf_locallyQuasiFinite_isEtaleLocalOnSourceAndTarget :
    IsEtaleLocalOnSourceAndTarget
      ((@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})) where
  precomp :=
    { precomp := fun i hi _f hf ↦ by
        have : Etale i := hi
        have : LocallyOfFiniteType _f := hf.1
        have : LocallyQuasiFinite _f := hf.2
        exact ⟨inferInstance, inferInstance⟩ }
  pullbackSnd_of_etale f hf g _ := by
    have : LocallyOfFiniteType f := hf.1
    have : LocallyQuasiFinite f := hf.2
    exact ⟨inferInstance, inferInstance⟩
  iff_forall_exists_etale_neighborhood {X Y} f := by
    refine ⟨fun hf x ↦ ⟨X, Y, 𝟙 X, 𝟙 Y, f, x, inferInstance, inferInstance, by simp, by simp,
      hf⟩, fun h ↦ ?_⟩
    have hft : LocallyOfFiniteType f :=
      (LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget.iff_forall_exists_etale_neighborhood
        f).mpr fun x ↦ by
          obtain ⟨U, V, a, b, k, u, ha, hb, hau, hcomm, hP⟩ := h x
          exact ⟨U, V, a, b, k, u, ha, hb, hau, hcomm, hP.1⟩
    refine ⟨hft, ?_⟩
    rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
    intro y
    rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
    intro z
    obtain ⟨U, V, a, b, k, u, ha, hb, hau, hcomm, hP⟩ := h z.1
    have : Etale a := ha
    have : Etale b := hb
    have : LocallyQuasiFinite k := hP.2
    exact isOpen_singleton_preimage_of_etale_square hcomm y u
      (by rw [hau]; exact z.2) z hau

end AlgebraicGeometry
