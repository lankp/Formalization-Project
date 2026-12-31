/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeAssassin/FiberBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Divisors.MorphismAssociatedPoints.BaseChange

/-!
# Associated points in a fibre after base change

## Main results

* `DCAG.RelativeAssassin.associatedPoints_fiber_subset_preimage_iff_baseChange`: that the associated
  points of `F` in a fibre are in an open `U` is invariant under extension of the base point.

## References

* [Stacks Project, Tag 05KQ](05KQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeAssassin

/-- A point over `s` of the relative assassin of `G` is the image of an associated point of `G` in
the fibre over `s`. -/
lemma exists_mem_associatedPoints_fiber_of_mem_relativeAssassin {X Y : Scheme.{u}} (φ : X ⟶ Y)
    (G : X.Modules) {s : Y} {z : X} (hz : φ z = s)
    (hA : z ∈ DCAG.Divisors.relativeAssassin φ G) :
    ∃ y ∈ DCAG.Divisors.associatedPoints ((Scheme.Modules.pullback (φ.fiberι s)).obj G),
      φ.fiberι s y = z := by
  have hy : φ.fiberι s ((φ.fiberHomeo s).symm ⟨z, hz⟩) = z := by simp
  exact ⟨(φ.fiberHomeo s).symm ⟨z, hz⟩,
    (DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin φ G s _).mpr
      (hy.symm ▸ hA), hy⟩

/-- An associated point of `F` in the fibre over `g s'` is the image of a point over `s'` of the
relative assassin of the base change of `F`. -/
private lemma exists_mem_relativeAssassin_pullback {X S S' : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsQuasicoherent] (g : S' ⟶ S)
    (s' : S') {x : f.fiber (g s')}
    (hx : x ∈ DCAG.Divisors.associatedPoints ((Scheme.Modules.pullback (f.fiberι (g s'))).obj F)) :
    ∃ z ∈ DCAG.Divisors.relativeAssassin (pullback.snd f g)
        ((Scheme.Modules.pullback (pullback.fst f g)).obj F),
      pullback.fst f g z = f.fiberι (g s') x ∧ pullback.snd f g z = s' := by
  let T : Scheme.Pullback.Triplet f g :=
    Scheme.Pullback.Triplet.mk' (f.fiberι (g s') x) s' (f.apply_fiberι (g s') x)
  obtain ⟨p, Z, hZ, hp⟩ := exists_isGenericPoint_mem_irreducibleComponents T.tensor
  have hzx : pullback.fst f g (T.SpecTensorTo p) = f.fiberι (g s') x := T.fst_SpecTensorTo_apply p
  refine ⟨T.SpecTensorTo p, (mem_relativeAssassin_pullback_iff f g F _).mpr
    ⟨hzx ▸ (DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin
      f F (g s') x).mp hx, ?_⟩, hzx, T.snd_SpecTensorTo_apply p⟩
  let P : (Σ T : Scheme.Pullback.Triplet f g, Spec T.tensor) → Prop := fun q ↦
    ∃ Z ∈ irreducibleComponents (Spec q.1.tensor), IsGenericPoint q.2 Z
  have he := (Scheme.Pullback.carrierEquiv (f := f) (g := g)).apply_symm_apply ⟨T, p⟩
  exact show P (Scheme.Pullback.carrierEquiv (Scheme.Pullback.carrierEquiv.symm ⟨T, p⟩)) from
    he.symm ▸ (show P ⟨T, p⟩ from ⟨Z, hZ, hp⟩)

/-- The associated points of `F` in the fibre over `g s'` are in `U` if and only if those of the
base change of `F` in the fibre over `s'` are in the inverse image of `U`. -/
@[stacks 05KQ]
theorem associatedPoints_fiber_subset_preimage_iff_baseChange
    {X S S' : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (F : X.Modules) [F.IsQuasicoherent]
    (U : X.Opens) (g : S' ⟶ S) (s' : S') :
    DCAG.Divisors.associatedPoints
          ((Scheme.Modules.pullback (f.fiberι (g s'))).obj F) ⊆
        (f.fiberι (g s')) ⁻¹' (U : Set X) ↔
      DCAG.Divisors.associatedPoints
            ((Scheme.Modules.pullback ((pullback.snd f g).fiberι s')).obj
              ((Scheme.Modules.pullback (pullback.fst f g)).obj F)) ⊆
          ((pullback.snd f g).fiberι s') ⁻¹'
            ((pullback.fst f g) ⁻¹' (U : Set X)) := by
  refine ⟨fun h x' hx' ↦ ?_, fun h x hx ↦ ?_⟩
  · let z := (pullback.snd f g).fiberι s' x'
    have hfg : f (pullback.fst f g z) = g s' := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
        (pullback.snd f g).apply_fiberι s' x']
    obtain ⟨y, hy, hyι⟩ := exists_mem_associatedPoints_fiber_of_mem_relativeAssassin f F hfg
      ((mem_relativeAssassin_pullback_iff f g F z).mp
        ((DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin
          (pullback.snd f g) _ s' x').mp hx')).1
    simpa [z, hyι] using h hy
  · obtain ⟨z, hz, hzx, hzs⟩ := exists_mem_relativeAssassin_pullback f F g s' hx
    obtain ⟨y, hy, hyι⟩ :=
      exists_mem_associatedPoints_fiber_of_mem_relativeAssassin (pullback.snd f g) _ hzs hz
    simpa [hyι, hzx] using h hy

end DCAG.RelativeAssassin
