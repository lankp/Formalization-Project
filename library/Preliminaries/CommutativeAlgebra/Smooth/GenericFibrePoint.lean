/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/GenericFibrePoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Smooth.GeometricallyIrreducibleFibres

/-!
# The generic point of a fibre of a smooth ring map

Let `R → B` be smooth with geometrically irreducible fibres and let `r` be a prime of `R`. Then the
prime `rB` is the generic point of the fibre of `Spec B → Spec R` over `r`.

## Main results

* `Ideal.comap_map_eq_self_of_smooth_of_geometricallyIrreducible`: `rB` lies over `r`.
* `Ideal.eq_map_of_mem_fiber_of_fiber_le`: a point of the fibre that is contained in all others is
  `rB`.

## References

* [Stacks Project, Tag 05HX](https://stacks.math.columbia.edu/tag/05HX)
* [Stacks Project, Tag 00QD](https://stacks.math.columbia.edu/tag/00QD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace Ideal

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- A prime of `B` contracting to `r` contains the extension `rB`. -/
theorem map_le_of_comap_eq (r : Ideal R) (q : Ideal B)
    (hq : q.comap (algebraMap R B) = r) : r.map (algebraMap R B) ≤ q :=
  Ideal.map_le_iff_le_comap.2 (hq ▸ le_rfl)

/-- If some ideal of `B` contracts to `r`, then the extension `rB` contracts to `r` as well. -/
theorem comap_map_eq_self_of_exists_comap_eq (r : Ideal R)
    (h : ∃ q : Ideal B, q.comap (algebraMap R B) = r) :
    (r.map (algebraMap R B)).comap (algebraMap R B) = r := by
  obtain ⟨q, hq⟩ := h
  refine le_antisymm ?_ Ideal.le_comap_map
  calc (r.map (algebraMap R B)).comap (algebraMap R B)
      ≤ q.comap (algebraMap R B) := Ideal.comap_mono (map_le_of_comap_eq r q hq)
    _ = r := hq

variable (R B) in
/-- The extension `rB` contracts to `r`, for `R → B` smooth with geometrically irreducible fibres:
such a morphism of spectra is surjective, so the fibre over `r` is nonempty. -/
theorem comap_map_eq_self_of_smooth_of_geometricallyIrreducible [Algebra.Smooth R B]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap R B)))] (r : Ideal R)
    [r.IsPrime] : (r.map (algebraMap R B)).comap (algebraMap R B) = r := by
  have hs : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B))) := inferInstance
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R B)) := hs.surj
  obtain ⟨q, hq⟩ := hsurj ⟨r, ‹_›⟩
  exact comap_map_eq_self_of_exists_comap_eq r ⟨q.asIdeal, congrArg PrimeSpectrum.asIdeal hq⟩

variable (R B) in
/-- The point of `Spec B` defined by the extension `rB` lies in the fibre over `r`. -/
theorem comap_mk_map_eq [Algebra.Smooth R B]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap R B)))] (r : Ideal R)
    [r.IsPrime] :
    PrimeSpectrum.comap (algebraMap R B)
        ⟨r.map (algebraMap R B), isPrime_map_of_smooth_of_geometricallyIrreducible R B r⟩ =
      ⟨r, ‹_›⟩ :=
  PrimeSpectrum.ext (comap_map_eq_self_of_smooth_of_geometricallyIrreducible R B r)

variable (R B) in
/-- In particular the generic point of the fibre, which exists because the fibre is irreducible, is
the point defined by `rB`. -/
theorem eq_map_of_mem_fiber_of_fiber_le [Algebra.Smooth R B]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap R B)))] (r : Ideal R)
    [r.IsPrime] (q : PrimeSpectrum B)
    (hq : PrimeSpectrum.comap (algebraMap R B) q = ⟨r, ‹_›⟩)
    (hle : ∀ q' : PrimeSpectrum B, PrimeSpectrum.comap (algebraMap R B) q' = ⟨r, ‹_›⟩ →
      q.asIdeal ≤ q'.asIdeal) :
    q.asIdeal = r.map (algebraMap R B) :=
  le_antisymm
    (hle ⟨r.map (algebraMap R B), isPrime_map_of_smooth_of_geometricallyIrreducible R B r⟩
      (comap_mk_map_eq R B r))
    (map_le_of_comap_eq r q.asIdeal (congrArg PrimeSpectrum.asIdeal hq))

end Ideal
