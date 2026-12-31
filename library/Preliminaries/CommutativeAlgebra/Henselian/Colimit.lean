/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/Colimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Henselian

/-!
# Directed colimits of henselian local rings

Let `R` be the colimit of a directed system of local rings with local transition maps.

## Main results

* `HenselianLocalRing.of_forall_finset`: a local ring is henselian if its finite subsets come from
  henselian local rings.
* `isLocalRing_colimitRing`, `isLocalHom_colimitOf`: `R` is a local ring and the maps to `R` are
  local.
* `henselianLocalRing_colimitRing`: if all rings of the system are henselian, then `R` is henselian.

If all rings are strictly henselian, then so is `R`.

## References

* [Stacks Project, Tag 04GI](https://stacks.math.columbia.edu/tag/04GI)
-/

@[expose] public section

open IsLocalRing

open Polynomial in
/-- A local ring is henselian if every finite set of its elements lies in the image of a local
homomorphism from a henselian local ring. -/
theorem HenselianLocalRing.of_forall_finset {R : Type*} [CommRing R] [IsLocalRing R]
    (h : ∀ s : Finset R, ∃ (S : Type*) (_ : CommRing S) (_ : HenselianLocalRing S) (φ : S →+* R),
      IsLocalHom φ ∧ ↑s ⊆ Set.range φ) : HenselianLocalRing R := by
  classical
  refine { is_henselian := fun g hg a hev hder ↦ ?_ }
  obtain ⟨S, _, _, φ, _, hφ⟩ := h (insert a g.coeffs)
  obtain ⟨b, rfl⟩ := hφ (Finset.mem_insert_self _ _)
  have hlift : g ∈ lifts φ := (lifts_iff_coeff_lifts _).mpr fun n ↦ by
    by_cases hn : g.coeff n = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    · exact hφ (Finset.mem_insert_of_mem (coeff_mem_coeffs hn))
  obtain ⟨p, rfl, -, hp⟩ := lifts_and_natDegree_eq_and_monic hlift hg
  rw [derivative_map, eval_map_apply] at hder
  rw [eval_map_apply] at hev
  obtain ⟨c, hc, hcb⟩ := HenselianLocalRing.is_henselian p hp b (fun hu ↦ hev (hu.map φ))
    (isUnit_of_map_unit φ _ hder)
  exact ⟨φ c, hc.map, map_sub φ c b ▸ map_nonunit φ _ hcb⟩

variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
  (G : ι → Type*) [(i : ι) → CommRing (G i)] [(i : ι) → IsLocalRing (G i)]
  (f : (i j : ι) → i ≤ j → (G i →+* G j))
  [DirectedSystem G (fun i j h ↦ (f i j h : G i → G j))]
  (hlocal : ∀ i j (h : i ≤ j), IsLocalHom (f i j h))

/-- The colimit ring `R = colim_i R_i`. See also [EGA, 0 1.4.5]. -/
noncomputable abbrev colimitRing : Type _ :=
  Ring.DirectLimit G (fun i j h ↦ (f i j h : G i → G j))

/-- The structure map `φ_i : R_i → R` into the colimit. See also [EGA, 0 1.4.5],
[EGA, 0 10.3.1.3]. -/
noncomputable abbrev colimitOf (i : ι) : G i →+* colimitRing G f :=
  Ring.DirectLimit.of G (fun i j h ↦ (f i j h : G i → G j)) i

include hlocal

/-! ## Reusable colimit facts -/

omit [∀ (i : ι), IsLocalRing (G i)] hlocal in
/-- If the image of `x : G i` in the colimit is a unit, then the image of `x` in some `G j` is a
unit. -/
theorem colimit_isUnit_descend (i : ι) (x : G i)
    (hu : IsUnit (colimitOf G f i x)) :
    ∃ (j : ι) (h : i ≤ j), IsUnit (f i j h x) := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  obtain ⟨j, y, rfl⟩ := Ring.DirectLimit.exists_of w
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  have h : colimitOf G f k (f i k hik x * f j k hjk y - 1) = 0 := by
    rw [map_sub, map_mul, Ring.DirectLimit.of_f, Ring.DirectLimit.of_f, hw, map_one, sub_self]
  obtain ⟨l, hkl, hl⟩ := Ring.DirectLimit.of.zero_exact h
  rw [map_sub, map_mul, map_one, sub_eq_zero] at hl
  refine ⟨l, hik.trans hkl, ?_⟩
  rw [← DirectedSystem.map_map (f := fun i j h ↦ (f i j h : G i → G j)) hik hkl]
  exact .of_mul_eq_one _ hl

omit hlocal in
/-- A directed colimit of local rings is nontrivial. -/
theorem colimit_nontrivial : Nontrivial (colimitRing G f) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨0, 1, fun heq ↦ ?_⟩
  obtain ⟨j, hij, hl⟩ := Ring.DirectLimit.of.zero_exact
    (show colimitOf G f i 1 = 0 by rw [map_one, ← heq])
  exact one_ne_zero ((map_one (f i j hij)).symm.trans hl)

/-- A directed colimit of local rings along local homomorphisms is a local ring. See also
[EGA, IV 18.8.6], [SGA, 3 V 4.1.2], [EGA, 0 10.3.1.3], [EGA, IV 18.6.14]. -/
theorem isLocalRing_colimitRing : IsLocalRing (colimitRing G f) := by
  have := colimit_nontrivial G f
  refine .of_nonunits_add fun a b ha hb hab ↦ ?_
  obtain ⟨i, x, rfl⟩ := Ring.DirectLimit.exists_of a
  obtain ⟨j, y, rfl⟩ := Ring.DirectLimit.exists_of b
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  rw [← Ring.DirectLimit.of_f hik x] at ha hab
  rw [← Ring.DirectLimit.of_f hjk y, ← map_add] at hab
  rw [← Ring.DirectLimit.of_f hjk y] at hb
  obtain ⟨l, hkl, hl⟩ := colimit_isUnit_descend G f k _ hab
  have := hlocal k l hkl
  exact (isUnit_or_isUnit_of_isUnit_add (hl.of_map (f k l hkl))).elim
    (fun h ↦ ha (h.map (colimitOf G f k))) fun h ↦ hb (h.map (colimitOf G f k))

omit [∀ i, IsLocalRing (G i)] in
/-- The maps from the stages to a directed colimit of local rings along local homomorphisms are
local. See also [EGA, IV 18.8.6]. -/
theorem isLocalHom_colimitOf (i : ι) :
    IsLocalHom (colimitOf G f i) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨j, hij, hu⟩ := colimit_isUnit_descend G f i x hx
  have := hlocal i j hij
  exact hu.of_map (f i j hij)

omit hlocal [∀ i, IsLocalRing (G i)] [DirectedSystem G (fun i j h ↦ (f i j h : G i → G j))] in
/-- A finite set of elements of a directed colimit comes from a stage. -/
theorem exists_subset_range_colimitOf (s : Finset (colimitRing G f)) :
    ∃ k, ↑s ⊆ Set.range (colimitOf G f k) := by
  classical
  choose i x hx using fun a : colimitRing G f ↦ Ring.DirectLimit.exists_of a
  obtain ⟨k, hk⟩ := (s.image i).exists_le
  exact ⟨k, fun a ha ↦ ⟨f _ k (hk _ (Finset.mem_image_of_mem i ha)) (x a),
    (Ring.DirectLimit.of_f _ _).trans (hx a)⟩⟩

/-- A directed colimit of henselian local rings along local homomorphisms is henselian. See also
[EGA, IV 18.6.14]. -/
@[stacks 04GI "henselian"]
theorem henselianLocalRing_colimitRing (hhens : ∀ i, HenselianLocalRing (G i)) :
    HenselianLocalRing (colimitRing G f) := by
  have := isLocalRing_colimitRing G f hlocal
  refine .of_forall_finset fun s ↦ ?_
  obtain ⟨k, hk⟩ := exists_subset_range_colimitOf G f s
  exact ⟨G k, inferInstance, hhens k, colimitOf G f k, isLocalHom_colimitOf G f hlocal k, hk⟩
