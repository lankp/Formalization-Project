/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Basic
public import FourierMukai.Tags.Attribute

/-!
# Regular functions among the rational functions on a normal scheme

A section of the structure sheaf of a normal locally Noetherian scheme is determined by its germs at
the generic points, and a rational function comes from a section over an open subset `U` if and only
if it has no poles in `U`.

## Main results

* `AlgebraicGeometry.Scheme.eq_of_forall_germ_genericPoints_eq`: a section is determined by its
  germs at the generic points.
* `AlgebraicGeometry.Scheme.exists_section_iff_forall_orderAt_nonneg`: a rational function is
  regular if and only if its orders are nonnegative.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.5 (1).
-/

public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}} [IsNormal W]

/-- The local ring at a point of a normal scheme embeds in the local ring at every generic point
which specializes to it. -/
theorem injective_stalkSpecializes_of_mem_genericPoints {η x : W} (hη : η ∈ genericPoints W)
    (h : η ⤳ x) : Function.Injective (W.presheaf.stalkSpecializes h) := by
  let : Algebra (W.presheaf.stalk x) (W.presheaf.stalk η) :=
    (W.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isFractionRing_stalk_of_mem_genericPoints hη h
  exact IsFractionRing.injective (W.presheaf.stalk x) (W.presheaf.stalk η)

/-- A section of the structure sheaf of a normal scheme is determined by its germs at the generic
points. -/
theorem eq_of_forall_germ_genericPoints_eq {U : W.Opens} {s t : Γ(W, U)}
    (h : ∀ (η : genericPoints W) (hη : η.1 ∈ U),
      W.presheaf.germ U η.1 hη s = W.presheaf.germ U η.1 hη t) : s = t := by
  refine TopCat.Presheaf.section_ext W.sheaf U s t fun x hx ↦ ?_
  have hs := W.componentGenericPoint_specializes x
  refine injective_stalkSpecializes_of_mem_genericPoints (W.componentGenericPoint x).2 hs ?_
  exact (W.presheaf.germ_stalkSpecializes_apply hx hs s).trans
    ((h _ (hs.mem_open U.isOpen hx)).trans (W.presheaf.germ_stalkSpecializes_apply hx hs t).symm)

variable [IsLocallyNoetherian W]

/-- A rational function whose orders at the points of codimension one near `x` are nonnegative is a
section over a neighbourhood of `x`. -/
theorem exists_opens_section_of_forall_orderAt_nonneg {f : W.GenericFunctions} (x : W)
    (hf : ∀ z : W, coheight z = 1 → z ⤳ x → 0 ≤ W.orderAt f z) :
    ∃ (V : W.Opens) (_ : x ∈ V) (r : Γ(W, V)), ∀ (η : genericPoints W) (hη : η.1 ∈ V),
      W.presheaf.germ V η.1 hη r = f η := by
  have hc := W.componentGenericPoint_specializes x
  obtain ⟨a, ha⟩ := mem_range_stalkSpecializes_of_forall_orderAt_nonneg hc hf
  obtain ⟨V₀, hxV₀, r, rfl⟩ := W.presheaf.exists_germ_eq a
  obtain ⟨V₁, hxV₁, _⟩ := exists_isIntegral_opens_mem x
  refine ⟨V₀ ⊓ V₁, ⟨hxV₀, hxV₁⟩, W.presheaf.map (homOfLE inf_le_left).op r, fun η hη ↦ ?_⟩
  obtain rfl : η = W.componentGenericPoint x := Subtype.ext
    ((eq_genericPoint_of_specializes V₁ hη.2 η.2 specializes_rfl).trans
      (eq_genericPoint_of_specializes V₁ hxV₁ (W.componentGenericPoint x).2 hc).symm)
  rw [← ha, W.presheaf.germ_stalkSpecializes_apply hxV₀ hc]
  exact W.presheaf.germ_res_apply _ _ _ _

/-- **Remark 9.5 (1)** (`rem:vanishing-divisors`), regular functions: a rational function on a
normal scheme is regular on an open subset `U` if and only if its orders at the points of
codimension one of `U` are nonnegative.

Source statement: "Let $W$ be a normal Noetherian scheme and $U \subseteq W$ be an open subscheme.
A rational function $f$ on $U$ is regular on $U$ if, and only if, $\operatorname{ord}_P(f) \geq 0$
for every prime divisor $P$ meeting $U$."

A rational function on `U` is the restriction of one on `W`, and `W` is only locally Noetherian. -/
@[paper Lan26m "rem:vanishing-divisors" "(1, regular functions)"]
theorem exists_section_iff_forall_orderAt_nonneg (U : W.Opens) (f : W.GenericFunctions) :
    (∃ s : Γ(W, U), ∀ (η : genericPoints W) (hη : η.1 ∈ U), W.presheaf.germ U η.1 hη s = f η) ↔
      ∀ x ∈ U, coheight x = 1 → 0 ≤ W.orderAt f x := by
  constructor
  · rintro ⟨s, hs⟩ x hx h1
    have h := W.componentGenericPoint_specializes x
    by_cases h0 : f (W.componentGenericPoint x) = 0
    · rw [orderAt_eq f h1 _ h, h0, map_zero]
      rfl
    · exact (orderAt_nonneg_iff h1 h h0).2 ⟨W.presheaf.germ U x hx s,
        (W.presheaf.germ_stalkSpecializes_apply hx h s).trans (hs _ (h.mem_open U.isOpen hx))⟩
  · intro hf
    choose V hxV r hr using fun x : U ↦ exists_opens_section_of_forall_orderAt_nonneg x.1
      fun z hz hzx ↦ hf z (hzx.mem_open U.isOpen x.2) hz
    obtain ⟨s, hs, -⟩ := W.sheaf.existsUnique_gluing' (fun x ↦ V x ⊓ U) U
      (fun x ↦ homOfLE inf_le_right) (fun x hx ↦ Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩, hx⟩)
      (fun x ↦ W.presheaf.map (homOfLE inf_le_left).op (r x)) fun x y ↦ by
        refine eq_of_forall_germ_genericPoints_eq fun η hη ↦ ?_
        refine (W.presheaf.germ_res_apply _ _ _ _).trans (Eq.trans ?_
          (W.presheaf.germ_res_apply _ _ _ _).symm)
        exact ((W.presheaf.germ_res_apply _ _ _ _).trans (hr x η hη.1.1)).trans
          ((W.presheaf.germ_res_apply _ _ _ _).trans (hr y η hη.2.1)).symm
    refine ⟨s, fun η hη ↦ ?_⟩
    rw [← hr ⟨η.1, hη⟩ η (hxV _)]
    refine (W.presheaf.germ_res_apply (homOfLE inf_le_right) η.1 ⟨hxV ⟨η.1, hη⟩, hη⟩
      s).symm.trans ?_
    exact (congrArg _ (hs ⟨η.1, hη⟩)).trans (W.presheaf.germ_res_apply _ _ _ _)

end AlgebraicGeometry.Scheme
