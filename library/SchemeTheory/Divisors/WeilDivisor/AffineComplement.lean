/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.Divisors.GenericFunctions.Sections
public import SchemeTheory.MorphismsOfSchemes.RegularCodimensionOne

/-!
# The complement of a dense affine open in a normal scheme

The complement of a dense affine open subscheme of a separated normal locally Noetherian integral
scheme has pure codimension one.

## Main results

* `AlgebraicGeometry.IsAffineOpen.exists_coheight_eq_one_specializes`.
* `AlgebraicGeometry.finite_setOf_coheight_eq_one_mem_notMem`.

## References

* [Stacks Project, Tag 0BCU](https://stacks.math.columbia.edu/tag/0BCU)

## Tags

affine open, complement, codimension, Hartogs
-/

public section

open CategoryTheory Order

universe u

namespace AlgebraicGeometry

/-- The generic point lies in every nonempty open subscheme. -/
private theorem genericPoint_mem_of_nonempty {X : Scheme.{u}} [IrreducibleSpace X] (U : X.Opens)
    [Nonempty U] : genericPoint X ∈ U :=
  (genericPoint_spec X).mem_open_set_iff U.isOpen |>.2 (by
    obtain ⟨⟨y, hy⟩⟩ := ‹Nonempty U›
    exact ⟨y, trivial, hy⟩)

/-- Only finitely many prime divisors of an affine open `V` lie outside a nonempty open `U`. -/
theorem finite_setOf_coheight_eq_one_mem_notMem {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (U : X.Opens) [Nonempty U] {V : X.Opens} (hV : IsAffineOpen V) :
    Set.Finite {p : X | coheight p = 1 ∧ p ∈ V ∧ p ∉ U} := by
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsAffine V := hV
  have : IsNoetherian (Scheme.Opens.toScheme V) := by
    have : IsLocallyNoetherian (Scheme.Opens.toScheme V) :=
      isLocallyNoetherian_of_isOpenImmersion (Scheme.Opens.ι V)
    have : CompactSpace (Scheme.Opens.toScheme V) := isCompact_iff_compactSpace.1 hV.isCompact
    exact ⟨⟩
  let K : TopologicalSpace.Closeds (Scheme.Opens.toScheme V) :=
    ⟨(Scheme.Opens.ι V) ⁻¹' (U : Set X)ᶜ,
      U.isOpen.isClosed_compl.preimage (Scheme.Opens.ι V).continuous⟩
  have hK : ∀ y ∈ K, 1 ≤ coheight y := fun y hy ↦ by
    rw [Order.one_le_iff_pos, pos_iff_ne_zero]
    intro h0
    rw [← Scheme.coheight_apply_of_isIso_stalkMap (Scheme.Opens.ι V) y,
      ← mem_genericPoints_iff_coheight_eq_zero, genericPoints_eq_singleton,
      Set.mem_singleton_iff] at h0
    exact hy (h0 ▸ genericPoint_mem_of_nonempty U)
  refine ((finite_setOf_coheight_eq_one_and_mem K hK).image (Scheme.Opens.ι V)).subset ?_
  rintro p ⟨hp, hpV, hpU⟩
  refine ⟨(⟨p, hpV⟩ : Scheme.Opens.toScheme V), ⟨?_, hpU⟩, rfl⟩
  exact (Scheme.coheight_apply_of_isIso_stalkMap (Scheme.Opens.ι V) _).symm.trans hp

/-- **Hartogs' theorem**: if `U` contains every point of codimension one of `W`, then restriction
of functions from `W` to `W ⊓ U` is bijective. -/
private theorem bijective_restrict_inf {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    [IsLocallyNoetherian X] {W U : X.Opens} (hηW : genericPoint X ∈ W)
    (hηU : genericPoint X ∈ U) (hdiv : ∀ p ∈ W, coheight p = 1 → p ∈ U) :
    Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op) := by
  have huniq (η : genericPoints X) : (η : X) = genericPoint X := by
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using η.2
  let η : genericPoints X := ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩
  have hgerm (O' : X.Opens) (hO' : genericPoint X ∈ O') :=
    germ_injective_of_isIntegral X (U := O') (genericPoint X) hO'
  have hres (t : Γ(X, W)) : X.presheaf.germ (W ⊓ U) (genericPoint X) ⟨hηW, hηU⟩
      (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op t) =
        X.presheaf.germ W (genericPoint X) hηW t :=
    X.presheaf.germ_res_apply _ _ _ _
  refine ⟨fun a b hab ↦ hgerm W hηW (by rw [← hres, ← hres, hab]), fun s ↦ ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : X.GenericFunctions, ∀ (ζ : genericPoints X) (hζ : ζ.1 ∈ W ⊓ U),
      X.presheaf.germ (W ⊓ U) ζ.1 hζ s = f ζ :=
    ⟨fun ζ ↦ X.presheaf.germ (W ⊓ U) ζ.1 (huniq ζ ▸ ⟨hηW, hηU⟩) s, fun _ _ ↦ rfl⟩
  have hord := (Scheme.exists_section_iff_forall_orderAt_nonneg (W ⊓ U) f).1 ⟨s, hf⟩
  obtain ⟨t, ht⟩ := (Scheme.exists_section_iff_forall_orderAt_nonneg W f).2
    fun p hpW hp ↦ hord p ⟨hpW, hdiv p hpW hp⟩ hp
  refine ⟨t, hgerm (W ⊓ U) ⟨hηW, hηU⟩ ?_⟩
  rw [hres]
  exact (ht η hηW).trans (hf η ⟨hηW, hηU⟩).symm

/-- An affine open `W` is contained in `U` if `W ⊓ U` is affine with the same functions. -/
private theorem le_of_bijective_restrict_inf {X : Scheme.{u}} {W U : X.Opens} (hW : IsAffineOpen W)
    (hWU : IsAffineOpen (W ⊓ U))
    (hbij : Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op)) :
    W ≤ U := fun x hx ↦ by
  let res := X.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op
  have : IsIso res := (ConcreteCategory.isIso_iff_bijective res).2 hbij
  have hx' : x ∈ Set.range hW.fromSpec := hW.range_fromSpec.ge hx
  obtain ⟨y, hy⟩ := hx'
  obtain ⟨z, hz⟩ := (inferInstance : Surjective (Spec.map res)).surj y
  have hmem : x ∈ Set.range hWU.fromSpec := by
    refine ⟨z, ?_⟩
    rw [← hW.map_fromSpec hWU (homOfLE (inf_le_left : W ⊓ U ≤ W)).op, Scheme.Hom.comp_apply]
    exact (congrArg hW.fromSpec hz).trans hy
  exact (hWU.range_fromSpec.le hmem).2

/-- **The complement of a dense affine open has pure codimension one**: every point outside it
is a specialization of a point of codimension one outside it. -/
theorem IsAffineOpen.exists_coheight_eq_one_specializes {X : Scheme.{u}} [IsIntegral X]
    [IsNormal X] [IsLocallyNoetherian X] [X.IsSeparated] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {x : X} (hx : x ∉ U) : ∃ p : X, p ⤳ x ∧ coheight p = 1 ∧ p ∉ U := by
  by_contra h
  push Not at h
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  -- the prime divisors of `V` outside `U`
  let S : Set X := {p | coheight p = 1 ∧ p ∈ V ∧ p ∉ U}
  have hS : S.Finite := finite_setOf_coheight_eq_one_mem_notMem U hV
  have hC : IsClosed (⋃ p ∈ S, closure {p}) := hS.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hxC : x ∉ ⋃ p ∈ S, closure {p} := fun hmem ↦ by
    obtain ⟨p, hp, hpx⟩ := Set.mem_iUnion₂.1 hmem
    exact hp.2.2 (h p (specializes_iff_mem_closure.2 hpx) hp.1)
  let O : X.Opens := ⟨(⋃ p ∈ S, closure {p})ᶜ, hC.isOpen_compl⟩
  obtain ⟨g, hgO, hxg⟩ := hV.exists_basicOpen_le (V := O) ⟨x, hxC⟩ hxV
  let W := X.basicOpen g
  have hW : IsAffineOpen W := hV.basicOpen g
  have hηW : genericPoint X ∈ W :=
    (genericPoint_spec X).mem_open_set_iff W.isOpen |>.2 ⟨x, trivial, hxg⟩
  have hdiv (p : X) (hpW : p ∈ W) (hp : coheight p = 1) : p ∈ U := by
    by_contra hpU
    exact hgO hpW (Set.mem_biUnion (show p ∈ S from ⟨hp, X.basicOpen_le g hpW, hpU⟩)
      (subset_closure rfl))
  -- by Hartogs' theorem the sections over `W ⊓ U` extend to `W`
  have hbij := bijective_restrict_inf hηW (genericPoint_mem_of_nonempty U) hdiv
  exact hx (le_of_bijective_restrict_inf hW (hW.inf hU) hbij hxg)

end AlgebraicGeometry
