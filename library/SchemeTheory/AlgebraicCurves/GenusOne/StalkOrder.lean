/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusOne/StalkOrder.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# The order of an element of the stalk of an invertible module at a discrete valuation point

Let `X` be a scheme, `M` an invertible `𝒪_X`-module and `x` a point at which the local ring
`𝒪_{X,x}` is a discrete valuation ring. The stalk `M_x` is free of rank one over `𝒪_{X,x}`, so
every element `z` of it is `r • g` for a generator `g`, and the valuation of `r` does not depend
on the generator. This file defines that number, the *order* of `z`, without choosing a
generator: it is the largest valuation of an element `r` of which `z` is a multiple.

## Main results

* `DCAG.StalkOrder.exists_generator`: `M_x` is free of rank one, with a generator.
* `DCAG.StalkOrder.exists_isUnit_lt_stalkOrd_sub`: two elements of the same finite order agree
  to first order up to a unit.

## Implementation notes

The generator is the germ of the basis section of a trivialization through `x`, which
`DCAG.SectionProduct.exists_trivialization_at` provides for any invertible module; that it is
a free generator is read off the trivialization.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.ModuleStalk

universe u

namespace DCAG.StalkOrder

variable {X : Scheme.{u}}

/-- **The stalk of an invertible module is free of rank one**: it has an element `g` of which every
element is a multiple, and only the zero multiple of `g` vanishes. -/
theorem exists_generator (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M] (x : X) :
    ∃ g : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x,
      (∀ z, ∃ r : X.presheaf.stalk x, z = r • g) ∧
        ∀ r : X.presheaf.stalk x, r • g = 0 → r = 0 := by
  obtain ⟨V, hxV, ⟨t⟩⟩ := DCAG.SectionProduct.exists_trivialization_at M x
  refine ⟨(M.presheaf.germ V x hxV).hom (DCAG.NonvanishingOpen.basis t),
    fun z => DCAG.SectionProduct.exists_smul_germ_basis t hxV z, fun r hr => ?_⟩
  obtain ⟨W, hxW, c, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
  have hxVW : x ∈ V ⊓ W := ⟨hxV, hxW⟩
  set c' : Γ(X, V ⊓ W) := X.presheaf.map (homOfLE inf_le_right).op c with hc'
  set b' : Γ(M, V ⊓ W) := M.presheaf.map (homOfLE inf_le_left).op
    (DCAG.NonvanishingOpen.basis t) with hb'
  have hgerm : (M.presheaf.germ (V ⊓ W) x hxVW).hom (c' • b') =
      (M.presheaf.germ (V ⊓ W) x hxVW).hom 0 := by
    rw [germ_smul, hc', hb', TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply,
      map_zero]
    exact hr
  obtain ⟨W', hxW', i₁, i₂, he⟩ :=
    TopCat.Presheaf.germ_eq M.presheaf x hxVW hxVW _ _ hgerm
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  have hzero : X.presheaf.map i₁.op c' = 0 := by
    have h1 := congrArg (DCAG.NonvanishingOpen.triv t (i₁ ≫ homOfLE inf_le_left)) he
    have h0 : DCAG.NonvanishingOpen.triv t (i₁ ≫ homOfLE inf_le_left)
        ((M.presheaf.map i₁.op) 0) = 0 := by
      rw [map_zero]
      exact map_zero (t.θ _ _)
    rw [h0] at h1
    rw [← h1, Scheme.Modules.map_smul, DCAG.NonvanishingOpen.triv_smul, hb',
      ← M.presheaf.map_comp_apply, ← op_comp, DCAG.NonvanishingOpen.triv_res_basis, mul_one]
  have : (X.presheaf.germ W x hxW).hom c =
      (X.presheaf.germ W' x hxW').hom (X.presheaf.map i₁.op c') := by
    rw [TopCat.Presheaf.germ_res_apply, hc', TopCat.Presheaf.germ_res_apply]
  rw [this, hzero, map_zero]

end DCAG.StalkOrder

end
