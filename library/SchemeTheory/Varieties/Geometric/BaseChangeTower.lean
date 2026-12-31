/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometric/BaseChangeTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Topology.Irreducible

/-!
# Base change in two steps

For a morphism `X ⟶ S` and a composite `K ⟶ E ⟶ S`, the fibre products `(X ×_S E) ×_E K` and
`X ×_S K` are isomorphic, compatibly with the projections to `X` and to `K`.  An isomorphism of
schemes carries irreducible components to irreducible components.

## Main definitions

* `AlgebraicGeometry.baseChangeTowerIsoTo`: the isomorphism `(X ×_S E) ×_E K ≅ X ×_S K`.

## Main results

* `AlgebraicGeometry.baseChangeTowerIsoTo_hom_fst`
* `AlgebraicGeometry.baseChangeTowerIsoTo_hom_snd`
* `AlgebraicGeometry.image_mem_irreducibleComponents_of_iso`
* `AlgebraicGeometry.preimage_mem_irreducibleComponents_of_iso`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

section Iso

variable {X Y : Scheme.{u}}

/-- An isomorphism of schemes is surjective on points. -/
theorem surjective_hom_base_of_iso (e : X ≅ Y) : Function.Surjective e.hom.base :=
  e.hom.homeomorph.surjective

/-- An isomorphism of schemes carries irreducible components to irreducible components. -/
theorem image_mem_irreducibleComponents_of_iso (e : X ≅ Y) {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) : e.hom.base '' Z ∈ irreducibleComponents Y :=
  image_mem_irreducibleComponents_of_isPreirreducible_fiber e.hom e.hom.continuous
    e.hom.homeomorph.isOpenMap
    (fun _ ↦ (Set.subsingleton_singleton.preimage e.hom.homeomorph.injective).isPreirreducible)
    (surjective_hom_base_of_iso e) hZ

/-- The inverse image of an irreducible component under an isomorphism of schemes is an irreducible
component. -/
theorem preimage_mem_irreducibleComponents_of_iso (e : X ≅ Y) {Z : Set Y}
    (hZ : Z ∈ irreducibleComponents Y) : e.hom.base ⁻¹' Z ∈ irreducibleComponents X := by
  obtain ⟨y, hy⟩ := hZ.1.nonempty
  exact preimage_mem_irreducibleComponents hZ e.hom.isOpenEmbedding
    ⟨y, hy, e.hom.homeomorph.surjective y⟩

end Iso

section Tower

variable {X S E K : Scheme.{u}}

/-- The isomorphism `(X ×_S E) ×_E K ≅ X ×_S K` for a composite `K ⟶ E ⟶ S`. -/
noncomputable def baseChangeTowerIsoTo (f : X ⟶ S) (g : E ⟶ S) (h : K ⟶ E)
    (g' : K ⟶ S) (hcomp : g' = h ≫ g) :
    pullback (pullback.snd f g) h ≅ pullback f g' :=
  (pullbackLeftPullbackSndIso f g h).trans (pullback.congrHom rfl hcomp).symm

/-- The isomorphism `(X ×_S E) ×_E K ≅ X ×_S K` is compatible with the projections to `X`. -/
theorem baseChangeTowerIsoTo_hom_fst (f : X ⟶ S) (g : E ⟶ S) (h : K ⟶ E)
    (g' : K ⟶ S) (hcomp : g' = h ≫ g) :
    (baseChangeTowerIsoTo f g h g' hcomp).hom ≫ pullback.fst f g' =
      pullback.fst (pullback.snd f g) h ≫ pullback.fst f g := by
  subst hcomp
  simp [baseChangeTowerIsoTo]

/-- The isomorphism `(X ×_S E) ×_E K ≅ X ×_S K` is compatible with the projections to `K`. -/
theorem baseChangeTowerIsoTo_hom_snd (f : X ⟶ S) (g : E ⟶ S) (h : K ⟶ E)
    (g' : K ⟶ S) (hcomp : g' = h ≫ g) :
    (baseChangeTowerIsoTo f g h g' hcomp).hom ≫ pullback.snd f g' =
      pullback.snd (pullback.snd f g) h := by
  subst hcomp
  simp [baseChangeTowerIsoTo]

end Tower

end AlgebraicGeometry

end
