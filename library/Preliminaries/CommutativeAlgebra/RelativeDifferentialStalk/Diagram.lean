/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalk/Diagram.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.SheavesOfModules.Differentials.Stalk

/-!
# The sections over the open neighbourhoods of a point

Let `φ : O₁ ⟶ O₂` be a morphism of presheaves of commutative rings on `X` and `x : X`. The sections
of `φ` over the open neighbourhoods of `x` form a directed system of ring maps, whose colimit is the
map of stalks.

## Main definitions

In the namespace `DCAG.RelativeDifferentialStalk`:

* `nhdDiagram`, `trans`: the rings of sections and their restriction maps.
* `algebraNhd`: the `O₁(U)`-algebra `O₂(U)`.
* `stalkRingEquiv`: the isomorphism of the direct limit with the stalk.

## Main results

* `isCompatible`, `directedSystem`: the sections form a compatible directed system.
* `stalkRingEquiv_uinf`: the isomorphisms are compatible with `φ`.

## Implementation notes

The index set is the preorder `OrderDual (OpenNhds x)`, since Mathlib's direct limits need one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.RelativeDifferentialStalk

variable {X : TopCat.{u}}

/-- The diagram of sections of a presheaf of commutative rings over the open neighbourhoods of
`x`, indexed by the order dual of `OpenNhds x`. -/
abbrev nhdDiagram (O : X.Presheaf CommRingCat.{u}) (x : X) :
    OrderDual (TopologicalSpace.OpenNhds x) ⥤ CommRingCat.{u} :=
  (CategoryTheory.orderDualEquivalence (TopologicalSpace.OpenNhds x)).functor ⋙
    (TopologicalSpace.OpenNhds.inclusion x).op ⋙ O

/-- The open neighbourhood of `x` indexed by `i`. -/
abbrev nhdOpen {x : X} (i : OrderDual (TopologicalSpace.OpenNhds x)) : Opens X :=
  (OrderDual.ofDual i).1

/-- `x` lies in the open neighbourhood indexed by `i`. -/
theorem mem_nhdOpen {x : X} (i : OrderDual (TopologicalSpace.OpenNhds x)) :
    x ∈ nhdOpen i :=
  (OrderDual.ofDual i).2

/-- The sections of a presheaf of commutative rings over the open neighbourhood indexed by `i`. -/
abbrev nhdRing (O : X.Presheaf CommRingCat.{u}) {x : X}
    (i : OrderDual (TopologicalSpace.OpenNhds x)) : Type u :=
  ToType ((nhdDiagram O x).obj i)

/-- The restriction maps of the diagram of sections over the neighbourhoods of `x`, as ring
homomorphisms. -/
abbrev trans (O : X.Presheaf CommRingCat.{u}) {x : X}
    ⦃i j : OrderDual (TopologicalSpace.OpenNhds x)⦄ (h : i ≤ j) :
    nhdRing O i →+* nhdRing O j :=
  ((nhdDiagram O x).map (homOfLE h)).hom

/-- The transition maps of the system of sections of a presheaf of commutative rings over the
neighbourhoods of `x` form a directed system.  This is functoriality of the presheaf. -/
theorem directedSystem (O : X.Presheaf CommRingCat.{u}) (x : X) :
    DirectedSystem (fun i ↦ nhdRing O (x := x) i)
      (fun _ _ h ↦ (trans O h : nhdRing O _ → nhdRing O _)) where
  map_self {i} a := by
    simpa [trans] using
      congrArg (fun m : (nhdDiagram O x).obj i ⟶ (nhdDiagram O x).obj i ↦ m.hom a)
        ((nhdDiagram O x).map_id i)
  map_map {k j i} hij hjk a := by
    exact congrArg (fun m : (nhdDiagram O x).obj i ⟶ (nhdDiagram O x).obj k ↦ m.hom a)
      (((nhdDiagram O x).map_comp (homOfLE hij) (homOfLE hjk)).symm)

variable {O₁ O₂ : X.Presheaf CommRingCat.{u}} (φ : O₁ ⟶ O₂)

/-- The morphism `φ`, restricted to the diagram of neighbourhoods of `x`. -/
abbrev nhdNatTrans (x : X) : nhdDiagram O₁ x ⟶ nhdDiagram O₂ x :=
  CategoryTheory.Functor.whiskerLeft
    (CategoryTheory.orderDualEquivalence (TopologicalSpace.OpenNhds x)).functor
    (CategoryTheory.Functor.whiskerLeft (TopologicalSpace.OpenNhds.inclusion x).op φ)

/-- The algebra structure on the sections of `O₂` over a neighbourhood of `x` as an algebra over
the sections of `O₁`, induced by `φ`.  This is the instance carried by
`CommRingCat.KaehlerDifferential (φ.app _)`. -/
noncomputable abbrev algebraNhd (x : X) (i : OrderDual (TopologicalSpace.OpenNhds x)) :
    Algebra (nhdRing O₁ i) (nhdRing O₂ i) :=
  (φ.app (op (nhdOpen i))).hom.toAlgebra

/-- The sections of `φ` over the neighbourhoods of a point form a compatible system. -/
theorem isCompatible (x : X) :
    letI := algebraNhd φ x
    DCAG.KaehlerDifferential.Colimit.IsCompatible (R := fun i : OrderDual
      (TopologicalSpace.OpenNhds x) ↦
        nhdRing O₁ i)
      (S := fun i : OrderDual (TopologicalSpace.OpenNhds x) ↦ nhdRing O₂ i)
      (trans O₁) (trans O₂) := by
  intro i j h
  exact (CommRingCat.hom_ext_iff.mp ((nhdNatTrans φ x).naturality (homOfLE h)).symm)

/-! ### The colimit of the system is the stalk -/

section StalkRing

variable (O : X.Presheaf CommRingCat.{u}) (x : X)

/-- The colimit of the sections over the open neighbourhoods of `x` is the stalk at `x`. -/
noncomputable def stalkRingEquiv :
    DCAG.KaehlerDifferential.Colimit.Rinf (trans O (x := x)) ≃+* ToType (O.stalk x) :=
  (AlgebraicGeometry.SheafOfModules.presheafStalkRingDirectLimitIso O x).commRingCatIsoToRingEquiv

/-- The identification of the colimit with the stalk sends the image of a section over a
neighbourhood of `x` to its germ. -/
theorem stalkRingEquiv_of (i : OrderDual (TopologicalSpace.OpenNhds x))
    (z : nhdRing O i) :
    stalkRingEquiv O x (Ring.DirectLimit.of _ _ i z) = O.germ (nhdOpen i) x (mem_nhdOpen i) z :=
  AlgebraicGeometry.SheafOfModules.presheafStalkRingDirectLimitIso_apply_of O x i z

end StalkRing

/-- The isomorphisms `stalkRingEquiv` for `O₁` and `O₂` carry the map of the colimits to the map of
stalks. -/
theorem stalkRingEquiv_uinf (x : X) :
    letI := algebraNhd φ x
    ∀ r : DCAG.KaehlerDifferential.Colimit.Rinf (trans O₁ (x := x)),
      stalkRingEquiv O₂ x
          (DCAG.KaehlerDifferential.Colimit.uinf (trans O₁) (trans O₂) (isCompatible φ x) r) =
        ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ).hom
          (stalkRingEquiv O₁ x r) := by
  intro r
  let := algebraNhd φ x
  induction r using Ring.DirectLimit.induction_on with
  | ih i z =>
      rw [DCAG.KaehlerDifferential.Colimit.uinf_of (trans O₁) (trans O₂) (isCompatible φ x) i z,
        stalkRingEquiv_of, stalkRingEquiv_of]
      exact
        (TopCat.Presheaf.stalkFunctor_map_germ_apply (nhdOpen i) x (mem_nhdOpen i) φ z).symm

end DCAG.RelativeDifferentialStalk
