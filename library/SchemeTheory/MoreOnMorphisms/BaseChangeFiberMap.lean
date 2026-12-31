/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BaseChangeFiberMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber

/-!
# The morphism of fibres of a commutative square

A square `j ≫ f = fU ≫ i` and a point `t` give a morphism from the fibre of `fU` at `t` to that of
`f` at `i t`.

## Main definitions

* `AlgebraicGeometry.restrictedFiberMap`: the morphism of fibres of a commutative square.
* `AlgebraicGeometry.baseChangeFiberMap`: that of a pullback square.

## Main results

* `AlgebraicGeometry.restrictedFiberMap_fiberι`, `AlgebraicGeometry.baseChangeFiberMap_comp_fiberι`:
  it is compatible with the inclusions of the fibres.
* `AlgebraicGeometry.restrictedFiberMap_isOpenImmersion`: for open immersions `j` and `i` it is an
  open immersion.
* `AlgebraicGeometry.isIso_baseChangeFiberMap`: for a pullback square it is an isomorphism if `κ(g
  z) ⟶ κ(z)` is.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The morphism from the fibre of `fU` at `t` to the fibre of `f` at `i t` given by a square `j ≫ f
= fU ≫ i`. -/
def restrictedFiberMap {X S U V : Scheme.{u}} (f : X ⟶ S)
    (fU : U ⟶ V) (j : U ⟶ X) (i : V ⟶ S)
    (h : j ≫ f = fU ≫ i) (t : V) :
    fU.fiber t ⟶ f.fiber (i t) :=
  pullback.map fU (V.fromSpecResidueField t) f (S.fromSpecResidueField (i t)) j
    (Spec.map (i.residueFieldMap t)) i h.symm (by simp)

/-- The morphism of fibres is compatible with the inclusions of the fibres. -/
theorem restrictedFiberMap_fiberι {X S U V : Scheme.{u}} (f : X ⟶ S)
    (fU : U ⟶ V) (j : U ⟶ X) (i : V ⟶ S) (h : j ≫ f = fU ≫ i) (t : V) :
    restrictedFiberMap f fU j i h t ≫ f.fiberι (i t) = fU.fiberι t ≫ j := by
  dsimp only [restrictedFiberMap, Scheme.Hom.fiber, Scheme.Hom.fiberι, pullback.map]
  rw [pullback.lift_fst]

/-- If `j` and `i` are open immersions, so is the morphism of fibres. -/
theorem restrictedFiberMap_isOpenImmersion {X S U V : Scheme.{u}} (f : X ⟶ S)
    (fU : U ⟶ V) (j : U ⟶ X) [IsOpenImmersion j] (i : V ⟶ S) [IsOpenImmersion i]
    (h : j ≫ f = fU ≫ i) (t : V) :
    IsOpenImmersion (restrictedFiberMap f fU j i h t) := by
  change IsOpenImmersion (pullback.map fU (V.fromSpecResidueField t) f
    (S.fromSpecResidueField (i t)) j (Spec.map (i.residueFieldMap t)) i h.symm (by simp))
  infer_instance

/-- The morphism from the fibre at `z` of the base change of `f` along `g` to the fibre of `f` at `g
z`. -/
def baseChangeFiberMap {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (z : Y') :
    (pullback.snd f g).fiber z ⟶ f.fiber (g z) :=
  restrictedFiberMap f (pullback.snd f g) (pullback.fst f g) g pullback.condition z

/-- The morphism `baseChangeFiberMap` is compatible with the inclusions of the fibres. -/
@[reassoc]
theorem baseChangeFiberMap_comp_fiberι {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (z : Y') :
    baseChangeFiberMap f g z ≫ f.fiberι (g z) =
      (pullback.snd f g).fiberι z ≫ pullback.fst f g :=
  restrictedFiberMap_fiberι ..

/-- If `g` induces an isomorphism on the residue fields at `z`, then the fibre at `z` of the base
change of `f` is the fibre of `f` at `g z`. -/
instance isIso_baseChangeFiberMap {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y) (z : Y')
    [IsIso (g.residueFieldMap z)] : IsIso (baseChangeFiberMap f g z) :=
  (isPullback_fiberToSpecResidueField_of_isPullback
    (IsPullback.of_hasPullback f g) z).isIso_fst_of_isIso

end AlgebraicGeometry
