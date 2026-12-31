/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FieldToResidue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The ground field in the stalks and residue fields

Let `X` be a scheme over a field `k` and `x` a point. The structure morphism makes the local ring
`𝒪_{X,x}` and the residue field `κ(x)` algebras over `k`.

## Main definitions

* `AlgebraicGeometry.fieldToStalk`: the ring homomorphism `k → 𝒪_{X,x}`.
* `AlgebraicGeometry.fieldToResidue`: the ring homomorphism `k → κ(x)`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The ring homomorphism from the ground field `k` to the local ring of a `k`-scheme at a point. -/
public def fieldToStalk {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) :
    CommRingCat.of k ⟶ X.presheaf.stalk x :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial

/-- The ring homomorphism from the ground field `k` to the residue field of a `k`-scheme at a
point. -/
public def fieldToResidue {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) : CommRingCat.of k ⟶ X.residueField x :=
  fieldToStalk f x ≫ X.residue x

end AlgebraicGeometry

end
