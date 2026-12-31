/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import Preliminaries.Tags.Attribute
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Varieties.Defs.Basic

/-!
# Tori and toric varieties

A lattice `M` is a free abelian group of finite rank.  The split torus over a field `k` with
character lattice `M` is the spectrum of the group algebra $k[M]$, with the group structure for
which the elements of `M` are the characters.  A toric variety is a normal variety with an action
of a torus `T` and an equivariant open immersion of `T`.

A submonoid `S` of `M` gives the subalgebra $k[S]$ of $k[M]$.

## Main definitions

* `DCAG.Toric.splitTorus`: the split torus with character lattice `M`.
* `DCAG.Toric.IsSplitTorus`: a group scheme over `k` is a split torus.
* `DCAG.Toric.IsToricVariety`: an equivariant open immersion of a group scheme into a
  normal variety.
* `DCAG.Toric.IsStable`: an open subscheme is stable under an action.
* `DCAG.Toric.monoidSubalgebra`: the subalgebra $k[S]$ of $k[M]$ for a submonoid `S`.

## Implementation notes

The torus of a toric variety is dense because a variety is irreducible and a group scheme over a
field is not empty; density is therefore not a field of `IsToricVariety`.

## References

* [David A. Cox, John B. Little and Henry K. Schenck, *Toric varieties*, 1.2 and 3.1]

## Tags

torus, toric variety
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

section Torus

variable (k : Type u) [Field k]

/-- The split torus over `k` with character lattice `M`: the spectrum of the group algebra $k[M]$
as a scheme over `k`.  Its group structure is the one of the Hopf algebra $k[M]$. -/
noncomputable abbrev splitTorus (M : Type u) [AddCommGroup M] : Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))

/-- A group scheme over `k` is a split torus if it is isomorphic, as a group scheme, to the
spectrum of the group algebra of a free abelian group of finite rank. -/
class IsSplitTorus (T : Over (Spec (.of k))) [GrpObj T] : Prop where
  /-- The group scheme is the split torus of some lattice. -/
  exists_iso : ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module.Free ℤ M) (_ : Module.Finite ℤ M)
    (e : T ≅ splitTorus k M), IsMonHom e.hom

variable {k}

/-- An open subscheme `W` of a scheme `Z` with an action of `T` is stable if `t • z` lies in `W`
exactly when `z` does, for all points `(t, z)` of the product: the inverse images of `W` under the
action and under the projection are equal. -/
def IsStable (T : Over (Spec (.of k))) [GrpObj T] {Z : Over (Spec (.of k))} [ModObj T Z]
    (W : Z.left.Opens) : Prop :=
  (ModObj.smul (M := T) (X := Z)).left ⁻¹ᵁ W = (snd T Z).left ⁻¹ᵁ W

/-- A toric variety over `k`: a normal variety `Z` over `k` with an action of `T` and an open
immersion `i` of `T` into `Z` for which the action extends the translation of `T` on itself. -/
class IsToricVariety {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z] (i : T ⟶ Z) : Prop
    extends IsVariety k Z.hom, IsNormal Z.left, IsOpenImmersion i.left where
  /-- The open immersion is equivariant for the translation on the torus. -/
  mul_comp : μ[T] ≫ i = T ◁ i ≫ ModObj.smul (M := T) (X := Z)

end Torus

section MonoidSubalgebra

variable (k : Type*) [CommSemiring k] {M : Type*} [AddCommMonoid M]

/-- **Notation 5.4**, the monoid algebra of a dual cone: the subalgebra $k[S]$ of $k[M]$ spanned by
the elements of a submonoid `S` of `M`.

Source statement: "We write $k[\sigma^\vee \cap \operatorname{X}^\ast(T)]$ for the subalgebra of
$k[\operatorname{X}^\ast(T)]$ spanned by the characters $\chi^u$ with $u \in \sigma^\vee \cap
\operatorname{X}^\ast(T)$."

The submonoid is arbitrary; the printed one is `DCAG.Toric.dualMonoid`. -/
@[paper Lan26n "5.4" "the monoid algebra"]
noncomputable def monoidSubalgebra (S : AddSubmonoid M) : Subalgebra k (AddMonoidAlgebra k M) :=
  (AddMonoidAlgebra.mapDomainAlgHom k k S.subtype).range

end MonoidSubalgebra

end DCAG.Toric
