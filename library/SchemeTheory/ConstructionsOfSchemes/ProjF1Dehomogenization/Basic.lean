/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjF1Dehomogenization/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic

/-!
# Dehomogenization of an invertible degree-one quotient

The residue of the label `01O4 "represents_f1"` is a single bijection, and
`DCAG.AlgebraicGeometry.ProjF1Normalisation` reduced both of its directions to one
construction: a morphism into relative `Proj` out of an invertible degree-one quotient of the
graded algebra. `DCAG.AlgebraicGeometry.ProjF1DegreeOneChart` supplied the *target* half of
that construction — a ring homomorphism out of the graded ring of sections over an affine open
of the base, inverting one positive-degree homogeneous section, classifies a morphism into
relative `Proj` lying over that open. This file supplies the *source* half: the passage from a
quotient pair to such a ring homomorphism.

The passage is purely algebraic once the invertible sheaf has been trivialized. A pair
`(ℒ, ψ)` over `f : T ⟶ S` consists of maps `ψ n : 𝒜 n ⟶ f_* T(ℒ) n` which are multiplicative
and unital on homogeneous local sections. If the homogeneous sections of `T(ℒ)` over an open of
`T` are carried to a commutative ring `B` by an additive family that is itself multiplicative
and unital — `GradedSectionAlgebraHom` below, the *trivialization datum* — then composing with
`ψ` gives a multiplicative, unital additive family out of the homogeneous sections of `𝒜`, and
`DirectSum.toSemiring` turns it into a ring homomorphism out of the whole graded ring of
sections.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.GradedSectionAlgebraHom`: a multiplicative,
  unital additive family out of the homogeneous sections of a sheaf of graded algebras over one
  open of the site, into a commutative ring.

## Implementation notes

**Why the trivialization is a datum here and not a construction.** The tensor algebra of a sheaf
of modules is *stated* and nowhere *constructed* in this library — see the implementation notes
of `DCAG.AlgebraicGeometry.F3.ProjRepresentsF1.Basic` — so `F1Pair` carries it as the
hypothesis `TensorAlgebras`, and nothing is known about the multiplication of
`(TA T L).tensor` beyond the fields of `SheafOfModules.TensorExteriorSymmetricAlgebras`. Taking
the datum as input is what lets this file be about the pair's own multiplicativity and nothing
else.

One route to such a map is genuinely blocked, and it is worth naming because it is the obvious
one: the field `tensorPieceIso_mul_left` relates `tensor.mul` to tensor concatenation only when
the left factor has degree one, so a trivializing section of `ℒ` gives no multiplicative family
in all degrees by that road. This does not mean that no such map can be built, as
`SchemeTheory.ConstructionsOfSchemes.ProjF1Dehomogenization.Universal` shows: another field of the
same hypothesis is the universal property `tensor_isTensorAlgebra`, which maps the tensor algebra
to *every* sheaf of graded algebras carrying a degree-one generator, and a datum pulls back along
such a map. So a datum for any concrete graded algebra with a map out of `ℒ` into its degree-one
piece gives one here, with the multiplicativity coming from the descended homomorphism rather
than from the tensor powers.

**Degree casts are definitional.** The graded ring of sections is `ℕ`-indexed while the
homogeneous pieces and the maps `ψ` are `ℤ`-indexed, so every statement below crosses the cast
`((i + j : ℕ) : ℤ) = (i : ℤ) + (j : ℤ)`. That equation is `rfl` — `Int.add` on two `Int.ofNat`
arguments reduces to `Int.ofNat` of the sum — which is what lets `pairPieceHom_mul` be a
composite of `congrArg` and the pair's `map_mul` with no transport. The same fact is already
relied on by the `GradedMonoid.GMul` instance of
`DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra.sectionPieces`.

**No name is added to another file's namespace.** `pairPieceHom` and `dehomogenize` take the
pair as an explicit argument rather than being declared in the
`DCAG.AlgebraicGeometry.ProjRepresentsF1.F1Pair` namespace, following the convention of
`DCAG.AlgebraicGeometry.F3.ProjF1Normalisation.Basic`.

## What is not done here

No project tag is attached. The label `01O4 "represents_f1"` covers four assertions and the
fourth — the representation itself — needs, beyond this file, a trivialization datum for the
pair's tensor algebra, the glueing of the resulting local morphisms over a cover of the test
scheme, and the bijectivity of the assembled map on strict-equivalence classes.
`SchemeTheory.ConstructionsOfSchemes.ProjF1Dehomogenization.Universal` reduces the first of those to
a
concrete graded algebra on the test scheme carrying a degree-one map out of `ℒ`; naming such an
algebra is what remains of it.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ProjRepresentsF1
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.ProjF1Dehomogenization

universe w t a v u

/-! ### The trivialization datum -/

section Datum

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- **A trivialization datum for a sheaf of graded algebras at one open.** An additive map out
of the homogeneous sections of each degree over a fixed open of the site, into a commutative
ring, carrying the graded multiplication to the product and the algebra unit to `1`.

For the tensor algebra of an invertible sheaf this is the data of a trivializing section: over
an open where a section `t` of `ℒ` is a basis, `t ^ n` is a basis of `ℒ ^ ⊗ n`, and the
coefficient of a homogeneous section against it is such a family. -/
public structure GradedSectionAlgebraHom (G : SheafOfModules.GradedAlgebra.{t, a} R) (W : Cᵒᵖ)
    (B : Type w) [CommRing B] where
  /-- The coefficient map in each degree. -/
  toFun (n : ℤ) : (G.piece n).val.obj W →+ B
  /-- It carries the graded multiplication to the product of `B`. -/
  map_gmul (i j : ℤ) (x : (G.piece i).val.obj W) (y : (G.piece j).val.obj W) :
    toFun (i + j) ((G.mul i j).app W x y) = toFun i x * toFun j y
  /-- It carries the algebra unit to `1`. -/
  map_gone : toFun 0 (G.one.eval W) = 1

end Datum

end DCAG.AlgebraicGeometry.ProjF1Dehomogenization

end
