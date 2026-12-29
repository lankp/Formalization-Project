/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruples
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change of the relative Proj of an algebraic space

Let `S` be a scheme, let `g : X' ⟶ X` be a morphism of algebraic spaces over `S` and let `𝒜` be
a quasi-coherent graded `𝒪_X`-algebra.  Stacks 085C gives a canonical isomorphism
`r : Proj_{X'}(g^*𝒜) ⟶ X' ×_X Proj_X(𝒜)`, together with an isomorphism `θ` identifying the
twists of the two relative Projs.  The source proves the first assertion by exhibiting `r` on
the functor of quadruples of Tag 084A: writing `F` for that functor and `F'` for the one built
from `g^*𝒜` on `X'`, it constructs a bijection `F'(T) ⟶ X'(T) ×_{X(T)} F(T)` for every test
object `T`, sending a quadruple `(d, f' : T → X', ℒ, ψ)` for `F'` to the pair
`(f', (d, g ∘ f', ℒ, ψ))` and the pair `(f', (d, f, ℒ, ψ))` back to `(d, f', ℒ, ψ)`.

This file constructs that bijection.

## Main definitions

* `AlgebraicGeometry.Space.GradedAlgebraPoints.comap` is `g^*𝒜` as a restriction datum on `X'`:
  its value at a `T`-point `f'` of `X'` is the value of `𝒜`'s datum at `g ∘ f'`.
* `AlgebraicGeometry.Space.GradedAlgebraPoints.F.fibre` is the fibre of `F(T)` over a `T`-point
  of `X`, the union over `d ≥ 1` of the quadruples of degree `d` over that point.

## Main results

* `AlgebraicGeometry.Space.GradedAlgebraPoints.F.baseChangeEquiv` is **Stacks 085C**: the
  bijection `F'(T) ≃ X'(T) ×_{X(T)} F(T)`, for every test object `T`.
* `AlgebraicGeometry.Space.GradedAlgebraPoints.F.baseChangeEquiv_mk` and
  `GradedAlgebraPoints.F.baseChangeEquiv_symm_mk` compute the bijection and its inverse on
  quadruples: they are the two maps the source writes down.
* `AlgebraicGeometry.Space.GradedAlgebraPoints.F.baseChangeEquiv_fst` says the bijection is
  compatible with the two morphisms to `X'`, so it is a bijection over `X'`.

## Implementation notes

**The source's identification is an equality here.**  The step `(g ∘ f')^*𝒜^{(d)} =
(f')^*(g^*𝒜)^{(d)}` that makes the map of the source well defined holds definitionally: the
restriction of `𝒜` to the scheme points of `X` is a datum, as it is for Tag 084A, and the datum
attached to `g^*𝒜` is by definition the one of `𝒜` reindexed along composition with `g`.  So no
transport of a quadruple along an isomorphism of graded algebras is needed, and
`GradedAlgebraPoints.comap_algebra` is a `rfl`.  A later statement about `g^*𝒜` should take the
datum this way rather than reprove the identification as a comparison isomorphism.

**The fibre product is the fibre product of sets.**  `X'(T) ×_{X(T)} F(T)` is spelled as the
subtype of `X'(T) × F(T)` on which the morphism `F → X` of Tag 084A — which is
`GradedAlgebraPoints.F.point` — agrees with composition of the `X'`-point with `g`.  A `T`-point
of an algebraic space is a morphism `yoneda.obj T ⟶ X`, which is the library's spelling
throughout `Spaces/`, and for a sheaf `X` it is the same thing as an element of `X(T)`.

**The one cast.**  The two components of a point of `F(T)` are a `T`-point of `X` and a class of
quadruples over it, so the inverse map has to move a class of quadruples over `f` to one over
`g ∘ f'` along the equation `f = g ∘ f'` carried by a point of the fibre product.  That is
`GradedAlgebraPoints.F.mk_cast`, which says the transport changes nothing in `F(T)`.

## Not done here

* **The isomorphism `θ` of the twists is not stated.**  The source omits its proof, and the
  twists `⨁_{d ∈ ℤ} 𝒪_{Proj_X(𝒜)}(d)` of the relative Proj of an algebraic space — Tag 085A —
  are not constructed in this library.
* **The isomorphism is of the values of the functors, not of algebraic spaces.**  Tag 084A gives
  `F(T)` for each test object `T` and not the functor `F`, the pullback of a quadruple along a
  morphism of test objects being unavailable, so there is no functor to be an isomorphism of and
  no representing algebraic space to transport the bijection to.  What the source's proof
  constructs is exactly the family of bijections built here; deducing from it the isomorphism of
  algebraic spaces needs the representability of `F`, which is Tag 084B and is not proved here.

## References

* [Stacks Project, Tag 085C](https://stacks.math.columbia.edu/tag/085C)
* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

open CategoryTheory

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

namespace GradedAlgebraPoints

/-- **The fibre of `F(T)` over a `T`-point of `X`.** The union over `d ≥ 1` of the quadruples of
degree `d` over that point, modulo strict equivalence inside a degree and the equivalence of Tag
01NW across degrees.  A point of `F(T)` is a `T`-point of `X` together with a point of its
fibre. -/
def F.fibre (r : GradedAlgebraPoints B S hS X) (T : BigFppfOver B S hS)
    (f : yoneda.obj T ⟶ X) : Type (u + 1) :=
  Quot (UnionRel (f := 𝟙 ((BigFppfOver.toScheme B S hS).obj T)) (A := r.algebra T f))

/-- Moving a point of a fibre of `F(T)` along an equality of the `T`-points of `X` it lies over
changes nothing in `F(T)`. -/
theorem F.mk_cast (r : GradedAlgebraPoints B S hS X) (T : BigFppfOver B S hS)
    {f f' : yoneda.obj T ⟶ X} (h : f = f') (q : F.fibre r T f) :
    (⟨f', cast (congrArg (F.fibre r T) h) q⟩ : r.F T) = ⟨f, q⟩ := by
  cases h
  rfl

end GradedAlgebraPoints

end AlgebraicGeometry.Space

end
