/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/Triangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs

@[expose] public section

/-!
# Tor-amplitude and distinguished triangles

Let `R` be a commutative ring and let `D(R)` denote the derived category of `R`-modules. This
file proves the three implications of Stacks Tag 0655: in a distinguished triangle `(K, L, M)`,
tor-amplitude of two of the three vertices in suitable ranges forces tor-amplitude of the third.

The Tag 0655 endpoints are stated for the Tor-amplitude predicate
`DCAG.TorAmplitude.HasTorAmplitude` of Stacks 0652, that is, relative to a derived tensor
bifunctor *certified* by the comparison maps with termwise ordinary tensor product together with
the universal property making each `- ⊗ᴸ M[0]` the total left derived functor of `- ⊗ M`, with
the ring and the module carriers in independent universes.

The file also keeps a weaker auxiliary layer: the same three implications relative to a *derived
tensoring datum* `DCAG.TorAmplitudeTriangle.DerivedTensoring`, which is a bare family of
triangulated endofunctors with no comparison to the tensor product. That layer is what downstream
files in this tree (`Preliminaries.MoreOnAlgebra.TorAmplitude.Composition`, `.Criteria`) are phrased
against; it does *not* state Tag 0655, because nothing in it ties the functors to the tensor
product.

## Main declarations

* `DCAG.TorAmplitudeTriangle.DerivedTensoring`: the datum of a triangulated endofunctor
  `- ⊗_R^L M : D(R) ⥤ D(R)` for every `R`-module `M`.
* `DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn`: tor-amplitude relative to such a datum.
* `DCAG.TorAmplitudeTriangle.hasTorAmplitudeIn_obj₃_of_obj₁_obj₂`,
  `DCAG.TorAmplitudeTriangle.hasTorAmplitudeIn_obj₂_of_obj₁_obj₃`,
  `DCAG.TorAmplitudeTriangle.hasTorAmplitudeIn_obj₁_of_obj₂_obj₃`: the uncertified-datum form of
  the three implications.
-/

/-
# Problem Description

This is Stacks Project Tag 0655 (lemma `lemma-cone-tor-amplitude`).

Let `R` be a (commutative) ring and let `D(R)` denote the derived category of
`R`-modules.

## Main Definition 1 (Tor-amplitude)

An object `K ∈ D(R)` has tor-amplitude in `[a, b]` if for every `R`-module `M`
we have `Hⁱ(K ⊗_R^L M) = 0` for all `i ∉ [a, b]` (i.e. for `i < a` or `b < i`),
where `⊗_R^L` is the derived tensor product, `M` is placed in degree `0`, and
`Hⁱ` is the `i`-th cohomology of `D(R)`.

## Main Definition 2 (Distinguished triangle)

A distinguished triangle in `D(R)` is a triangle
`K → L → M → K[1]` belonging to the class of distinguished triangles of the
triangulated category `D(R)`.

## Main Statements

Given a distinguished triangle `(K, L, M, f, g, h)` in `D(R)` and `a, b ∈ ℤ`:

1. If `K` has tor-amplitude in `[a+1, b+1]` and `L` has tor-amplitude in
   `[a, b]`, then `M` has tor-amplitude in `[a, b]`.
2. If `K` and `M` both have tor-amplitude in `[a, b]`, then `L` has
   tor-amplitude in `[a, b]`.
3. If `L` has tor-amplitude in `[a+1, b+1]` and `M` has tor-amplitude in
   `[a, b]`, then `K` has tor-amplitude in `[a+1, b+1]`.

## Notes and Conventions

- Cohomological (upper) indexing is used: `Hⁱ` is cohomology in degree `i` and
  `K[1]` satisfies `Hⁱ(K[1]) = Hⁱ⁺¹(K)`.

- The key proof input is that, for any `R`-module `M`, the functor `- ⊗_R^L M`
  is an exact (triangulated) endofunctor of `D(R)`, so it maps the given
  distinguished triangle to a distinguished triangle and hence gives a long
  exact cohomology sequence. Each claim follows by tracking vanishing along
  this long exact sequence.

- The statement holds for arbitrary integers `a, b`; no assumption `a ≤ b` is
  required (if `a > b`, tor-amplitude in `[a, b]` forces the object to be zero).

## Formalization remark

Mathlib provides the derived category `DerivedCategory (ModuleCat R)`, its
`ℤ`-indexed cohomology `DerivedCategory.homologyFunctor`, the pretriangulated
structure with distinguished triangles, the fact that each cohomology functor is
homological with the associated long exact sequence
(`DerivedCategory.HomologySequence.exact₁/₂/₃`), and that a triangulated functor
maps distinguished triangles to distinguished triangles
(`Functor.map_distinguished`).

Mathlib does *not* (currently) provide the derived tensor product
`- ⊗_R^L M : D(R) ⥤ D(R)` as a packaged functor. The *proof* of Tag 0655 uses
only that `- ⊗_R^L M` is a triangulated endofunctor of `D(R)` (which yields the
long exact cohomology sequence), and the `DCAG.TorAmplitudeTriangle.DerivedTensoring` layer below
isolates exactly that: a bare family of triangulated endofunctors
`derTensor M : D(R) ⥤ D(R)` indexed by `R`-modules `M`.

That layer is, however, *not* a statement of Tag 0655: nothing in it identifies
`derTensor M` with the derived tensor product, so it says nothing about
Tor amplitude. The Tag 0655 endpoints are therefore stated separately, for the
Tor-amplitude predicate `DCAG.TorAmplitude.HasTorAmplitude` of Stacks
0652, whose `comparison` and `isLeftDerived` arguments pin the bifunctor down as
*the* derived tensor product; the triangulated structure of each `- ⊗ᴸ M[0]` is
then an additional hypothesis, exactly as in the source statement.
-/

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits

universe u v w

namespace DCAG.TorAmplitudeTriangle

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The derived category `D(R)` of `R`-modules. -/
abbrev DerivedCat := DerivedCategory (ModuleCat.{u} R)

/-- A *derived tensoring datum* over `R`: for every `R`-module `M`, a triangulated
endofunctor `derTensor M : D(R) ⥤ D(R)` representing `- ⊗_R^L M`.  This is the data
needed to state tor-amplitude; the genuine derived tensor product `- ⊗_R^L M` is an
instance of such a datum. -/
structure DerivedTensoring where
  /-- The functor `- ⊗_R^L M : D(R) ⥤ D(R)`. -/
  derTensor : ModuleCat.{u} R → DerivedCat R ⥤ DerivedCat R
  /-- `- ⊗_R^L M` commutes with the shift. -/
  commShift : ∀ M, (derTensor M).CommShift ℤ
  /-- `- ⊗_R^L M` is a triangulated (exact) functor. -/
  isTriangulated : ∀ M, letI := commShift M; (derTensor M).IsTriangulated

attribute [instance] DerivedTensoring.commShift DerivedTensoring.isTriangulated

variable {R}

/-- **Tor-amplitude.** An object `K ∈ D(R)` *has tor-amplitude in `[a, b]`* (with
respect to a derived tensoring datum `D`) if for every `R`-module `M` and every
integer `i` with `i < a` or `b < i`, the cohomology `Hⁱ(K ⊗_R^L M)` vanishes. -/
def HasTorAmplitudeIn (D : DerivedTensoring R) (K : DerivedCat R) (a b : ℤ) : Prop :=
  ∀ (M : ModuleCat.{u} R) (i : ℤ), (i < a ∨ b < i) →
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj ((D.derTensor M).obj K))

/-! ## The propagation implications over an uncertified datum

These are the long-exact-sequence implications over an arbitrary family of triangulated
endofunctors. They are **not** the Tag 0655 endpoints: a `DerivedTensoring` datum carries no
comparison with ordinary tensor product and no total-left-derived universal property, so
`HasTorAmplitudeIn` against an arbitrary such datum is not Tor amplitude. The Tag 0655
endpoints are `DCAG.TorAmplitude.hasTorAmplitude_obj₃_of_obj₁_obj₂` and its two
companions at the end of this file; these lemmas are the shape their downstream consumers in
this tree (`.Composition`, `.Criteria`) use.
-/

/-- In a distinguished triangle `(K, L, M)`, if `K` and `M` both have tor-amplitude in `[a, b]`,
then `L` has tor-amplitude in `[a, b]`, relative to an arbitrary derived tensoring datum.

This is the uncertified-datum helper for part (2) of Tag 0655, not the tag endpoint: the datum
`D` is an arbitrary family of triangulated endofunctors, unrelated to the tensor product. The
endpoint is `DCAG.TorAmplitude.hasTorAmplitude_obj₂_of_obj₁_obj₃`. -/
theorem hasTorAmplitudeIn_obj₂_of_obj₁_obj₃
    (D : DerivedTensoring R) (T : Triangle (DerivedCat R)) (hT : T ∈ distTriang (DerivedCat R))
    (a b : ℤ)
    (hK : HasTorAmplitudeIn D T.obj₁ a b)
    (hM : HasTorAmplitudeIn D T.obj₃ a b) :
    HasTorAmplitudeIn D T.obj₂ a b := by
  intro M i hi
  -- long exact sequence: `Hⁱ(FK) → Hⁱ(FL) → Hⁱ(FM)`
  have hex := DerivedCategory.HomologySequence.exact₂ ((D.derTensor M).mapTriangle.obj T)
    ((D.derTensor M).map_distinguished T hT) i
  exact hex.isZero_of_both_zeros ((hK M i hi).eq_zero_of_src _)
    ((hM M i hi).eq_zero_of_tgt _)

/-- In a distinguished triangle `(K, L, M)`, if `L` has tor-amplitude in `[a+1, b+1]` and `M`
has tor-amplitude in `[a, b]`, then `K` has tor-amplitude in `[a+1, b+1]`, relative to an
arbitrary derived tensoring datum.

This is the uncertified-datum helper for part (3) of Tag 0655, not the tag endpoint: the datum
`D` is an arbitrary family of triangulated endofunctors, unrelated to the tensor product. The
endpoint is `DCAG.TorAmplitude.hasTorAmplitude_obj₁_of_obj₂_obj₃`. -/
theorem hasTorAmplitudeIn_obj₁_of_obj₂_obj₃
    (D : DerivedTensoring R) (T : Triangle (DerivedCat R)) (hT : T ∈ distTriang (DerivedCat R))
    (a b : ℤ)
    (hL : HasTorAmplitudeIn D T.obj₂ (a + 1) (b + 1))
    (hM : HasTorAmplitudeIn D T.obj₃ a b) :
    HasTorAmplitudeIn D T.obj₁ (a + 1) (b + 1) := by
  intro M i hi
  -- long exact sequence: `Hⁱ⁻¹(FM) → Hⁱ(FK) → Hⁱ(FL)`
  have hex := DerivedCategory.HomologySequence.exact₁ ((D.derTensor M).mapTriangle.obj T)
    ((D.derTensor M).map_distinguished T hT) (i - 1) i (by omega)
  exact hex.isZero_of_both_zeros ((hM M (i - 1) (by omega)).eq_zero_of_src _)
    ((hL M i hi).eq_zero_of_tgt _)

/-! ## The datum and the Tor-amplitude predicate at an independent module universe

`DerivedTensoring` above puts the module carriers in the universe of `R`, because
`DerivedCat R` is `DerivedCategory (ModuleCat.{u} R)`. Stacks 0652 leaves the two universes
independent, and a statement relating two rings that do *not* share a universe — Stacks 0H75, for
instance — needs both derived categories in one module universe above both rings. The datum and
the predicate are therefore repeated here with the module carriers in `ModuleCat.{max u v} R`, `v`
independent of `u`. At `v = u` they are the same notions as above.
-/

end DCAG.TorAmplitudeTriangle

namespace DCAG.TorAmplitude

attribute [local instance] HasDerivedCategory.standard

/-! ## Tag 0655

The endpoints, for the Tor amplitude of Stacks 0652: the derived tensor bifunctor comes with the
comparison maps `comparison` to termwise ordinary tensor product and with `isLeftDerived`, the
universal property making each `- ⊗ᴸ M[0]` the total left derived functor of `- ⊗ M`. Those two
arguments are what identify the bifunctor with the derived tensor product, so the vanishing
condition really is Tor amplitude and not a statement about an arbitrary functor. The remaining
two hypotheses `commShift` and `triangulated` say that each `- ⊗ᴸ M[0]` is a triangulated
endofunctor of `D(R)`; they are the exactness input of the source statement, and are the only
thing the proof uses beyond the vanishing hypotheses.

The ring `R` lives in `Type u` and the module carriers in `ModuleCat.{v} R` with `v` independent
of `u`, as in Stacks 0652.
-/

/-- Tor amplitude against a derived tensoring datum only depends on the isomorphism class of the
object of the derived category. -/
public lemma hasTorAmplitudeIn_of_iso {R : Type u} [CommRing R]
    (D : DCAG.TorAmplitudeTriangle.DerivedTensoring R)
    {X Y : DerivedCategory (ModuleCat.{u} R)} (e : X ≅ Y) {a b : ℤ}
    (h : DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn D X a b) :
      DCAG.TorAmplitudeTriangle.HasTorAmplitudeIn D Y a b := by
  intro M i hi
  exact (h M i hi).of_iso
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso ((D.derTensor M).mapIso e.symm))

end DCAG.TorAmplitude
