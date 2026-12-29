/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/EtaleCanonicalDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc

/-!
# The canonical descent datum and descent functor of an étale family

Let `X` be an algebraic space over a scheme `S` and let `(f i : Y i ⟶ X)` be a family of
algebraic spaces *étale* over `X`, for instance a Zariski covering.  The canonical descent datum
`(M|_{Y i}, can)` of Stacks 04W5 of a quasi-coherent `𝒪_X`-module `M`, and the functor it defines
from the quasi-coherent `𝒪_X`-modules of Stacks 03G9 to the descent data of Stacks 04W3, are
built here with no further input: the associativity coherence of the comparison of inverse
images of Stacks 03LU is `AlgebraicGeometry.Space.modulePullbackCompIsoAssoc`, and along an étale
morphism the inverse image of a quasi-coherent module is quasi-coherent by Stacks 03GA.
Consequently the faithfulness half of Stacks 04W6 holds for an étale covering of an algebraic
space with no hypothesis beyond the covering.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleCanonicalDescentDatum` is the canonical
  descent datum of a quasi-coherent module relative to a family of étale morphisms, and
  `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleCanonicalDescentFunctor` the functor it
  defines.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.IsEtaleEffective` says that a descent datum
  relative to a family of étale morphisms is isomorphic to the canonical descent datum of a
  quasi-coherent module on the target.

## Main results

* `faithful_etaleCanonicalDescentFunctor_of_isEtaleCovering` and
  `faithful_etaleCanonicalDescentFunctor_of_isZariskiCovering`, in the namespace
  `AlgebraicGeometry.Space.QuasiCoherentDescent`: **the canonical descent functor of an étale
  covering of an algebraic space is faithful**, the faithfulness half of Stacks 04W6.

## Implementation notes

Quasi-coherence of the component modules is the only place étaleness of the family enters; the
pairwise isomorphism and the cocycle condition are those of
`AlgebraicGeometry.Space.QuasiCoherentDescent.canonicalDescentDatum`, with the associativity
coherence of Stacks 03LU supplied.

Every morphism and every functor law is proved for a module together with a proof of its
quasi-coherence as separate arguments, and the family of component morphisms of
`AlgebraicGeometry.Space.QuasiCoherentDescent.etaleCanonicalDescentDatum_naturality` is a
parameter pinned by a hypothesis rather than written out, so that the statement is the
compatibility field of `AlgebraicGeometry.Space.QuasiCoherentDescent.DescentDatum.Hom` on the
nose; both arrangements keep the kernel from reducing through the descent datum.

The module universe is the universe of the structure rings, because
`AlgebraicGeometry.Space.modulePullback` exists only there.

## References

* [Stacks Project, Tag 04W5](https://stacks.math.columbia.edu/tag/04W5)
* [Stacks Project, Tag 04W3](https://stacks.math.columbia.edu/tag/04W3)
* [Stacks Project, Tag 04W6](https://stacks.math.columbia.edu/tag/04W6)
* [Stacks Project, Tag 03G9](https://stacks.math.columbia.edu/tag/03G9)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-! ### The canonical descent datum of an étale family -/

/-- The canonical descent datum `(M|_{Y i}, can)` of a quasi-coherent `𝒪_X`-module `M` relative
to a family `(f i : Y i ⟶ X)` of algebraic spaces étale over `X`: the inverse images `(f i)^*M`,
quasi-coherent by Stacks 03GA, with the canonical comparison of the two inverse images of `M` on
each pairwise fibre product. -/
def etaleCanonicalDescentDatum (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) : DescentDatum B S hS Yi f where
  F i := (modulePullback B S hS (f i)).obj M
  quasicoherent i :=
    isQuasicoherentOnSite_modulePullback_of_isEtale B S hS (f i) (hf i) M hM
  transition i j := canonicalComparison (pairFst B S hS Yi f i j) (pairSnd B S hS Yi f i j)
    (f i) (f j) (pair_condition B S hS Yi f i j) M
  cocycle i j k T vi vj vk vij vjk vik hij₀ hij₁ hjk₀ hjk₁ hik₀ hik₁ := by
    rw [transitionOn_canonicalComparison B S hS Yi f M
        i j vij vi vj hij₀ hij₁,
      transitionOn_canonicalComparison B S hS Yi f M
        j k vjk vj vk hjk₀ hjk₁,
      transitionOn_canonicalComparison B S hS Yi f M
        i k vik vi vk hik₀ hik₁]
    exact canonicalComparison_trans B S hS vi vj vk (f i) (f j) (f k) _ _ M

/-- The `i`-th component module of the canonical descent datum of an étale family is the inverse
image of `M` along `f i`. -/
@[simp]
theorem etaleCanonicalDescentDatum_F (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (i : I) :
    (etaleCanonicalDescentDatum B S hS Yi f hf M hM).F i =
      (modulePullback B S hS (f i)).obj M :=
  rfl

/-- The pairwise isomorphism of the canonical descent datum of an étale family is the canonical
comparison of the two inverse images of `M` to the pairwise fibre product. -/
@[simp]
theorem etaleCanonicalDescentDatum_transition (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : M.IsQuasicoherentOnSite) (i j : I) :
    (etaleCanonicalDescentDatum B S hS Yi f hf M hM).transition i j =
      canonicalComparison (pairFst B S hS Yi f i j) (pairSnd B S hS Yi f i j) (f i) (f j)
        (pair_condition B S hS Yi f i j) M :=
  rfl

/-! ### Effective descent data -/

/-- A descent datum for quasi-coherent modules relative to a family of algebraic spaces étale
over `X` is effective when it is isomorphic to the canonical descent datum of a quasi-coherent
`𝒪_X`-module. -/
def IsEtaleEffective (D : DescentDatum B S hS Yi f) : Prop :=
  ∃ (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsQuasicoherentOnSite),
    Nonempty (D ≅ etaleCanonicalDescentDatum B S hS Yi f hf M hM)

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
