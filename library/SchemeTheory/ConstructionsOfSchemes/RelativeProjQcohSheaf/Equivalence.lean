/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Quadruple

/-!
# Equivalence of quadruples of different degrees

Let `S` be a scheme and `𝒜` a graded `𝒪_S`-algebra (Situation 01NN). Section 01NS attaches to
each integer `d` the quadruples `(d, f : T → S, L, ψ)` over a test scheme `T` and the set
`F_d(T)` of their strict equivalence classes. To compare quadruples whose integers `d` and `d'`
differ one restricts both maps `ψ` to a common multiple `m = a d = a' d'` of the two degrees and
asks for an isomorphism `β : L^{⊗ a} ⟶ (L')^{⊗ a'}` carrying one restriction to the other. Tag
01NW is the assertion that this does not depend on the common multiple chosen: comparability at
the least common multiple, comparability at `d d'` — which is what *equivalence* of quadruples
means — and comparability at some positive common multiple all say the same thing.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.IsScaledPair`: the pairs of degrees
  `(p, q) = (n a, n a')` at which a comparison of two quadruples at `(a, a')` is defined.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.CompatibleAt`: **the comparison of
  two quadruples at a common multiple `m = a d = a' d'` of their degrees**, the isomorphism
  `β : L^{⊗ a} ⟶ (L')^{⊗ a'}` carrying `ψ|_{f^*𝒜^{(m)}}` to `ψ'|_{f^*𝒜^{(m)}}`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.Equivalent`: **equivalence of two
  quadruples of possibly different degrees**, the comparison at the common multiple `d d'`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.CompatibleAt.mul_left`: **a
  comparison at `(a, a')` restricts to a comparison at `(k a, k a')`**, that is, to any more
  divisible common multiple of the two degrees.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.epi_tensorHom`: **a tensor product of two
  surjections of sheaves of modules on a ringed space is surjective**, at the spelling of the
  monoidal structure of Tag 01CA that the multiplicativity of `ψ` is stated with.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.epi_app_of_pos`: **the components of
  `ψ` in positive degrees are surjective**, given that the degree-one component is. This is the
  step the source takes when it says that `ψ` and `ψ'`, being surjective in degrees `d` and
  `d'`, remain surjective in degree `m₀`.

## Implementation notes

The clause `f = f'` occurs in each of the three conditions of Tag 01NW, so the content of the
tag is the equivalence of the three comparison conditions for two quadruples over one and the
same morphism `f : T ⟶ S`; that is how the statements here are phrased, as is `StrictlyEquivalent`
of Section 01NS.

A comparison records, as Section 01NS does for strict equivalence, not the single isomorphism
`β : L^{⊗ a} ≅ (L')^{⊗ a'}` but the isomorphism of graded algebras

`⨁_{n ∈ ℤ} L^{⊗ n a} ⟶ ⨁_{n ∈ ℤ} (L')^{⊗ n a'}`

that `β` induces, which is the `β ∘ -` the source writes; `β` itself is its component in degree
`n = 1`. The two formulations carry the same information, because multiplication by the
degree-one piece generates the graded algebra, and the second is the one that does not need the
functoriality of the tensor powers in `L`.

That isomorphism of graded algebras is recorded as a family of isomorphisms
`L^{⊗ p} ≅ (L')^{⊗ q}` indexed by the pairs `(p, q)` lying on the line through `(a, a')`, rather
than by the integer `n` with `(p, q) = (n a, n a')`. Indexing by the pair makes the degrees of
the source and the target of each component free variables, so the multiplicativity condition
and the compatibility with `ψ` are stated with no transport of a tensor power along an equality
of exponents; and since the condition `IsScaledPair a a' p q` singling out the pairs is a
proposition, hence proof-irrelevant, a comparison at `(a, a')` *is* a comparison at `(k a, k a')`
on the nose, which is what makes `CompatibleAt.mul_left` hold with no bookkeeping at all. The
one transport that remains is on the algebra: the degree-`p` component of `ψ` has source
`f^*𝒜_{p d}` and the degree-`q` component of `ψ'` has source `f^*𝒜_{q d'}`, and `p d = q d'`
only propositionally.

**Why the statements about `SheafOfModules.GradedAlgebra.mulSheaf` are proved by explicit terms.**
Its source is `((DCAG.SheafOfModules.Tensor.sheafTensor 𝒪_T).obj _).obj _`, and the sheaf of
commutative rings there arrives as `T.toRingedSpace.sheaf`, whose type `TopCat.Sheaf CommRingCat T`
agrees with the expected `Sheaf (Opens.grothendieckTopology T) CommRingCat` only after
`TopCat.Sheaf` is unfolded. That does not happen at the `implicit` transparency level, so a goal
naming a `mulSheaf` is not type-correct there: `rw` refuses to build a motive over it and
instance search does not solve `Epi` or `Mono` of it even with the invertibility in the local
context. Elaboration of a term runs at default transparency and is unaffected, so
`epi_mulSheaf_laurent`, `mono_mulSheaf_laurent` and `mulSheaf_eqToHom_comp` pass the morphism
and its invertibility as arguments instead of calling `inferInstance` or `rw`.

## Not done here

The implication (3) implies (1) of Tag 01NW — the upgrade of a comparison at some common multiple
to a comparison at the least common multiple — is not proved here, but only because it needs the
*shape* of a comparison and not a further descent;
`SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.EquivalenceDescent` supplies that and
closes
the cycle.

What this file contributes to it is the descent itself. No amount of restriction along
`CompatibleAt.mul_left` reaches a less divisible pair: for `d = d' = 1` and `a = a' = 2` the pair
`(1, 1)` is not of the form `(2k, 2k)`. The descent that does reach it is
`exists_isCompAt_of_add`, and `hasCompAt_lcm_of_compatibleAt` runs it in every positive degree:
from a comparison at `(a, a')` with `a` positive one obtains, for every `n ≥ 1`, an isomorphism
`L^{⊗ n a₀} ≅ (L')^{⊗ n a₀'}` carrying `ψ_{n a₀}` to `ψ'_{n a₀'}`. That argument is formal — it
uses the surjectivity of `ψ` and `ψ'` in the positive degrees (`Twisting.epi_app_of_pos`), the
invertibility of the tensor powers, and the abelian structure, and it needs neither a local
trivialisation of `L` nor an open cover of the test scheme, so neither Tag 01NB nor the
correspondence between triples and quadruples of Tag 01NU is involved.

What remains between that and `CompatibleAt P Q a₀ a₀'`, and is done in the module named above,
is the components in the degrees `(n a₀, n a₀')` for `n ≤ 0`, where `ψ_{n a₀}` is no longer
surjective, together with the multiplicativity of the resulting family in an arbitrary pair of
degrees. So of the three conditions, this file carries (1) implies (2) and (2) implies (3), and
the implications producing a comparison at the least common multiple carry the tag there.

## References

* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NB](https://stacks.math.columbia.edu/tag/01NB)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

/-! ### Surjectivity of `ψ` in the positive degrees -/

/-- **A tensor product of two surjections of sheaves of modules on a ringed space is
surjective**, at the spelling of the monoidal structure of Tag 01CA that the multiplicativity of
a `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting` is stated with.

The mathematics is `DCAG.SheafOfModules.TensorPresentations.tensorSheafMapOnSite_epi`, the
exactness at the last term of the tensor product of two presentations; what this adds is the
identification of the tensor product of two morphisms in the monoidal structure with the
sheafified objectwise one, which is
`DCAG.SheafOfModules.Strict.tensorHom_eq_sheafifyMap`. The two epimorphism hypotheses are
supplied by hand across the two definitionally equal spellings of the sheaf of rings, as
instance search does not transport them. -/
theorem epi_tensorHom (Z : RingedSpace.{u, u})
    {M M' N N' : SheafOfModules.{u} (structureRingSheaf Z)}
    (φ : M ⟶ M') (χ : N ⟶ N') [Epi φ] [Epi χ] :
    Epi (φ ⊗ₘ χ) := by
  have comparison : (φ ⊗ₘ χ) =
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf).map φ).app N ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf).obj M').map χ :=
    (DCAG.SheafOfModules.Strict.tensorHom_eq_sheafifyMap Z.presheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf).property φ χ).trans
      (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map Z.sheaf φ χ).symm
  rw [comparison]
  exact DCAG.SheafOfModules.TensorPresentations.tensorSheafMapOnSite_epi Z.presheaf
    (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf).property φ χ
    (leftEpi := ‹Epi φ›) (rightEpi := ‹Epi χ›)

/-- The second factor of an epimorphic composite is an epimorphism, with the composite supplied
as an argument rather than as an instance. -/
private theorem epi_of_epi_comp {C : Type*} [Category C] {X Y Z : C} {u : X ⟶ Y} {v : Y ⟶ Z}
    (h : Epi (u ≫ v)) : Epi v := by
  have := h
  exact epi_of_epi u v

section Epi

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- **The homogeneous multiplication of the Laurent algebra is invertible**: it is the coherent
multiplication `L^{⊗ i} ⊗ L^{⊗ j} ≅ L^{⊗ (i + j)}` of Tag 01CU, which is an isomorphism. -/
theorem isIso_mulSheaf_laurent (i j : ℤ) :
    IsIso (SheafOfModules.GradedAlgebra.mulSheaf (laurent L) i j) := by
  rw [mulSheaf_laurent]
  exact (mulIso L i j).isIso_hom

/-- The homogeneous multiplication of the Laurent algebra is surjective, being invertible.

The invertibility is supplied to `CategoryTheory.IsIso.epi_of_iso` as an argument rather than
left to instance search; see the implementation notes for why search does not reach it. -/
theorem epi_mulSheaf_laurent (i j : ℤ) :
    Epi (SheafOfModules.GradedAlgebra.mulSheaf (laurent L) i j) :=
  @IsIso.epi_of_iso _ _ _ _ _ (isIso_mulSheaf_laurent i j)

/-- **The surjective degrees of `ψ` are closed under addition.** The multiplicativity of `ψ` in
bidegree `(i, j)` factors `ψ_i ⊗ ψ_j` followed by the multiplication of the Laurent algebra
through `ψ_{i + j}`; the left-hand side is surjective because a tensor product of surjections
is, and because the multiplication of the Laurent algebra is invertible, and the two factors
preceding `ψ_{i + j}` on the right-hand side may therefore be discarded. -/
theorem Twisting.epi_app_add (ψ : Twisting f A d L) {i j : ℤ}
    (hi : Epi (ψ.app i)) (hj : Epi (ψ.app j)) : Epi (ψ.app (i + j)) := by
  have htens : Epi (MonoidalCategoryStruct.tensorHom (ψ.app i) (ψ.app j)) := by
    have := hi
    have := hj
    exact epi_tensorHom T.toRingedSpace _ _
  have hlhs : Epi (MonoidalCategoryStruct.tensorHom (ψ.app i) (ψ.app j) ≫
      (laurent L).mulSheaf i j) := epi_comp' htens (epi_mulSheaf_laurent i j)
  rw [ψ.app_mul i j] at hlhs
  exact epi_of_epi_comp (epi_of_epi_comp hlhs)

/-- **The components of `ψ` in the positive degrees are surjective** as soon as the degree-one
component is: every positive integer is a sum of ones, and the surjective degrees are closed
under addition.

This is the step the source of Tag 01NW takes when it says that `ψ` and `ψ'`, being surjective
in degrees `d` and `d'`, remain surjective in degree `m₀`. -/
theorem Twisting.epi_app_of_pos (ψ : Twisting f A d L) (h1 : Epi (ψ.app 1)) {n : ℤ}
    (hn : 0 < n) : Epi (ψ.app n) := by
  have key : ∀ k : ℕ, Epi (ψ.app ((k : ℤ) + 1)) := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
        have hc : ((k + 1 : ℕ) : ℤ) + 1 = ((k : ℤ) + 1) + 1 := by push_cast; ring
        rw [hc]
        exact ψ.epi_app_add ih h1
  have hk : n = ((n - 1).toNat : ℤ) + 1 := by omega
  rw [hk]
  exact key _

end Epi

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d d' : ℤ}

/-- The pair of degrees `(p, q)` is a common multiple of the pair `(a, a')`: there is one
integer `n` with `p = n a` and `q = n a'`. These are the pairs of degrees at which a comparison
of two quadruples at `(a, a')` has a component, namely `L^{⊗ n a} ≅ (L')^{⊗ n a'}`. -/
def IsScaledPair (a a' p q : ℤ) : Prop := ∃ n : ℤ, p = n * a ∧ q = n * a'

namespace IsScaledPair

/-- The pair `(0, 0)` is a common multiple of every pair, with factor `n = 0`. -/
theorem zero (a a' : ℤ) : IsScaledPair a a' 0 0 := ⟨0, (zero_mul a).symm, (zero_mul a').symm⟩

/-- Common multiples of a pair are closed under addition. -/
theorem add {a a' p q p' q' : ℤ} (h : IsScaledPair a a' p q) (h' : IsScaledPair a a' p' q') :
    IsScaledPair a a' (p + p') (q + q') := by
  obtain ⟨n, hp, hq⟩ := h
  obtain ⟨n', hp', hq'⟩ := h'
  exact ⟨n + n', by rw [hp, hp']; ring, by rw [hq, hq']; ring⟩

/-- A common multiple of `(k a, k a')` is a common multiple of `(a, a')`. -/
theorem of_mul_left {a a' p q : ℤ} (k : ℤ) (h : IsScaledPair (k * a) (k * a') p q) :
    IsScaledPair a a' p q := by
  obtain ⟨n, hp, hq⟩ := h
  exact ⟨n * k, by rw [hp]; ring, by rw [hq]; ring⟩

/-- On a common multiple `(p, q)` of a pair `(a, a')` satisfying `a d = a' d'`, the degrees
`p d` and `q d'` of the algebra agree: both are `n` times the common multiple `a d` of `d` and
`d'`. -/
theorem degree_eq {a a' p q : ℤ} (h : IsScaledPair a a' p q) {d d' : ℤ}
    (hm : a * d = a' * d') : p * d = q * d' := by
  obtain ⟨n, hp, hq⟩ := h
  subst hp
  subst hq
  calc n * a * d = n * (a * d) := by ring
    _ = n * (a' * d') := by rw [hm]
    _ = n * a' * d' := by ring

end IsScaledPair

/-- **Stacks Project, Tag 01NW, the comparison of two quadruples at a common multiple of their
degrees.** Let `(d, f, L, ψ)` and `(d', f, L', ψ')` be quadruples over a test scheme `T` and let
`m = a d = a' d'` be a common multiple of their degrees. The two quadruples are *compatible at*
`(a, a')` when there is an isomorphism `β : L^{⊗ a} ⟶ (L')^{⊗ a'}` such that
`β ∘ ψ|_{f^*𝒜^{(m)}}` and `ψ'|_{f^*𝒜^{(m)}}` agree as homomorphisms of graded algebras
`f^*𝒜^{(m)} ⟶ ⨁_{n ∈ ℤ} (L')^{⊗ n a'}`.

The isomorphism is recorded through the map `β ∘ -` it induces on all the tensor powers
`L^{⊗ n a} ⟶ (L')^{⊗ n a'}`: a multiplicative, unit-preserving family, whose component in
degree `(a, a')` is `β` itself. -/
def CompatibleAt (P : Quadruple f A d) (Q : Quadruple f A d') (a a' : ℤ) : Prop :=
  ∃ hm : a * d = a' * d',
    ∃ γ : ∀ p q : ℤ, IsScaledPair a a' p q → ((laurent P.L).piece p ≅ (laurent Q.L).piece q),
      (∀ (p q p' q' : ℤ) (h : IsScaledPair a a' p q) (h' : IsScaledPair a a' p' q'),
          MonoidalCategoryStruct.tensorHom (γ p q h).hom (γ p' q' h').hom ≫
              (laurent Q.L).mulSheaf q q' =
            (laurent P.L).mulSheaf p p' ≫ (γ (p + p') (q + q') (h.add h')).hom) ∧
        SheafOfModules.GradedAlgebra.oneHom (laurent P.L) ≫
            (γ 0 0 (IsScaledPair.zero a a')).hom =
          SheafOfModules.GradedAlgebra.oneHom (laurent Q.L) ∧
          ∀ (p q : ℤ) (h : IsScaledPair a a' p q),
            P.twisting.app p ≫ (γ p q h).hom =
              (pullbackFunctor (ringedSpaceHom f)).map
                  (eqToHom (congrArg A.piece (h.degree_eq hm))) ≫
                Q.twisting.app q

/-- **Stacks Project, Section 01NS, equivalence of two quadruples of possibly different
degrees.** The quadruples `(d, f, L, ψ)` and `(d', f, L', ψ')` over a test scheme `T` are
*equivalent* when there is an isomorphism `β : L^{⊗ d'} ⟶ (L')^{⊗ d}` with
`β ∘ ψ|_{f^*𝒜^{(d d')}} = ψ'|_{f^*𝒜^{(d d')}}`, that is, when they are compatible at the
common multiple `d d'` of their degrees. -/
def Equivalent (P : Quadruple f A d) (Q : Quadruple f A d') : Prop :=
  CompatibleAt P Q d' d

variable {P : Quadruple f A d} {Q : Quadruple f A d'}

/-- **A comparison of two quadruples restricts to any more divisible common multiple of their
degrees**: a comparison at `(a, a')` is a comparison at `(k a, k a')`.

The components of the restricted comparison are the components of the given one: the degrees
`(p, q)` at which the restriction has a component are those of the form `(n k a, n k a')`, and
those are among the degrees `(n a, n a')`. -/
theorem CompatibleAt.mul_left {a a' : ℤ} (h : CompatibleAt P Q a a') (k : ℤ) :
    CompatibleAt P Q (k * a) (k * a') := by
  obtain ⟨hm, γ, hmul, hone, hψ⟩ := h
  refine ⟨?_, fun p q hpq => γ p q (hpq.of_mul_left k), fun p q p' q' h h' => hmul p q p' q' _ _,
    hone, fun p q h => hψ p q _⟩
  calc k * a * d = k * (a * d) := by ring
    _ = k * (a' * d') := by rw [hm]
    _ = k * a' * d' := by ring

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple

end
