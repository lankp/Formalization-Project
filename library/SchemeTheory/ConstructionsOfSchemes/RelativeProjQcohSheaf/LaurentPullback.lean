/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Quadruple

/-!
# Pulling back the integral tensor powers of an invertible module

Let `k : T' ⟶ T` be a morphism of schemes and `L` an invertible `𝒪_T`-module. This file
constructs the comparison

`k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}`

for an **integral** exponent `n`, between the tensor powers of Tag 01CU, in the spelling the
Laurent algebra `⨁_{n ∈ ℤ} L^{⊗ n}` of Section 01NS is graded by.

## Why this is here

Section 01NS attaches to each `d ≥ 1` the functor `F_d` whose value on a test scheme `T` is the
set of strict equivalence classes of quadruples `(d, f : T → S, L, ψ)`, and Tag 01NU asserts
that for an affine base `F_d` is representable by the open `U_d ⊆ Proj Γ(S, 𝒜)`. Representability
is a statement about a *functor*, and making `F_d` one needs the pullback of a quadruple along a
morphism `k : T' ⟶ T` of test schemes, which in turn needs the components
`ψ_i : f^*𝒜_{id} ⟶ L^{⊗ i}` to be carried into `(k^*L)^{⊗ i}` — exactly the comparison above,
in **every** integral degree.

**`F_d` is a functor in this repository**: it is
`DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.UnionFunctor.Fd.functor`, with both functor
laws proved, built on `...RelativeProjQcohSheaf.UnionPullback.Fd.pullback`. Older notes in this
directory that call `F_d` a family of sets rather than a functor describe the state of the
import chain at the point where they stand, not the state of the repository; the ones that said
otherwise have been corrected. What that construction actually consumes is
`...RelativeProjQcohSheaf.TwistingPullback.laurentPullback` — a **second** construction of the
same comparison, as `DCAG.TensorPowerPullback.pullbackIntPowIso` — so `pieceIso` below and its
multiplicativity are at present a parallel development of it and have no consumer. Which of the
two survives is a question for a deduplication pass, not for a reader of this file.

## The construction, and why it is not an induction

The nonnegative half is the usual recursion: `L^{⊗ (n+1)} = L^{⊗ n} ⊗ L`, the pullback
distributes over the tensor product by Tag 01CD, and the comparison at `n` is applied in the
first factor. The negative half admits no such recursion — the negative tensor powers of Tag
01CU are iterates of a *chosen* quasi-inverse of right tensoring by `L`, which `k^*` has no
reason to commute with — and is instead obtained by **cancellation**: tensoring on the right by
`k^*L` is an equivalence, hence fully faithful, so an isomorphism between the two sides tensored
by `k^*L` is the image of a unique isomorphism between the two sides, and the two sides tensored
by `k^*L` are exactly the two sides of the comparison at `n + 1`.

## Multiplicativity, in every bidegree

The comparison is **compatible with the multiplication of the Laurent algebra in every integral
bidegree** (`pieceIso_mul`): for all `n m : ℤ` the square

    k^*(L^{⊗ n} ⊗ L^{⊗ m}) ──k^*μ──> k^*(L^{⊗ (n+m)})
            │                              │
       01CD, then the two comparisons        │ the comparison in degree n+m
            v                                v
    (k^*L)^{⊗ n} ⊗ (k^*L)^{⊗ m} ──μ──> (k^*L)^{⊗ (n+m)}

commutes, where `μ` is the coherent multiplication
`DCAG.SheafOfModules.TensorPower.coherentMulIso` of Tag 01CU. This is the input the pullback of
a quadruple needs beyond the degreewise comparison itself.

The multiplication of Tag 01CU is *chosen*, independently upstairs and downstairs, so nothing
about it is available except its five coherence laws; the square is therefore proved by
induction on the second exponent out of bidegree `(n, 0)`, where the law is the right unitor.
Upwards the step is the associativity law at `k = 1` together with the bidegree-`(n, 1)` case,
which is exactly what the successor law `pieceIso_succ` says once `coherentMulIso_one_right` has
identified multiplication by the first power with the successor comparison. Downwards — and this
is what reaches the negative exponents — the same equation is read backwards: the associativity
law determines the bidegree-`(n, m)` multiplication only after tensoring on the right by
`L^{⊗ 1}`, and tensoring by an invertible module is faithful, so the square in bidegree `(n, m)`
follows from the square in bidegree `(n, m + 1)`. The pullback-side inputs are the three
coherences of Tag 01CD proved in
`Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence` — compatibility with the
associator and the two unitors, and naturality in each variable.

One bridge is needed to put the two halves in the same vocabulary. The coherence laws of Tag
01CU are stated against the structural isomorphisms
`DCAG.SheafOfModules.Invertible.tensorProduct…` of the tensor product sheaf, while the
coherences of Tag 01CD are stated against the structural morphisms `α_`, `λ_`, `ρ_`, `⊗ₘ`, `◁`,
`▷` of the monoidal structure of Tag 01CA. The `bridge_…` lemmas below identify the two, by
`DCAG.SheafOfModules.tensorProductAssociator_eq_comparison` and its siblings; they are the
same morphisms, named twice.

The recursion is run **as data**, by structural recursion on `ℤ` through its two constructors,
and not through `Int.induction_on`. That is what makes `pieceIso_succ` and `pieceIso_pred`
available: a comparison extracted from a `Nonempty` by `Classical.choice` satisfies no equation
at all, and so can never be shown compatible with anything downstream. (The repository already
contains such a comparison for the other spelling of the tensor powers,
`AlgebraicGeometry.Scheme.Modules.pullbackTensorPowerIntIso` in
`library/SchemeTheory/Divisors/TwistedSheaf/PushforwardTwist.lean`, defined as
`(nonempty_pullbackTensorPowerIntIso f L n).some`; nothing can be proved about it, and nothing
below uses it.)

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.pullbackModule` — the
  pullback `k^*L`, which is again invertible.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.PieceCmp` — the type of a
  comparison in a single degree, `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.succStep` and `predStep` —
  the two steps, raising and lowering the degree by one.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.pieceIso` — **the comparison
  `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` for every integer `n`**, as data.
* `...LaurentPullback.mulIso`, `reindexIso`, `succIso`, `oneIsoL` — the coherent
  multiplication, the reindexing, the successor comparison and the identification `L^{⊗ 1} = L`
  of Tag 01CU, with their types ascribed at the spelling of a scheme. Without the ascription a
  term mixing `DCAG.RingedSpace.structureRingSheaf` with
  `DCAG.SheafOfModules.TensorSheafification.structureSheaf` is not type-correct at reducible
  transparency and no `rw` can operate on it.

## Main results

* `...LaurentPullback.succStep_predStep` and `predStep_succStep` — the two steps are mutually
  inverse. This is where the fully-faithfulness of right tensoring by `k^*L` is used.
* `...LaurentPullback.pieceIso_succ` — **the successor law, in every integral degree**: the
  comparison at `n + 1` is the comparison at `n` pushed up by `succStep`. Stated for all
  `n : ℤ`, not only for `n ≥ 0`, this is what pins the family down: together with
  `pieceIso_zero` it determines `pieceIso` uniquely, since `succStep` is invertible.
* `...LaurentPullback.pieceIso_reindex`, `pieceIso_reindex_inv`, `pieceIso_succIso`,
  `pieceIso_one` and `pieceIso_oneIso` — compatibility of the comparison with reindexing, with
  the successor comparison and with the identification `L^{⊗ 1} = L`, and its value in degree
  one.
* `...LaurentPullback.mulHom_laurent` and `mulSheaf_laurent` — the multiplication of the
  Laurent algebra as a morphism out of the tensor product sheaf, which is the spelling
  `...RelativeProjQcohSheaf.Twisting.app_mul` uses, **is** the coherent multiplication
  `coherentMulIso` of Tag 01CU, which is the spelling `pieceIso_mul` is stated for.
* `...LaurentPullback.monoidalStep` — the monoidal algebra of the inductive step, isolated in a
  bare monoidal category.
* `...LaurentPullback.bridge_leftUnitor`, `bridge_rightUnitor`, `bridge_associator`,
  `bridge_tensorIso` and `bridge_tensorRight` — the structural isomorphisms of the tensor
  product sheaf, against which Tag 01CU states its coherence laws, are the structural morphisms
  of the monoidal structure of Tag 01CA.

## Not done here

* **The pullback of a quadruple is not constructed here.** It is built in
  `SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadruplePullback`, against the other
  construction of the comparison; nothing below is used there.
  Multiplicativity, which was the missing input, is proved above, and so is the identification
  `mulSheaf_laurent` of `SheafOfModules.GradedAlgebra.mulSheaf (laurent L)` — the spelling of
  the multiplication that `...RelativeProjQcohSheaf.Twisting.app_mul` uses — with
  `coherentMulIso`. The composition comparison `(k ≫ f)^* ≅ k^* ∘ f^*` and its monoidality are
  available too, as `DCAG.PullbackTensorCoherence.pullbackCompIso` and
  `DCAG.PullbackTensorCoherence.isMonoidal_pullbackCompIso_hom`. What is left is the
  assembly: the pulled-back `Twisting`, the preservation of the surjectivity of its degree-one
  component, and — for the functoriality of `F_d` rather than for a single pullback — the
  compatibility of `pieceIso` with the composition of morphisms of test schemes and with the
  identity, each a further induction on the exponent of the same shape as `pieceIso_mul`. Those
  last two are now done, as `...RelativeProjQcohSheaf.LaurentComposition.pieceIso_comp` and
  `...RelativeProjQcohSheaf.LaurentIdentity.pieceIso_id`; the pulled-back `Twisting` is not.
* **Those last two laws have a prerequisite, and it is not the induction itself.** Neither can
  be *stated* without a degreewise comparison `M^{⊗ i} ≅ M'^{⊗ i}` induced by an isomorphism
  `M ≅ M'` of invertible modules: the two sides of each law carry merely isomorphic modules —
  `k'^*k^*L` against `(k' ≫ k)^*L` for composition, `(𝟙_T)^*L` against `L` for the identity —
  and a strict equivalence of quadruples of Section 01NS is an isomorphism of the invertible
  modules carrying one `ψ` to the other in **every** integral degree. That comparison, with its
  successor law and its multiplicativity, is
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr.congrIso` and
  `...LaurentCongr.congrIso_mul`; `DCAG.SheafOfModules.TensorPower.tensorPowerCongr` cannot
  serve, for the reason that module's docstring records.
* Consequently **Tag 01NU is not proved in this file**: neither the representability of `F_d` by
  `U_d` over an affine base, nor the identification of `F_d` with the functor of triples of
  Section 01N4 that the source's proof goes through. Both are proved elsewhere in this
  directory — the identification by `...RelativeProjQcohSheaf.veroneseSections` together with
  `...AffineTripleSections.fdOfHom` and the two round trips
  `...RelativeProjQcohSheaf.Quadruple.classifyingHomOfClass_fdOfHom` and
  `...RelativeProjQcohSheaf.Quadruple.fdOfHom_classifyingHomOfClass`, assembled as
  `...RelativeProjQcohSheaf.Quadruple.fdEquiv`, and the representability as
  `...RelativeProjQcohSheaf.Fd.representableByDegreeOpen` of
  `library/SchemeTheory/ConstructionsOfSchemes/RelativeProjQcohSheaf/AffineFdRepresentable.lean`.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Section 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe v u w

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

/-! ### The structural isomorphisms of the tensor product sheaf are the monoidal ones -/

section Bridge

open DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalCategory

/-- The left unit constraint of the tensor product sheaf, against which Tag 01CU states its
unit law, is the left unitor of the monoidal structure of Tag 01CA. -/
theorem bridge_leftUnitor (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductLeftUnitor O hO M).hom = (λ_ M).hom := by
  rw [tensorProductLeftUnitor_eq_comparison]
  exact Strict.leftUnitor_hom_aux O hO M

/-- The right unit constraint of the tensor product sheaf is the right unitor of the monoidal
structure of Tag 01CA. -/
theorem bridge_rightUnitor (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductRightUnitor O hO M).hom = (ρ_ M).hom := by
  rw [tensorProductRightUnitor_eq_comparison]
  exact Strict.rightUnitor_hom_aux O hO M

/-- The associativity constraint of the tensor product sheaf is the associator of the monoidal
structure of Tag 01CA. -/
theorem bridge_associator
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductAssociator O hO M N P).hom = (α_ M N P).hom :=
  tensorProductAssociator_eq_comparison O hO M N P

/-- The tensor product sheaf of two isomorphisms is their monoidal tensor product. -/
theorem bridge_tensorIso
    {M M' N N' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)}
    (a : M ≅ M') (b : N ≅ N') :
    (Invertible.tensorProductIso O hO a b).hom = a.hom ⊗ₘ b.hom :=
  sheafifyTensorHom_eq_comparison O hO a.hom b.hom

/-- `bridge_tensorIso` with the first factor an identity: a left whiskering. -/
theorem bridge_tensorIso_left
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    {N N' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (b : N ≅ N') :
    (Invertible.tensorProductIso O hO (Iso.refl M) b).hom = M ◁ b.hom :=
  (bridge_tensorIso O hO (Iso.refl M) b).trans (MonoidalCategory.id_tensorHom M b.hom)

/-- `bridge_tensorIso` with the second factor an identity: a right whiskering. -/
theorem bridge_tensorIso_right
    {M M' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (a : M ≅ M')
    (N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductIso O hO a (Iso.refl N)).hom = a.hom ▷ N :=
  (bridge_tensorIso O hO a (Iso.refl N)).trans (MonoidalCategory.tensorHom_id a.hom N)

/-- Tensoring on the right by `X`, the functor the integral tensor powers of Tag 01CU are
iterates of, acts on morphisms as right whiskering by `X`. -/
theorem bridge_tensorRight
    {M N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (g : M ⟶ N)
    (X : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).flip.obj
          (X))).map g = g ▷ X :=
  sheafifyWhiskerRight_eq_comparison O hO g X

end Bridge

/-! ### A step of pure monoidal algebra -/

section MonoidalStep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The monoidal algebra behind the inductive step of the multiplicativity square.** Given the
associativity law in the target, a degreewise family compatible with the multiplication in
bidegrees `(n, m)` and `(m, 1)` is compatible in bidegree `(n, m + 1)`. Stated in a bare
monoidal category, where the two factorizations of a tensor product of morphisms into
whiskerings, the exchange law and the naturality of the associator are the only inputs. -/
theorem monoidalStep {A B D A' B' D' M N R S : C}
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D')
    (p : B' ⊗ D' ⟶ M) (q : A' ⊗ B' ⟶ N) (s : A' ⊗ M ⟶ R) (t : N ⊗ D' ⟶ S) (u : S ⟶ R)
    (h : ((α_ A' B' D').hom ≫ (A' ◁ p)) ≫ s = ((q ▷ D') ≫ t) ≫ u) :
    (α_ A B D).hom ≫ (A ◁ ((b ⊗ₘ d) ≫ p)) ≫ (a ▷ M) ≫ s =
      ((a ⊗ₘ b) ▷ D) ≫ (q ▷ D) ≫ (N ◁ d) ≫ t ≫ u := by
  have h' : (q ▷ D') ≫ t ≫ u = (α_ A' B' D').hom ≫ (A' ◁ p) ≫ s := by
    simp only [← Category.assoc]
    exact h.symm
  have hL : (α_ A B D).hom ≫ (A ◁ ((b ⊗ₘ d) ≫ p)) ≫ (a ▷ M) ≫ s =
      (α_ A B D).hom ≫ (a ⊗ₘ (b ⊗ₘ d)) ≫ (A' ◁ p) ≫ s := by
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc a p, ← reassoc_of% (tensorHom_def' a (b ⊗ₘ d))]
  have hR : ((a ⊗ₘ b) ▷ D) ≫ (q ▷ D) ≫ (N ◁ d) ≫ t ≫ u =
      ((a ⊗ₘ b) ⊗ₘ d) ≫ (q ▷ D') ≫ t ≫ u := by
    rw [← whisker_exchange_assoc q d, ← reassoc_of% (tensorHom_def (a ⊗ₘ b) d)]
  rw [hL, hR, h', reassoc_of% (MonoidalCategory.associator_naturality a b d)]

end MonoidalStep

/-! ### The right-tensor functor at the spelling of a scheme -/

section SchemeBridge

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {X : Scheme.{u}}

/-- `bridge_tensorRight`, ascribed at the spelling of a scheme. -/
theorem tensorRight_map {M N : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)}
    (g : M ⟶ N) (Z : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj Z).map g = g ▷ Z :=
  bridge_tensorRight _ _ g Z

/-- `bridge_tensorRight` for an isomorphism, ascribed at the spelling of a scheme. -/
theorem tensorRight_mapIso {M N : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)}
    (e : M ≅ N) (Z : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj Z).mapIso e).hom =
      e.hom ▷ Z :=
  bridge_tensorRight _ _ e.hom Z

end SchemeBridge

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory
attribute [local instance] DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor
attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

variable {T' T : Scheme.{u}} (k : T' ⟶ T)
  (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- Tensoring on the right by an invertible module is an equivalence, at the spelling the
integral tensor powers of Tag 01CU are indexed by. This is
`DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor`, restated so that instance
search reaches it from the invertibility hypothesis carried by the variables above. -/
instance isEquivalenceTensorRight :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩).flip.obj L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor _ _ _

/-- **The pullback `k^*L` of an invertible `𝒪_T`-module**, which is again invertible by Tag
0B8L (`DCAG.PullbackMonoidalSheaf.isInvertible_pullbackFunctor_obj`). -/
abbrev pullbackModule : SheafOfModules.{u} (structureRingSheaf T'.toRingedSpace) :=
  (pullbackFunctor (ringedSpaceHom k)).obj L

/-- **A comparison in a single degree**: an isomorphism `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` between
the degree-`n` pieces of the pullback of the Laurent algebra of `L` and of the Laurent algebra
of `k^*L`. -/
abbrev PieceCmp (n : ℤ) : Type u :=
  (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n) ≅
    (laurent (pullbackModule k L)).piece n

/-- The pullback distributes over the extra tensor factor: `k^*(L^{⊗ n} ⊗ L) ≅ k^*(L^{⊗ n}) ⊗
k^*L`. This is the comparison of Tag 01CD, which is an isomorphism. -/
abbrev splitIso (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n ⊗ L) ≅
      (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n) ⊗ pullbackModule k L :=
  asIso (pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L)

/-- **Splitting off the top factor upstairs**: `k^*(L^{⊗ (n+1)}) ≅ k^*(L^{⊗ n}) ⊗ k^*L`, the
successor comparison of Tag 01CU followed by the comparison of Tag 01CD. The target is written
as the image of `k^*(L^{⊗ n})` under right tensoring by `k^*L`, which is the shape the
cancellation of `predStep` consumes. -/
def climbIso (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece (n + 1)) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
        (pullbackModule k L)).obj
          ((pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n)) :=
  (pullbackFunctor (ringedSpaceHom k)).mapIso
      (tensorPowerSuccIso T.toRingedSpace.presheaf (isSheafStruct T) L n).symm ≪≫
    splitIso k L n

/-- **Raising the degree by one.** Split the extra factor off by `climbIso`, apply the
comparison at `n` in the first factor, and reassemble by the successor comparison downstairs.
Nothing here uses the sign of `n`. -/
def succStep (n : ℤ) (φ : PieceCmp k L n) : PieceCmp k L (n + 1) :=
  climbIso k L n ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
      (pullbackModule k L)).mapIso φ ≪≫
    tensorPowerSuccIso T'.toRingedSpace.presheaf (isSheafStruct T') (pullbackModule k L) n

/-- **Lowering the degree by one.** There is no recursion available: the negative tensor powers
of Tag 01CU are iterates of a chosen quasi-inverse of right tensoring by `L`, and the pullback
has no reason to commute with that choice. The step is taken by cancellation instead. Tensoring
on the right by `k^*L` is an equivalence, hence fully faithful, and the two sides of the
comparison at `n` tensored by `k^*L` are, by Tags 01CD and 01CU, the two sides of the comparison
at `n + 1`; so the comparison at `n` is the unique preimage. -/
def predStep (n : ℤ) (ψ : PieceCmp k L (n + 1)) : PieceCmp k L n :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
      (pullbackModule k L)).preimageIso
    ((climbIso k L n).symm ≪≫ ψ ≪≫
      (tensorPowerSuccIso T'.toRingedSpace.presheaf (isSheafStruct T')
        (pullbackModule k L) n).symm)

/-- Tensoring the lowering step by `k^*L` undoes the cancellation it was defined by: this is
`CategoryTheory.Functor.map_preimage` for the fully faithful functor `- ⊗ k^*L`. -/
theorem mapIso_predStep (n : ℤ) (ψ : PieceCmp k L (n + 1)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
        (pullbackModule k L)).mapIso (predStep k L n ψ) =
      (climbIso k L n).symm ≪≫ ψ ≪≫
        (tensorPowerSuccIso T'.toRingedSpace.presheaf (isSheafStruct T')
          (pullbackModule k L) n).symm :=
  Iso.ext (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
    (pullbackModule k L)).map_preimage _)

/-- Conjugating by two isomorphisms and undoing the conjugation. Stated in a bare category, so
that the proof never has to look at the two interchangeable spellings of the category of sheaves
of modules. -/
theorem iso_conj_left {C : Type*} [Category C] {A B D E : C}
    (a : A ≅ B) (b : E ≅ D) (g : A ≅ D) : a ≪≫ (a.symm ≪≫ g ≪≫ b.symm) ≪≫ b = g := by
  ext; simp

/-- Lowering and then raising the degree is the identity. -/
@[simp] theorem succStep_predStep (n : ℤ) (ψ : PieceCmp k L (n + 1)) :
    succStep k L n (predStep k L n ψ) = ψ := by
  simp only [succStep, mapIso_predStep]
  exact iso_conj_left _ _ _

/-- **The comparison in degree `0`**: both sides are the structure sheaf, and the comparison is
the unit comparison `k^*𝒪_T ≅ 𝒪_{T'}` of Tag 01CD. -/
def zeroCmp : PieceCmp k L 0 :=
  letI e : (pullbackFunctor (ringedSpaceHom k)).obj
        (𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))) ≅
      𝟙_ (SheafOfModules.{u} (structureRingSheaf T'.toRingedSpace)) :=
    asIso (pullbackUnitComparison (ringedSpaceHom k))
  e

/-- The comparison in the nonnegative degrees, by recursion. -/
def pieceIsoNat : (j : ℕ) → PieceCmp k L (j : ℤ)
  | 0 => zeroCmp k L
  | j + 1 => succStep k L (j : ℤ) (pieceIsoNat j)

/-- The comparison in the negative degrees, by recursion downwards from degree `0`. -/
def pieceIsoNeg : (j : ℕ) → PieceCmp k L (Int.negSucc j)
  | 0 => predStep k L (Int.negSucc 0) (zeroCmp k L)
  | j + 1 => predStep k L (Int.negSucc (j + 1)) (pieceIsoNeg j)

/-- **The comparison `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` of the integral tensor powers of Tag 01CU**,
for every integer `n`, in the spelling the Laurent algebra of Section 01NS is graded by.

This is the input the pullback of a quadruple along a morphism `T' ⟶ T` of test schemes needs.
It is **not** enough on its own: the pullback of a quadruple also needs the comparison to be
compatible with the multiplication of the Laurent algebra, which is `pieceIso_mul` below, in
every integral bidegree. See the module docstring. -/
def pieceIso : (n : ℤ) → PieceCmp k L n
  | Int.ofNat j => pieceIsoNat k L j
  | Int.negSucc j => pieceIsoNeg k L j

/-- In a nonnegative degree `j`, `pieceIso` is `pieceIsoNat`. -/
@[simp] theorem pieceIso_ofNat (j : ℕ) : pieceIso k L (j : ℤ) = pieceIsoNat k L j := rfl

/-- In a negative degree `-(j + 1)`, `pieceIso` is `pieceIsoNeg`. -/
@[simp] theorem pieceIso_negSucc (j : ℕ) :
    pieceIso k L (Int.negSucc j) = pieceIsoNeg k L j := rfl

/-- **The successor law, in every integral degree.** The comparison at `n + 1` is the comparison
at `n` pushed up by `succStep`. Together with `pieceIso_zero` this determines the whole family,
because `succStep` is invertible (`succStep_predStep`, `predStep_succStep`); it is the equation
that a comparison chosen from an existence statement cannot have. -/
theorem pieceIso_succ (n : ℤ) : pieceIso k L (n + 1) = succStep k L n (pieceIso k L n) := by
  match n with
  | Int.ofNat j => rfl
  | Int.negSucc 0 => exact (succStep_predStep k L (Int.negSucc 0) (zeroCmp k L)).symm
  | Int.negSucc (j + 1) =>
      exact (succStep_predStep k L (Int.negSucc (j + 1)) (pieceIsoNeg k L j)).symm

/-! ### The coherence laws of the Laurent multiplication, ascribed -/

section Ascribed

/-- **The coherent multiplication `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}` of Tag 01CU**, with its
type ascribed at the spelling of a scheme and with the tensor product spelled by the monoidal
product of Tag 01CA. -/
abbrev mulIso (n m : ℤ) :
    (laurent L).piece n ⊗ (laurent L).piece m ≅ (laurent L).piece (n + m) :=
  coherentMulIso T.toRingedSpace.presheaf (isSheafStruct T) L n m

/-- Reindexing a tensor power along an equality of exponents, ascribed. -/
abbrev reindexIso {n m : ℤ} (h : n = m) : (laurent L).piece n ≅ (laurent L).piece m :=
  tensorPowerReindex T.toRingedSpace.presheaf (isSheafStruct T) L h

/-- The successor comparison `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}` of Tag 01CU, ascribed. -/
abbrev succIso (n : ℤ) : (laurent L).piece n ⊗ L ≅ (laurent L).piece (n + 1) :=
  tensorPowerSuccIso T.toRingedSpace.presheaf (isSheafStruct T) L n

/-- The identification `L^{⊗ 1} = L` of Tag 01CU, ascribed. -/
abbrev oneIsoL : (laurent L).piece 1 ≅ L :=
  tensorPowerOneIso T.toRingedSpace.presheaf (isSheafStruct T) L

/-- The identification `L^{⊗ 1} = L` is the left unitor of Tag 01CA. -/
theorem oneIsoL_eq_leftUnitor : (oneIsoL L).hom = (λ_ L).hom :=
  bridge_leftUnitor _ _ L

/-- The right unitor of Tag 01CA, with its unit factor ascribed as the degree-zero piece of the
Laurent algebra, which is the shape the unit law of Tag 01CU is stated at. -/
abbrev rightUnitorZero (A : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)) :
    A ⊗ (laurent L).piece 0 ≅ A :=
  ρ_ A

/-- **The unit law of Tag 01CU on the right**, ascribed: multiplying by the zeroth power is the
right unitor. -/
theorem mulIso_zero_right (n : ℤ) :
    (mulIso L n 0).hom ≫ (reindexIso L (Int.add_zero n)).hom =
      (rightUnitorZero L ((laurent L).piece n)).hom :=
  (congrArg Iso.hom (coherentMulIso_zero_right T.toRingedSpace.presheaf (isSheafStruct T) L
    n)).trans (bridge_rightUnitor _ _ _)

/-- **Multiplying by the first power is the successor comparison**, ascribed. -/
theorem mulIso_one_right (n : ℤ) :
    (mulIso L n 1).hom = ((laurent L).piece n ◁ (oneIsoL L).hom) ≫ (succIso L n).hom := by
  refine (congrArg Iso.hom (coherentMulIso_one_right T.toRingedSpace.presheaf
    (isSheafStruct T) L n)).trans ?_
  exact congrArg (fun z => z ≫ (succIso L n).hom)
    (bridge_tensorIso_left T.toRingedSpace.presheaf (isSheafStruct T) ((laurent L).piece n)
      (oneIsoL L))

/-- **The associativity law of Tag 01CU**, ascribed. -/
theorem mulIso_assoc (n m j : ℤ) :
    ((mulIso L n m).hom ▷ (laurent L).piece j) ≫ (mulIso L (n + m) j).hom =
      (α_ ((laurent L).piece n) ((laurent L).piece m) ((laurent L).piece j)).hom ≫
        ((laurent L).piece n ◁ (mulIso L m j).hom) ≫ (mulIso L n (m + j)).hom ≫
          (reindexIso L (Int.add_assoc n m j).symm).hom := by
  have h := congrArg Iso.hom (coherentMulIso_assoc T.toRingedSpace.presheaf (isSheafStruct T) L
    n m j)
  refine (congrArg (fun morphism => morphism ≫ (mulIso L (n + m) j).hom)
    (bridge_tensorIso_right T.toRingedSpace.presheaf (isSheafStruct T)
      (mulIso L n m) ((laurent L).piece j)).symm).trans (h.trans ?_)
  refine (congrArg (fun morphism => morphism ≫ _ ≫ _ ≫ _)
    (bridge_associator T.toRingedSpace.presheaf (isSheafStruct T)
      ((laurent L).piece n) ((laurent L).piece m) ((laurent L).piece j))).trans ?_
  exact congrArg (fun morphism => _ ≫ morphism ≫ _ ≫ _)
    (bridge_tensorIso_left T.toRingedSpace.presheaf (isSheafStruct T)
      ((laurent L).piece n) (mulIso L m j))

/-- The associativity law at `j = 1`, solved for the bidegree-`(n, m + 1)` multiplication. -/
theorem mulIso_assoc_one (n m : ℤ) :
    ((α_ ((laurent L).piece n) ((laurent L).piece m) ((laurent L).piece 1)).hom ≫
          ((laurent L).piece n ◁ (mulIso L m 1).hom)) ≫ (mulIso L n (m + 1)).hom =
      (((mulIso L n m).hom ▷ (laurent L).piece 1) ≫ (mulIso L (n + m) 1).hom) ≫
        (reindexIso L (Int.add_assoc n m 1).symm).inv := by
  refine (Iso.eq_comp_inv _).mpr ?_
  have h := mulIso_assoc L n m 1
  simp only [Category.assoc] at h ⊢
  exact h.symm

/-- **The multiplication of the Laurent algebra as a morphism out of the tensor product sheaf is
the coherent multiplication of Tag 01CU.** `SheafOfModules.GradedAlgebra.mulSheaf` descends the
bilinear multiplication of a sheaf of graded algebras to a morphism out of the tensor product
sheaf, and the multiplication of the Laurent algebra is read off from `coherentMulIso` in the
first place; so the two are the same morphism, and this records it. It is the identification the
multiplicativity of a `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting` is stated
against, `Twisting.app_mul` being phrased with `mulSheaf` and `pieceIso_mul` with
`coherentMulIso`. -/
theorem mulHom_laurent (n m : ℤ) : mulHom (laurent L) n m = (mulIso L n m).hom := by
  refine tensor_hom_ext (fun U x y => ?_)
  rw [mulHom_tmul]
  exact mulBilinear_app T.toRingedSpace.presheaf (isSheafStruct T) L n m U x y

/-- `mulHom_laurent`, stated for `SheafOfModules.GradedAlgebra.mulSheaf` itself, which is the
spelling `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.app_mul` uses. -/
theorem mulSheaf_laurent (n m : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf (laurent L) n m = (mulIso L n m).hom :=
  mulHom_laurent L n m

end Ascribed

/-! ### Multiplicativity of the comparison -/

section Multiplicativity

/-- **The comparison is compatible with the successor comparison of Tag 01CU**: this is the
successor law `pieceIso_succ` read as a commuting square, with the comparison of Tag 01CD
cancelled out. -/
theorem pieceIso_succIso (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ (pieceIso k L (n + 1)).hom =
      pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L ≫
        ((pieceIso k L n).hom ▷ pullbackModule k L) ≫
          (succIso (pullbackModule k L) n).hom := by
  rw [pieceIso_succ]
  change (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫
      (((pullbackFunctor (ringedSpaceHom k)).map (succIso L n).inv ≫
            pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L) ≫
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
                (pullbackModule k L)).mapIso (pieceIso k L n)).hom ≫
            (succIso (pullbackModule k L) n).hom)) = _
  rw [tensorRight_mapIso]
  refine Eq.trans (congrArg
    (fun z => (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ z)
    (Category.assoc _ _ _)) ?_
  exact Iso.hom_inv_id_assoc
    ((pullbackFunctor (ringedSpaceHom k)).mapIso (succIso L n)) _

end Multiplicativity

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

end
