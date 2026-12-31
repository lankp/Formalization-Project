/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Kaehler/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Smooth.Kaehler
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Kähler differentials

Let `R → A → B` be commutative rings with `A → B` surjective and `I = ker(A → B)`. The conormal
(or naive cotangent) sequence
`I/I² → B ⊗[A] Ω[A⁄R] → Ω[B⁄R] → 0`
is exact; its left hand map is Mathlib's `KaehlerDifferential.kerCotangentToTensor`, recorded here
`B`-linearly.

If moreover the square-zero surjection `P ⧸ I² → S` admits a section as a map of `R`-algebras,
where now `I = ker(P → S)`, then the conormal sequence of `P → S` is a *split* short exact sequence
`0 → I/I² → S ⊗[P] Ω[P⁄R] → Ω[S⁄R] → 0`: it is isomorphic to the trivial one, by an isomorphism
`S ⊗[P] Ω[P⁄R] ≃ I/I² × Ω[S⁄R]` carrying the left hand map to the inclusion of the first factor
and the right hand map to the projection onto the second. The mechanism is a retraction of the
left hand map, induced by the `R`-derivation `P ⧸ I² → I/I²`, `x ↦ x - g(x mod I)`.

That `Ω[R[x_1, …, x_n]⁄R]` is free on the differentials of the variables, that
`Ω[C⁄A] → Ω[C⁄B]` continues the sequence of a tower `A → B → C`, that `Ω[S⁄R]` is a finitely
presented `S`-module as soon as `S` is a finitely presented `R`-algebra, and that it vanishes
when `R → S` is surjective, are all Mathlib's.

## Main results

* `KaehlerDifferential.split_exact_kerCotangentToTensor_mapBaseChange_of_section`: the conormal
  sequence splits as a product as soon as `P ⧸ I² → S` has a section as a map of `R`-algebras.
* `KaehlerDifferential.map_comp_map`: the map on relative differentials induced by a composite
  is the composite of the induced maps.

## Implementation notes

`KaehlerDifferential.kerCotangentToTensor` is `A`-linear, and `Ideal.Cotangent I` carries the
`A ⧸ I`-module structure rather than a `B`-module one; the latter exists precisely because `A → B`
is surjective, so the conormal sequence is restated `B`-linearly along `A ⧸ I ≃ B`
(`ConormalSeq.cotangentModule`).

Split exactness is recorded in the strongest of its equivalent forms, the decomposition of the
middle term carrying the two maps of the sequence to `LinearMap.inl` and `LinearMap.snd`; the
one-sided forms — injectivity of the left hand map, a retraction of it, a section of the right
hand map — follow from it in one step, as they do from one another by `Function.Exact.split_tfae`.
The retraction that produces the decomposition is `retractionKerCotangentToTensorEquivSection`,
which packages the derivation `x ↦ x - g(x mod I)` (`derivationOfSectionOfKerSqZero`) with the
isomorphism `S ⊗[P ⧸ I²] Ω[(P ⧸ I²)⁄R] ≃ S ⊗[P] Ω[P⁄R]` of [StacksProject 02HQ].

The hypothesis of that statement is a section of `P ⧸ I² → S` rather than of `P → S`: composing a
section of `P → S` with `P → P ⧸ I²` gives one of `P ⧸ I² → S`, so this is the weaker hypothesis,
and it is the one the lifting property of a formally smooth algebra produces. Surjectivity of
`P → S` is then a consequence rather than a hypothesis, since `P → P ⧸ I²` is surjective and the
section splits `P ⧸ I² → S`. The `S`-module structure on `I/I²` is therefore unavailable there and
the conclusion is asserted `P`-linearly; that is no weaker, since restriction of scalars along a
surjection is an equivalence on maps of modules annihilated by its kernel
(`LinearMap.extendScalarsOfSurjectiveEquiv`), and both factors of the product are.

## References

* [StacksProject 00RP](https://stacks.math.columbia.edu/tag/00RP)
* [StacksProject 00RS](https://stacks.math.columbia.edu/tag/00RS)
* [StacksProject 00RU](https://stacks.math.columbia.edu/tag/00RU)
* [StacksProject 00RX](https://stacks.math.columbia.edu/tag/00RX)
* [StacksProject 00RY](https://stacks.math.columbia.edu/tag/00RY)
* [StacksProject 02HP](https://stacks.math.columbia.edu/tag/02HP)
* [StacksProject 02HQ](https://stacks.math.columbia.edu/tag/02HQ)
-/

-- The former @[stacks 00RP] declaration is now the Mathlib theorem.
add_to_stacks 00RP "`Ω[S⁄R]` vanishes when `R → S` is surjective"
  KaehlerDifferential.subsingleton_of_surjective
add_to_ega "0 20.4.12" "discrete case" KaehlerDifferential.subsingleton_of_surjective

-- The former @[stacks 00RS] declaration is now the Mathlib theorem; the surjectivity of
-- `Ω[C⁄A] → Ω[C⁄B]` that completes the source's sequence is `map_surjective`.
add_to_stacks 00RS "exactness at the middle term of the sequence of a tower"
  KaehlerDifferential.exact_mapBaseChange_map
add_to_sga "1 II 4.3" "(i)" KaehlerDifferential.exact_mapBaseChange_map
add_to_sga "6 VIII 2.2" "partial" KaehlerDifferential.exact_mapBaseChange_map
add_to_sga "6 VIII 2.6" "partial" KaehlerDifferential.exact_mapBaseChange_map
add_to_sga "6 VIII 5.2" "partial" KaehlerDifferential.exact_mapBaseChange_map
add_to_ega "0 20.5.7" "partial" KaehlerDifferential.exact_mapBaseChange_map
add_to_ega "IV 16.4.19" "exact at Ω, affine" KaehlerDifferential.exact_mapBaseChange_map
add_to_ega "0 20.6.17" "exact at Ω¹_{C/A}" KaehlerDifferential.exact_mapBaseChange_map
add_to_ega "0 20.6.5" "H_0 = Ω_{C/B}" KaehlerDifferential.exact_mapBaseChange_map
add_to_stacks 00RS "surjectivity of `Ω[C⁄A] → Ω[C⁄B]`" KaehlerDifferential.map_surjective
add_to_sga "6 VIII 5.2" "partial" KaehlerDifferential.map_surjective
add_to_ega "0 20.5.7" "partial" KaehlerDifferential.map_surjective

-- Mathlib already contains the complete conormal exact sequence of 00RU.  The local
-- `ConormalSeq` namespace below only repackages its first map as `B`-linear; the module
-- structure used for that repackaging is not itself the source statement.
add_to_stacks 00RU "exactness at the middle term"
  KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
add_to_ega "0 20.5.12" "partial" KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
add_to_ega "0 20.6.23" "partial" KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
add_to_ega "0 22.4.8" "partial" KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
add_to_ega "IV 16.4.21" "special case" KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
add_to_ega "IV 17.2.5" "affine middle exactness"
  KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange
add_to_stacks 00RU "surjectivity onto `Ω[B⁄R]`"
  KaehlerDifferential.mapBaseChange_surjective
add_to_ega "IV 17.13.1" "special case" KaehlerDifferential.mapBaseChange_surjective

-- The former @[stacks 00RX] declarations are now the Mathlib basis and its `apply` lemma;
-- freeness and finiteness of `Ω[R[x_1, …, x_n]⁄R]` follow and are already instances in Mathlib.
add_to_stacks 00RX "the basis `d x_i` of `Ω[R[x_1, …, x_n]⁄R]`"
  KaehlerDifferential.mvPolynomialBasis
add_to_sga "6 VIII 5.2" "special case" KaehlerDifferential.mvPolynomialBasis
add_to_ega "0 20.4.13" KaehlerDifferential.mvPolynomialBasis
add_to_ega "0 21.2.5" "special case" KaehlerDifferential.mvPolynomialBasis
add_to_ega "IV 16.5.8" "affine space over a ring" KaehlerDifferential.mvPolynomialBasis
add_to_ega "IV 16.6.5" "special case" KaehlerDifferential.mvPolynomialBasis
add_to_sga "1 II 4.2" "second assertion" KaehlerDifferential.mvPolynomialBasis
add_to_stacks 00RX "the basis consists of the `d x_i`"
  KaehlerDifferential.mvPolynomialBasis_apply
add_to_ega "0 20.4.13" KaehlerDifferential.mvPolynomialBasis_apply
add_to_ega "0 21.2.5" "special case" KaehlerDifferential.mvPolynomialBasis_apply
add_to_sga "1 II 4.2" "second assertion" KaehlerDifferential.mvPolynomialBasis_apply

-- The former @[stacks 00RY] declaration is now the Mathlib instance.
add_to_stacks 00RY "`Ω[S⁄R]` is finitely presented when `S` is a finitely presented algebra"
  Algebra.instFinitePresentationKaehlerDifferentialOfFinitePresentation
add_to_sga "3 III 0.14" "special case"
  Algebra.instFinitePresentationKaehlerDifferentialOfFinitePresentation
add_to_sga "7 VI 5.1" "special case"
  Algebra.instFinitePresentationKaehlerDifferentialOfFinitePresentation
add_to_ega "IV 16.4.22" "Ω¹ only, affine"
  Algebra.instFinitePresentationKaehlerDifferentialOfFinitePresentation

@[expose] public section

suppress_compilation

open scoped TensorProduct

/-! ## Split exactness in the presence of a section -/

/-- An `R`-algebra map `f : A →ₐ[R] B` is surjective if and only if its lift
`A ⧸ (ker f)² → B` is. -/
private theorem AlgHom.kerSquareLift_surjective {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) :
    Function.Surjective f.kerSquareLift ↔ Function.Surjective f :=
  ⟨fun h ↦ h.comp Ideal.Quotient.mk_surjective, fun h ↦ h.of_comp (g := Ideal.Quotient.mk _)⟩

namespace KaehlerDifferential

/-- Relative differentials compose along a tower `B → C → D` of `R`-algebras: the map induced by
`B → D` is the map induced by `B → C` followed by the map induced by `C → D`. -/
theorem map_comp_map (R B C E : Type*) [CommRing R] [CommRing B] [CommRing C] [CommRing E]
    [Algebra R B] [Algebra R C] [Algebra R E] [Algebra B C] [Algebra B E] [Algebra C E]
    [IsScalarTower R B C] [IsScalarTower R B E] [IsScalarTower B C E] [IsScalarTower R C E] :
    (map R R C E).restrictScalars B ∘ₗ map R R B C = map R R B E := by
  refine LinearMap.ext_on_range (span_range_derivation R B) fun x => ?_
  change map R R C E (map R R B C (D R B x)) = _
  rw [map_D R R B C, map_D R R C E, ← IsScalarTower.algebraMap_apply B C E x, map_D R R B E]

/-- Let `R → P → S` be commutative rings, let `I = ker(P → S)`, and suppose there is an
`R`-algebra map `g : S → P ⧸ I²` that is a right inverse to `P ⧸ I² → S`. Then the exact sequence
`0 → I/I² → S ⊗[P] Ω[P⁄R] → Ω[S⁄R] → 0` is split short exact: it is isomorphic to the trivial
sequence, by an isomorphism `S ⊗[P] Ω[P⁄R] ≃ I/I² × Ω[S⁄R]` carrying
`KaehlerDifferential.kerCotangentToTensor R P S` to `LinearMap.inl` and
`KaehlerDifferential.mapBaseChange R P S` to `LinearMap.snd`. Nothing is required of `P`. -/
@[stacks 02HP "Recorded in full, as the decomposition of the middle term of the sequence of 00RU
carrying its two maps to `LinearMap.inl` and `LinearMap.snd`. The hypothesis is a section of
`P ⧸ I² → S` rather than of `P → S`, and surjectivity of `P → S` is derived from it rather than
assumed.", ega "0 20.6.22" "Case Λ = A"]
theorem split_exact_kerCotangentToTensor_mapBaseChange_of_section {R P S : Type*}
    [CommRing R] [CommRing P] [CommRing S] [Algebra R P] [Algebra P S] [Algebra R S]
    [IsScalarTower R P S] (g : S →ₐ[R] P ⧸ RingHom.ker (algebraMap P S) ^ 2)
    (hg : (IsScalarTower.toAlgHom R P S).kerSquareLift.comp g = AlgHom.id R S) :
    ∃ e : S ⊗[P] Ω[P⁄R] ≃ₗ[P] (RingHom.ker (algebraMap P S)).Cotangent × Ω[S⁄R],
      kerCotangentToTensor R P S =
          e.symm ∘ₗ LinearMap.inl P (RingHom.ker (algebraMap P S)).Cotangent Ω[S⁄R] ∧
        (mapBaseChange R P S).restrictScalars P =
          LinearMap.snd P (RingHom.ker (algebraMap P S)).Cotangent Ω[S⁄R] ∘ₗ e.toLinearMap :=
  have hf : Function.Surjective (algebraMap P S) :=
    (IsScalarTower.toAlgHom R P S).kerSquareLift_surjective.mp
      (Function.HasRightInverse.surjective ⟨g, AlgHom.congr_fun hg⟩)
  ⟨_, (Function.Exact.splitInjectiveEquiv (exact_kerCotangentToTensor_mapBaseChange R P S hf)
    (mapBaseChange_surjective R P S hf)
    ((retractionKerCotangentToTensorEquivSection hf).symm ⟨g, hg⟩)).2⟩

end KaehlerDifferential

end
