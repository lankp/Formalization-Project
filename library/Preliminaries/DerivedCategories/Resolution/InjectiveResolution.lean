/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Resolution/InjectiveResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.DerivedCategories.Resolution.Defs.InjectiveResolution
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit

/-!
# Existence of injective resolutions, and morphisms into K-injective complexes

Let `A` be an abelian category. A cochain complex `K` of `A` is quasi-isomorphic to a complex
vanishing in the degrees `< n` exactly when its cohomology vanishes in those degrees, the
canonical truncation `τ_{≥ n} K` being the witness. If `A` has enough injectives, such a `K`
moreover has an injective resolution whose resolving complex again vanishes below `n`, with a
degreewise monomorphic resolution map as soon as `K` itself vanishes below `n`.

A morphism `γ : K ⟶ I` into a K-injective complex factors through any quasi-isomorphism
`α : K ⟶ L` up to homotopy: precomposition with `α` is a bijection
`Mor_{K(A)}(L, I) → Mor_{K(A)}(K, I)`, so the factorization is unique up to homotopy. When moreover
the terms of `I` are injective and `α` is a monomorphism in every degree, the factorization holds
on the nose.

Resolutions can be chosen compatibly along a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of
bounded below complexes: given any injective resolution `I₁` of `X₁`, there are resolutions `I₂`
of `X₂` and `I₃` of `X₃` fitting into a short exact sequence `0 ⟶ I₁ ⟶ I₂ ⟶ I₃ ⟶ 0` of resolving
complexes with both squares commuting.

## Main results

* `CochainComplex.exists_injectiveResolution_isStrictlyGE`: a complex whose cohomology vanishes
  in degrees `< a` over a category with enough injectives has an injective resolution which is
  zero in degrees `< a`, degreewise monomorphic if `K` is zero in degrees `< a`.
* `CochainComplex.bijective_precomp_quotient_map`: precomposition with a quasi-isomorphism is a
  bijection on morphisms of the homotopy category into a K-injective complex.
* `CochainComplex.IsKInjective.exists_factorization_of_quasiIso`: a morphism to a K-injective
  complex factors through a quasi-isomorphism, up to homotopy, and on the nose when the terms of
  the target are injective and the quasi-isomorphism is a monomorphism in every degree.
* `CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso`: that factorization is
  unique up to homotopy.
* `CategoryTheory.ShortComplex.ShortExact.exists_shortExact_injectiveResolution`: a short exact
  sequence of bounded below complexes, together with a given injective resolution of its first
  term, extends to a short exact sequence of injective resolutions, with the degree bound
  inherited by the two resolutions that are constructed.

## References

* [Stacks, Tag 013J](https://stacks.math.columbia.edu/tag/013J)
* [Stacks, Tag 013K](https://stacks.math.columbia.edu/tag/013K)
* [Stacks, Tag 013P](https://stacks.math.columbia.edu/tag/013P)
* [Stacks, Tag 013R](https://stacks.math.columbia.edu/tag/013R)
* [Stacks, Tag 013S](https://stacks.math.columbia.edu/tag/013S)
* [Stacks, Tag 05T6](https://stacks.math.columbia.edu/tag/05T6)
* [Stacks, Tag 05TF](https://stacks.math.columbia.edu/tag/05TF)
* [Stacks, Tag 05TG](https://stacks.math.columbia.edu/tag/05TG)
* [Stacks, Tag 070I](https://stacks.math.columbia.edu/tag/070I)
-/

@[expose] public section

universe w v u

open CategoryTheory Limits

section Homotopy

variable {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V] {c : ComplexShape ι}
  {K L I : HomologicalComplex V c}

/-- A homotopy in a factorization through a degreewise monomorphism can be removed when the
target has injective terms: if `α` is a monomorphism in every degree, every term of `I` is an
injective object and `α ≫ β₀` is homotopic to `γ`, then `γ = α ≫ β` for some `β`. -/
private lemma Homotopy.exists_comp_eq [∀ n, Injective (I.X n)] {α : K ⟶ L} [∀ n, Mono (α.f n)]
    {β₀ : L ⟶ I} {γ : K ⟶ I} (h : Homotopy (α ≫ β₀) γ) :
    ∃ β : L ⟶ I, α ≫ β = γ :=
  ⟨β₀ - nullHomotopicMap fun i j ↦ Injective.factorThru (h.hom i j) (α.f i), by
    rw [Preadditive.comp_sub, comp_nullHomotopicMap,
      funext₂ fun i j ↦ Injective.comp_factorThru (h.hom i j) (α.f i),
      ← h.sub_eq_nullHomotopicMap, sub_sub_cancel]⟩

end Homotopy

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Let `A` be an abelian category with enough injectives, let `a : ℤ` and let `K` be a cochain
complex of `A` with `H ^ n (K) = 0` for `n < a`. Then `K` has an injective resolution `R` whose
resolving complex satisfies `R.cocomplex.X n = 0` for `n < a`; and if moreover `K.X n = 0` for
`n < a`, then `R` can be chosen with all the components `R.ι.f n : K.X n ⟶ R.cocomplex.X n`
monomorphisms. -/
@[stacks 013K, sga "4½ Etat_0 3.2.3" "(4) existence", sga "4½ Etat_0 4.2.3.1" "Corollary 1"]
public theorem exists_injectiveResolution_isStrictlyGE [EnoughInjectives A] (a : ℤ)
    (K : CochainComplex A ℤ) [K.IsGE a] :
    ∃ (R : K.InjectiveResolution) (_ : K.IsStrictlyGE a → ∀ n, Mono (R.ι.f n)),
      R.cocomplex.IsStrictlyGE a := by
  obtain ⟨L, f, hf, hinj, hmono, hLGE⟩ :=
    exists_quasiIso_prop_isStrictlyGE (isInjective A)
      (fun X ↦ ⟨Injective.under X, inferInstance, Injective.ι X, inferInstance⟩) a K
  exact ⟨{ cocomplex := L
           boundedBelow := (plus_iff A L).2 ⟨a, hLGE⟩
           injective := hinj
           ι := f
           quasiIso := hf }, hmono, hLGE⟩

section KInjective

variable {K L I : CochainComplex A ℤ}

/-- If `I` is a K-injective cochain complex and `α : K ⟶ L` is a quasi-isomorphism, then
precomposition with the image of `α` in the homotopy category `K(A)` is a bijection
`Hom_{K(A)}(L, I) → Hom_{K(A)}(K, I)`. -/
@[stacks 05TF]
lemma bijective_precomp_quotient_map [I.IsKInjective] (α : K ⟶ L) [QuasiIso α] :
    Function.Bijective (fun β : (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L ⟶
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I =>
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map α ≫ β) := by
  have hI := IsKInjective.rightOrthogonal I
  rw [← ObjectProperty.isLocal_trW] at hI
  refine hI _ ?_
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
    HomotopyCategory.quotient_map_mem_quasiIso_iff]
  exact ⟨inferInstance⟩

/-- A morphism `γ : K ⟶ I` to a K-injective complex factors, up to homotopy, through any
quasi-isomorphism `α : K ⟶ L`. -/
private lemma exists_nonempty_homotopy_comp [I.IsKInjective] (α : K ⟶ L) [QuasiIso α]
    (γ : K ⟶ I) : ∃ β : L ⟶ I, Nonempty (Homotopy (α ≫ β) γ) := by
  obtain ⟨β, hβ⟩ := (bijective_precomp_quotient_map α).2
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map γ)
  obtain ⟨β, rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective β
  exact ⟨β, ⟨HomotopyCategory.homotopyOfEq _ _ (by rw [Functor.map_comp]; exact hβ)⟩⟩

/-- Let `A` be an abelian category, let `α : K ⟶ L` be a quasi-isomorphism of cochain complexes of
`A`, let `I` be a K-injective cochain complex of `A` and let `γ : K ⟶ I`. Then (1) there is a
morphism of complexes `β : L ⟶ I` such that `α ≫ β` is homotopic to `γ`, and (2) if every term of
`I` is an injective object and `α` is a monomorphism in every degree, then there is a `β` with
`α ≫ β = γ`. -/
@[stacks 013P "for a K-injective target, which by 013R covers the source's hypothesis that the \
  target be bounded below with injective terms; the extra hypotheses of part (2) are attached to \
  its own conjunct", sga "2 VIII 1.4" "existence of Cu"]
public theorem IsKInjective.exists_factorization_of_quasiIso [I.IsKInjective] (α : K ⟶ L)
    [QuasiIso α] (γ : K ⟶ I) :
    (∃ β : L ⟶ I, Nonempty (Homotopy (α ≫ β) γ)) ∧
      (∀ [∀ n, Injective (I.X n)] [∀ n, Mono (α.f n)], ∃ β : L ⟶ I, α ≫ β = γ) := by
  refine ⟨exists_nonempty_homotopy_comp α γ, ?_⟩
  intro _ _
  obtain ⟨_, ⟨h⟩⟩ := exists_nonempty_homotopy_comp α γ
  exact h.exists_comp_eq

/-- Let `A` be an abelian category, let `α : K ⟶ L` be a quasi-isomorphism of cochain complexes of
`A` and let `I` be a K-injective cochain complex of `A`. Then two morphisms `β₁, β₂ : L ⟶ I` with
`α ≫ β₁` homotopic to `α ≫ β₂` are homotopic. -/
@[stacks 013S "for a K-injective target, which by Tag 013R covers the source's bounded below \
  complex of injective objects; the source's intermediary `γ : K ⟶ I` is eliminated by \
  transitivity of homotopy", sga "2 VIII 1.4" "uniqueness of Cu"]
public theorem IsKInjective.nonempty_homotopy_of_precomp_quasiIso [I.IsKInjective] (α : K ⟶ L)
    [QuasiIso α] {β₁ β₂ : L ⟶ I} (h : Homotopy (α ≫ β₁) (α ≫ β₂)) :
    Nonempty (Homotopy β₁ β₂) :=
  ⟨HomotopyCategory.homotopyOfEq _ _ <| (bijective_precomp_quotient_map α).injective <| by
    simpa only [← Functor.map_comp] using HomotopyCategory.eq_of_homotopy _ _ h⟩

end KInjective

end CochainComplex

add_to_stacks 05TG "the bijection `Mor_{K(A)}(K, I) → Mor_{D(A)}(K, I)` for a K-injective `I`"
  CochainComplex.IsKInjective.Qh_map_bijective
add_to_stacks 05TG "a complex strictly bounded below with injective terms is K-injective"
  CochainComplex.isKInjective_of_injective

add_to_stacks 013R "the lemma's induction, with a supplied bound `d` for the boundedness below: \
  a complex which is strictly bounded below by `d` and whose terms are injective objects is \
  K-injective" CochainComplex.isKInjective_of_injective

add_to_stacks 013R "the conclusion at one morphism, the source's sentence: a morphism from an \
  acyclic complex to a K-injective complex is homotopic to zero"
  CochainComplex.IsKInjective.nonempty_homotopy_zero

add_to_stacks 013R "the conclusion in `K(A)`: a K-injective complex is right orthogonal to the \
  acyclic complexes, i.e. every morphism `K ⟶ I` of `K(A)` with `K` acyclic is zero"
  CochainComplex.IsKInjective.rightOrthogonal
