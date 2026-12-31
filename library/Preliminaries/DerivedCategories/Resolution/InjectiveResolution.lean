/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Resolution/InjectiveResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.DerivedCategories.Resolution.Defs.InjectiveResolution
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
import Preliminaries.Tags.StacksAttribute

/-!
# Injective resolutions of complexes, and morphisms into K-injective complexes

In an abelian category with enough injectives, a complex with cohomology in degrees `≥ a` has an
injective resolution in degrees `≥ a`. A morphism to a K-injective complex extends along
quasi-isomorphisms, uniquely up to homotopy.

## Main results

* `CochainComplex.exists_injectiveResolution_isStrictlyGE`: a complex whose cohomology vanishes in
  degrees `< a` over a category with enough injectives has an injective resolution which is zero in
  degrees `< a`, degreewise monomorphic if `K` is zero in degrees `< a`.
* `CochainComplex.bijective_precomp_quotient_map`: precomposition with a quasi-isomorphism is a
  bijection on morphisms of the homotopy category into a K-injective complex.
* `CochainComplex.IsKInjective.exists_factorization_of_quasiIso`: a morphism to a K-injective
  complex factors through a quasi-isomorphism, up to homotopy, and on the nose when the terms of the
  target are injective and the quasi-isomorphism is a monomorphism in every degree.
* `CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso`: that factorization is unique
  up to homotopy.

## References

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

/-- Let `α : K ⟶ L` be a monomorphism in each degree and `I` a complex with injective terms. If
`α ≫ β₀` is homotopic to `γ : K ⟶ I`, then `γ = α ≫ β` for some `β`. -/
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

/-- Let `K` be a cochain complex with `Hⁿ(K) = 0` for `n < a` in an abelian category with enough
injectives. Then `K` has an injective resolution `R` with `Rⁿ = 0` for `n < a`. If moreover `Kⁿ = 0`
for `n < a`, then `R` can be chosen so that `Kⁿ ⟶ Rⁿ` is a monomorphism for every `n`. -/
@[stacks 013K, sga "4½ Etat_0 4.2.3.1" "Corollary 1"]
theorem exists_injectiveResolution_isStrictlyGE [EnoughInjectives A] (a : ℤ)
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

/-- If `I` is K-injective and `α : K ⟶ L` is a quasi-isomorphism, then composition with `α` is a
bijection `Hom_{K(A)}(L, I) → Hom_{K(A)}(K, I)`. -/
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

/-- Let `α : K ⟶ L` be a quasi-isomorphism of cochain complexes in an abelian category and
`γ : K ⟶ I` a morphism, where `I` is K-injective. 1. There is a morphism `β : L ⟶ I` with `α ≫ β`
homotopic to `γ`. 2. If the terms of `I` are injective and `α` is a monomorphism in each degree,
then there is a morphism `β : L ⟶ I` with `α ≫ β = γ`. -/
@[stacks 013P "for a K-injective target"]
theorem IsKInjective.exists_factorization_of_quasiIso [I.IsKInjective] (α : K ⟶ L)
    [QuasiIso α] (γ : K ⟶ I) :
    (∃ β : L ⟶ I, Nonempty (Homotopy (α ≫ β) γ)) ∧
      (∀ [∀ n, Injective (I.X n)] [∀ n, Mono (α.f n)], ∃ β : L ⟶ I, α ≫ β = γ) := by
  refine ⟨exists_nonempty_homotopy_comp α γ, ?_⟩
  intro _ _
  obtain ⟨_, ⟨h⟩⟩ := exists_nonempty_homotopy_comp α γ
  exact h.exists_comp_eq

/-- Let `α : K ⟶ L` be a quasi-isomorphism and `I` a K-injective complex. Two morphisms
`β₁, β₂ : L ⟶ I` with `α ≫ β₁` homotopic to `α ≫ β₂` are homotopic. -/
@[stacks 013S "for a K-injective target"]
theorem IsKInjective.nonempty_homotopy_of_precomp_quasiIso [I.IsKInjective] (α : K ⟶ L)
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

add_to_stacks 013R "a complex in degrees `≥ d` with injective terms is K-injective"
  CochainComplex.isKInjective_of_injective
add_to_stacks 013R "a morphism from an acyclic to a K-injective complex is homotopic to zero"
  CochainComplex.IsKInjective.nonempty_homotopy_zero
add_to_stacks 013R "a K-injective complex is right orthogonal to the acyclic complexes in `K(A)`"
  CochainComplex.IsKInjective.rightOrthogonal
