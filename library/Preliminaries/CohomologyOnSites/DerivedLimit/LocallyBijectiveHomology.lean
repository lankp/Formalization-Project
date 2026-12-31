/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/LocallyBijectiveHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedLimit.OlssonLaszloSituation
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A local criterion for isomorphisms of associated sheaves

Let `B` be a class of objects of a site that cover every object, each with a cofinal system of
coverings.

## Main results

* `DCAG.Cohomology.w_of_cofinal_local_isomorphisms`: a map of presheaves of abelian groups is
  locally bijective if over every `V ∈ B` it is a locally bijective map after a map that is an
  isomorphism on the members of the chosen coverings of `V`.

## References

* [Stacks Project, Tag 0D6T](https://stacks.math.columbia.edu/tag/0D6T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology

universe v u wModule

variable {C : Type u} [Category.{v} C]

/-- A sieve on `V` is covering if its pullbacks to the members of a covering of `V` are. -/
@[sga "3 IV 4.2.3" "(C 5)", sga "4 II 1.1" "more general"]
lemma mem_of_pullback_mem_preZeroHypercover (J : GrothendieckTopology C)
    {V : C} (𝒰 : PreZeroHypercover V) (h𝒰 : 𝒰.sieve₀ ∈ J V)
    (R : Sieve V) (hR : ∀ i, R.pullback (𝒰.f i) ∈ J (𝒰.X i)) : R ∈ J V := by
  refine J.transitive h𝒰 R ?_
  rintro W f ⟨Y, g, k, ⟨i⟩, rfl⟩
  simpa only [Sieve.pullback_comp] using J.pullback_stable g (hR i)

/-- Let `R` be a covering sieve of `V`.  A sieve is covering if it contains the members of every
covering in a cofinal system whose members lie in `R`. -/
private lemma mem_of_forall_cov_arrows_mem {J : GrothendieckTopology C} {V : C}
    (S : CofinalCoveringSystem J V) {R : Sieve V} (hR : R ∈ J V) (T : Sieve V)
    (h : ∀ 𝒰, S.cov 𝒰 → (∀ i, R (𝒰.f i)) → ∀ i, T (𝒰.f i)) : T ∈ J V := by
  obtain ⟨𝒰, h𝒰, he⟩ := S.exists_cov_arrows_mem R hR
  refine J.superset_covering ?_ (S.isCover 𝒰 h𝒰)
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact h 𝒰 h𝒰 he

section Factorization

variable {J : GrothendieckTopology C} [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
  {V : C} (S : CofinalCoveringSystem J V) {P Q R : Cᵒᵖ ⥤ AddCommGrpCat.{wModule}} {φ : P ⟶ Q}
  (ψ : P ⟶ R) (τ : R ⟶ Q) (h : ψ ≫ τ = φ) (hτ : J.W τ)
  (hψ : ∀ 𝒰, S.cov 𝒰 → ∀ i, IsIso (ψ.app (.op (𝒰.X i))))
include S h hτ hψ

/-- If `φ : P ⟶ Q` is a locally bijective map after a map that is an isomorphism on the members of a
cofinal system of coverings of `V`, then two sections over `V` with the same image under `φ` agree
locally. -/
private lemma equalizerSieve_mem_of_factorization (x y : ToType (P.obj (.op V)))
    (hxy : φ.app (.op V) x = φ.app (.op V) y) : Presheaf.equalizerSieve x y ∈ J V := by
  subst h
  have := ((J.W_iff_isLocallyBijective τ).1 hτ).1
  refine mem_of_forall_cov_arrows_mem S (Presheaf.equalizerSieve_mem J τ (ψ.app (.op V) x)
    (ψ.app (.op V) y) hxy) _ fun 𝒰 h𝒰 he i ↦ ?_
  have := hψ 𝒰 h𝒰 i
  exact (ConcreteCategory.bijective_of_isIso (ψ.app (.op (𝒰.X i)))).1
    ((ψ.naturality_apply (𝒰.f i).op x).trans
      ((he i).trans (ψ.naturality_apply (𝒰.f i).op y).symm))

/-- If `φ : P ⟶ Q` is a locally bijective map after a map that is an isomorphism on the members of a
cofinal system of coverings of `V`, then a section of `Q` over `V` lies locally in the image of
`φ`. -/
private lemma imageSieve_mem_of_factorization (y : ToType (Q.obj (.op V))) :
    Presheaf.imageSieve φ y ∈ J V := by
  subst h
  have := ((J.W_iff_isLocallyBijective τ).1 hτ).2
  refine mem_of_forall_cov_arrows_mem S (Presheaf.imageSieve_mem J τ y) _ fun 𝒰 h𝒰 he i ↦ ?_
  obtain ⟨z, hz⟩ := he i
  have := hψ 𝒰 h𝒰 i
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (ψ.app (.op (𝒰.X i)))).2 z
  exact ⟨x, hz⟩

end Factorization

/-- Let `B` be a class of objects that cover every object of the site, each with a cofinal system of
coverings.  A map `φ` of presheaves of abelian groups is locally bijective if for every `V ∈ B` it
is a composite `ψ ≫ τ` with `τ` locally bijective and `ψ` an isomorphism on the members of the
chosen coverings of `V`. -/
theorem w_of_cofinal_local_isomorphisms
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [J.WEqualsLocallyBijective AddCommGrpCat.{wModule}]
    (B : Set C)
    (hB : ∀ U, ∃ 𝒰 : PreZeroHypercover.{max u v} U,
      𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i))
    (Cov : ∀ V, B V → DCAG.Cohomology.CofinalCoveringSystem J V)
    {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{wModule}} (φ : P ⟶ Q)
    (hφ : ∀ V (hV : B V), ∃ (R : Cᵒᵖ ⥤ AddCommGrpCat.{wModule})
      (ψ : P ⟶ R) (τ : R ⟶ Q), ψ ≫ τ = φ ∧ J.W τ ∧
      ∀ 𝒰, (Cov V hV).cov 𝒰 → ∀ i, IsIso (ψ.app (.op (𝒰.X i)))) : J.W φ := by
  refine (J.W_iff_isLocallyBijective φ).2 ⟨⟨fun {U} x y hxy ↦ ?_⟩, ⟨fun {U} y ↦ ?_⟩⟩
  · obtain ⟨𝒱, h𝒱, hB𝒱⟩ := hB U.unop
    refine mem_of_pullback_mem_preZeroHypercover J 𝒱 h𝒱 _ fun k ↦ ?_
    obtain ⟨R, ψ, τ, h, hτ, hψ⟩ := hφ _ (hB𝒱 k)
    have hk := equalizerSieve_mem_of_factorization _ ψ τ h hτ hψ (P.map (𝒱.f k).op x)
      (P.map (𝒱.f k).op y) (by rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy])
    refine J.superset_covering (fun W g hg ↦ ?_) hk
    simpa [Presheaf.equalizerSieve] using hg
  · obtain ⟨𝒱, h𝒱, hB𝒱⟩ := hB U
    refine mem_of_pullback_mem_preZeroHypercover J 𝒱 h𝒱 _ fun k ↦ ?_
    obtain ⟨R, ψ, τ, h, hτ, hψ⟩ := hφ _ (hB𝒱 k)
    rw [Presheaf.pullback_imageSieve]
    exact imageSieve_mem_of_factorization _ ψ τ h hτ hψ _

end DCAG.Cohomology
