/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/FiniteCaseDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseAssembly

/-!
# Reducing the finite case of property (B) to a single étale covering

The ring-theoretic statement `DCAG.EtaleCohomology.HasFiniteCaseDecomposition` that the finite
case of property (B), [Stacks, Tag 04DQ], was reduced to in
`SchemeTheory.EtaleCohomology.Descent.FiniteCaseAssembly` is phrased for a
*family* `C : K → Type u` of étale `B`-algebras jointly covering `Spec B`, because that is the
form a refinement of a covering of a scheme comes in. The étale local structure theorem
[Stacks, Tag 00UL], in the form
`DCAG.EtaleCohomology.exists_etale_completeOrthogonalIdempotents_tensorBaseChange`, is applied
to a *single* étale algebra.

This file bridges the two. The single algebra is the product `∀ k, C k`, which is étale because
`K` is finite and whose spectrum surjects onto `Spec B` precisely because the family covers. The
difficulty is on the way back: a decomposition whose factors are algebras over the *product*
carries no morphism to a single member `C k`, which is what the geometric assembly
`DCAG.EtaleCohomology.hasLocalDecompositionAt_of_algEquivPi` needs — a factor must be
subordinate to one member of the covering. The remedy is to split each factor further along the
`K`-indexed idempotents of the product: a factor over `∀ k, C k` is the product of its `K` pieces
`F ⧸ (1 - e k)`, and the `k`-th piece *is* an algebra over `C k`, compatibly with `B`. The index
type of the decomposition is refined from `L` to `L × K` and the subordination map is the second
projection.

## Main definitions

* `DCAG.EtaleCohomology.HasFiniteCaseDecompositionOfCover` is the ring-theoretic statement of
  the finite case for a single étale `B`-algebra `C` with `Spec C → Spec B` surjective.

## Main results

* `DCAG.EtaleCohomology.surjective_comap_algebraMap_pi`: the spectrum of the product of a
  finite family of algebras jointly covering `Spec B` surjects onto `Spec B`.
* `DCAG.EtaleCohomology.exists_pi_algEquiv_of_algebra_pi`: **an algebra over a finite product
  splits along the factors.** An algebra `T` over `∀ k, C k` is, as a `B`-algebra, the product of
  `K` rings, the `k`-th of which is an algebra over `C k` compatibly with `B`.
* `DCAG.EtaleCohomology.tensorLocalizationAwayEquivLeft`: `B ⊗[A] A'[1/a]` is `(A' ⊗[A] B)[1/a]`,
  as `B`-algebras.
* `DCAG.EtaleCohomology.hasFiniteCaseDecomposition_of_cover`:
  `DCAG.EtaleCohomology.HasFiniteCaseDecompositionOfCover` implies
  `DCAG.EtaleCohomology.HasFiniteCaseDecomposition`, hence — through
  `DCAG.EtaleCohomology.hasPropertyB_of_isFinite_of_hasFiniteCaseDecomposition` and
  `DCAG.EtaleCohomology.hasPropertyB_of_isIntegralHom_of_hasFiniteCaseDecomposition` — the
  finite and integral cases of property (B).

## References

* [Stacks Project, Tag 04DQ](https://stacks.math.columbia.edu/tag/04DQ)
* [Stacks Project, Tag 04DR](https://stacks.math.columbia.edu/tag/04DR)
* [Stacks Project, Tag 00UL](https://stacks.math.columbia.edu/tag/00UL)
-/

@[expose] public section

universe u

namespace DCAG.EtaleCohomology

open TensorProduct

section PiCover

/-- **The spectrum of the product of a jointly covering family surjects onto the base.** If every
prime of `B` is in the image of `Spec (C k) → Spec B` for some `k`, and there are finitely many
`k`, then `Spec (∀ k, C k) → Spec B` is surjective.

The prime of the product over a given prime `q` of `B` is the contraction along the `k`-th
projection of a prime of `C k` above `q`. This is the hypothesis `hsurj` of
`DCAG.EtaleCohomology.exists_etale_completeOrthogonalIdempotents_tensorBaseChange` obtained from
the joint-covering hypothesis of
`DCAG.EtaleCohomology.HasFiniteCaseDecomposition`. -/
theorem surjective_comap_algebraMap_pi {B : Type u} [CommRing B] {K : Type u} (C : K → Type u)
    [∀ k, CommRing (C k)] [∀ k, Algebra B (C k)]
    (hcov : ∀ q : PrimeSpectrum B, ∃ k, q ∈ Set.range (PrimeSpectrum.comap (algebraMap B (C k)))) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap B (∀ k, C k))) := by
  intro q
  obtain ⟨k, r, hr⟩ := hcov q
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun k => C k) k) r, ?_⟩
  rwa [← PrimeSpectrum.comap_comp_apply]

end PiCover

section PiSplit

variable {B : Type u} [CommRing B] {K : Type u}

/-- **Multiplying by an idempotent does not change the class modulo its complement.** In
`T ⧸ (1 - e)` the class of `y * e` is the class of `y`, because `y * e - y = -y * (1 - e)`.

This is why the quotient `T ⧸ (1 - e)` — the factor of `T` cut out by the idempotent `e` — is an
algebra over the `e`-component of a ring acting on `T`: the structure map is `c ↦ [e · c]`, and
this lemma is what makes it unital and compatible with the base. -/
theorem quotientMk_mul_eq_quotientMk (T : Type*) [CommRing T] (e y : T) :
    Ideal.Quotient.mk (Ideal.span {1 - e}) (y * e) =
      Ideal.Quotient.mk (Ideal.span {1 - e}) y := by
  rw [Ideal.Quotient.eq, show y * e - y = (-y) * (1 - e) by ring]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

variable (C : K → Type u) [∀ k, CommRing (C k)]

/-- **The structure map of the `k`-th factor of an algebra over a finite product.** Let `T` be an
algebra over `∀ j, C j` and let `e k` be the image in `T` of the `k`-th standard idempotent
`Pi.single k 1`. The factor `T ⧸ (1 - e k)` is a `C k`-algebra via `c ↦ [Pi.single k c]`.

Multiplicativity is `Pi.single_mul`, and unitality is
`DCAG.EtaleCohomology.quotientMk_mul_eq_quotientMk`: the image of `Pi.single k 1` is `e k`,
whose class modulo `1 - e k` is `1`. This is the morphism to a *single member* of the covering
that the geometric assembly of the finite case of property (B), [Stacks, Tag 04DQ], requires and
that an algebra structure over the product does not supply. -/
noncomputable def piFactorAlgebraMap [DecidableEq K] (T : Type u) [CommRing T]
    [Algebra (∀ j, C j) T] (k : K) :
    C k →+* T ⧸ Ideal.span {1 - algebraMap (∀ j, C j) T (Pi.single k 1)} where
  toFun c := Ideal.Quotient.mk _ (algebraMap (∀ j, C j) T (Pi.single k c))
  map_one' := by
    have h : Ideal.Quotient.mk
        (Ideal.span {1 - algebraMap (∀ j, C j) T (Pi.single k (1 : C k))})
        (1 * algebraMap (∀ j, C j) T (Pi.single k (1 : C k))) = 1 := by
      rw [quotientMk_mul_eq_quotientMk, map_one]
    rwa [one_mul] at h
  map_mul' c₁ c₂ := by rw [Pi.single_mul, map_mul, map_mul]
  map_zero' := by rw [Pi.single_zero, map_zero, map_zero]
  map_add' c₁ c₂ := by rw [Pi.single_add, map_add, map_add]

variable [∀ k, Algebra B (C k)]

/-- **The `k`-th factor map is compatible with the base.** The structure map
`DCAG.EtaleCohomology.piFactorAlgebraMap` of the `k`-th factor of an algebra `T` over
`∀ j, C j`, precomposed with `B → C k`, is the structure map of `T ⧸ (1 - e k)` over `B`.

The two differ by multiplication by `e k`, because the image of `b : B` in the product is the
constant vector while the factor map sees only its `k`-th entry; and multiplying by `e k` does
nothing modulo `1 - e k`, by
`DCAG.EtaleCohomology.quotientMk_mul_eq_quotientMk`. This is the scalar tower
`B → C k → T ⧸ (1 - e k)` that makes the `k`-th piece *subordinate* to the `k`-th member of the
covering in the finite case of property (B), [Stacks, Tag 04DQ]. -/
theorem piFactorAlgebraMap_algebraMap [DecidableEq K] (T : Type u) [CommRing T] [Algebra B T]
    [Algebra (∀ j, C j) T] [IsScalarTower B (∀ j, C j) T] (k : K) (b : B) :
    piFactorAlgebraMap C T k (algebraMap B (C k) b) =
      Ideal.Quotient.mk _ (algebraMap B T b) := by
  have key : (fun j => algebraMap B (C j) b) * Pi.single k (1 : C k)
      = Pi.single k (algebraMap B (C k) b) := by
    funext j
    by_cases h : k = j
    · subst h
      simp
    · simp [Pi.single_eq_of_ne' h]
  change Ideal.Quotient.mk _ (algebraMap (∀ j, C j) T (Pi.single k (algebraMap B (C k) b))) = _
  rw [← key, map_mul, quotientMk_mul_eq_quotientMk]
  exact congrArg _ (IsScalarTower.algebraMap_apply B (∀ j, C j) T b).symm

/-- **An algebra over a finite product of algebras splits along the factors.** Let `C : K → Type u`
be a finite family of `B`-algebras and let `T` be an algebra over the product `∀ k, C k`,
compatibly with `B`. Then `T` is, as a `B`-algebra, a product of `K` rings, the `k`-th of which is
an algebra over `C k` compatibly with `B`.

The `k`-th piece is `T ⧸ (1 - e k)` for `e k` the image of the `k`-th standard idempotent of the
product; these idempotents are complete and orthogonal, so
`DCAG.EtaleCohomology.completeOrthogonalIdempotentsAlgEquivPi` identifies `T` with the product
of the pieces, and `DCAG.EtaleCohomology.piFactorAlgebraMap` puts the `C k`-algebra structure on
the `k`-th one.

This is the step that makes the decomposition produced by the local structure theorem subordinate
to the covering one started with in the finite case of property (B), [Stacks, Tag 04DQ]: the
factors the ring argument produces are algebras over the product `∀ k, C k` of the members of the
covering and not over any single member, so each must be split into its `K` components before the
geometric assembly `DCAG.EtaleCohomology.hasLocalDecompositionAt_of_algEquivPi` can use them. -/
theorem exists_pi_algEquiv_of_algebra_pi [Finite K] (T : Type u) [CommRing T] [Algebra B T]
    [Algebra (∀ k, C k) T] [IsScalarTower B (∀ k, C k) T] :
    ∃ (G : K → Type u) (_ : ∀ k, CommRing (G k)) (_ : ∀ k, Algebra B (G k))
      (_ : ∀ k, Algebra (C k) (G k)) (_ : ∀ k, IsScalarTower B (C k) (G k)),
      Nonempty (T ≃ₐ[B] (∀ k, G k)) := by
  classical
  cases nonempty_fintype K
  have he : CompleteOrthogonalIdempotents
      (fun k => algebraMap (∀ j, C j) T (Pi.single k 1)) :=
    (CompleteOrthogonalIdempotents.single C).map (algebraMap (∀ j, C j) T)
  let inst : ∀ k, Algebra (C k)
      (T ⧸ Ideal.span {1 - algebraMap (∀ j, C j) T (Pi.single k 1)}) :=
    fun k => (piFactorAlgebraMap C T k).toAlgebra
  exact ⟨fun k => T ⧸ Ideal.span {1 - algebraMap (∀ j, C j) T (Pi.single k 1)},
    fun k => inferInstance, fun k => inferInstance, inst,
    fun k => .of_algebraMap_eq fun b => (piFactorAlgebraMap_algebraMap C T k b).symm,
    ⟨completeOrthogonalIdempotentsAlgEquivPi (A := B) he⟩⟩

end PiSplit

section Reduction

/-- **Uncurrying a product of products of algebras.** The `L`-indexed product of the `K`-indexed
products of `G l k` is the `L × K`-indexed product, as `R`-algebras.

This is the regrouping of a decomposition indexed by `L` whose pieces are themselves decomposed
into `K` pieces into a single decomposition indexed by `L × K`, which is the index type the finite
case of property (B), [Stacks, Tag 04DQ], ends up with: `L` indexes the factors the ring argument
produces and `K` the members of the covering they must be made subordinate to. -/
def piProdAlgEquiv (R : Type*) [CommSemiring R] {L K : Type*} (G : L → K → Type*)
    [∀ l k, Semiring (G l k)] [∀ l k, Algebra R (G l k)] :
    ((l : L) → (k : K) → G l k) ≃ₐ[R] ((lk : L × K) → G lk.1 lk.2) where
  toFun x lk := x lk.1 lk.2
  invFun y l k := y (l, k)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- **The ring-theoretic content of the finite case of property (B) for a single covering.** Let
`A → B` be module-finite, let `C` be an étale `B`-algebra with `Spec C → Spec B` surjective, and
let `p` be a prime of `A`. The statement asks for an étale `A`-algebra `A₁` with a prime `p₁` over
`p` such that `B ⊗[A] A₁` is a finite product of `C`-algebras, compatibly with `B`.

This is `DCAG.EtaleCohomology.HasFiniteCaseDecomposition` with the finite *family* of étale
`B`-algebras replaced by a single one. The two are equivalent — in the direction that matters,
by `DCAG.EtaleCohomology.hasFiniteCaseDecomposition_of_cover` — and this is the form in which
the étale local structure theorem [Stacks, Tag 00UL] is applied, through
`DCAG.EtaleCohomology.exists_etale_completeOrthogonalIdempotents_tensorBaseChange`, which takes
one étale algebra and not a family. -/
def HasFiniteCaseDecompositionOfCover : Prop :=
  ∀ (A B C : Type u) [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    [Algebra B C] [IsScalarTower A B C] [Module.Finite A B] [Algebra.Etale B C]
    (_ : Function.Surjective (PrimeSpectrum.comap (algebraMap B C)))
    (p : Ideal A) [p.IsPrime],
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
      (p₁ : Ideal A₁) (_ : p₁.IsPrime) (_ : p₁.LiesOver p)
      (L : Type u) (_ : Finite L) (F : L → Type u) (_ : ∀ l, CommRing (F l))
      (_ : ∀ l, Algebra B (F l)) (_ : ∀ l, Algebra C (F l))
      (_ : ∀ l, IsScalarTower B C (F l)),
      Nonempty ((B ⊗[A] A₁) ≃ₐ[B] (∀ l, F l))

/-- **The family form of the ring-theoretic statement follows from the single-covering form.**
`DCAG.EtaleCohomology.HasFiniteCaseDecompositionOfCover` implies
`DCAG.EtaleCohomology.HasFiniteCaseDecomposition`.

The single covering is the product `∀ k, C k` of the members of the family: it is étale because
`K` is finite, and its spectrum surjects onto `Spec B` by
`DCAG.EtaleCohomology.surjective_comap_algebraMap_pi` precisely because the family covers. The
decomposition the single-covering form returns has factors that are algebras over the product and
hence over no single member, so each is split into its `K` components by
`DCAG.EtaleCohomology.exists_pi_algEquiv_of_algebra_pi`; the index type becomes `L × K`, the
subordination map `κ` is the second projection, and the pieces are regrouped by
`DCAG.EtaleCohomology.piProdAlgEquiv`. -/
theorem hasFiniteCaseDecomposition_of_cover (h : HasFiniteCaseDecompositionOfCover.{u}) :
    HasFiniteCaseDecomposition.{u} := by
  classical
  intro A B _ _ _ _ K _ C _ _ _ hcov p _
  let : Algebra A (∀ k, C k) :=
    ((algebraMap B (∀ k, C k)).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B (∀ k, C k) := .of_algebraMap_eq fun _ => rfl
  obtain ⟨A₁, _, _, _, p₁, _, _, L, _, F, hFring, hFalgB, hFalgC, hFtower, ⟨ε⟩⟩ :=
    h A B (∀ k, C k) (surjective_comap_algebraMap_pi C hcov) p
  choose G hGring hGalgB hGalgC hGtower hGequiv using fun l =>
    exists_pi_algEquiv_of_algebra_pi (B := B) C (F l)
  exact ⟨A₁, ‹_›, ‹_›, ‹_›, p₁, ‹_›, ‹_›, L × K, inferInstance, Prod.snd,
    fun lk => G lk.1 lk.2, fun lk => hGring lk.1 lk.2, fun lk => hGalgB lk.1 lk.2,
    fun lk => hGalgC lk.1 lk.2, fun lk => hGtower lk.1 lk.2,
    ⟨ε.trans ((AlgEquiv.piCongrRight fun l => (hGequiv l).some).trans (piProdAlgEquiv B G))⟩⟩

end Reduction

section Shrink

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- **`(A' ⊗[A] B)[1/a]` as a `B`-algebra.** The localisation of the base change `A' ⊗[A] B` away
from an element `a` of `A'` is an algebra over `B` through the right tensor factor.

This is the `B`-algebra structure the decomposition produced by the ring argument of the finite
case of property (B), [Stacks, Tag 04DQ], carries: the shrinking lemmas of
`SchemeTheory.EtaleCohomology.Descent.FiniteCaseAlgebra` work inside
`(A' ⊗[A] B)[1/a]`, while the decomposition the geometric assembly needs must be an equivalence of
`B`-algebras. -/
@[instance_reducible]
noncomputable def awayTensorRightAlgebra (A A' B : Type u) [CommRing A] [CommRing A'] [CommRing B]
    [Algebra A A'] [Algebra A B] (a : A') :
    Algebra B (Localization.Away (algebraMap A' (A' ⊗[A] B) a)) :=
  ((algebraMap (A' ⊗[A] B) (Localization.Away (algebraMap A' (A' ⊗[A] B) a))).comp
    (algebraMap B (A' ⊗[A] B))).toAlgebra

attribute [local instance] awayTensorRightAlgebra

/-- **Inverting an element of the base commutes with base change, `B`-linearly.** For an
`A`-algebra `A'`, an `A`-algebra `B` and `a : A'`, the ring `B ⊗[A] A'[1/a]` is `(A' ⊗[A] B)[1/a]`,
as `B`-algebras.

This is `DCAG.EtaleCohomology.tensorLocalizationAwayEquiv` composed with
`Algebra.TensorProduct.commRight` and read as an equivalence of `B`-algebras rather than of
`A'[1/a]`-algebras. Both readings are needed in the finite case of property (B),
[Stacks, Tag 04DQ]: the ring argument produces a decomposition of `(A' ⊗[A] B)[1/a]`, while
`DCAG.EtaleCohomology.hasLocalDecompositionAt_of_algEquivPi` needs a decomposition of
`B ⊗[A] A₁` for the étale neighbourhood `A₁ = A'[1/a]` of the base, and it is the `B`-linearity
that makes the pieces subordinate to the covering. -/
noncomputable def tensorLocalizationAwayEquivLeft (A A' B : Type u) [CommRing A] [CommRing A']
    [CommRing B] [Algebra A A'] [Algebra A B] (a : A') :
    (B ⊗[A] Localization.Away a) ≃ₐ[B] Localization.Away (algebraMap A' (A' ⊗[A] B) a) :=
  AlgEquiv.ofRingEquiv
    (f := (Algebra.TensorProduct.commRight A B (Localization.Away a)).toRingEquiv.trans
      (tensorLocalizationAwayEquiv A A' B a).toRingEquiv)
    fun x => by
      change tensorLocalizationAwayEquiv A A' B a
        (Algebra.TensorProduct.commRight A B (Localization.Away a) (x ⊗ₜ[A] 1)) = _
      rw [Algebra.TensorProduct.commRight_tmul, tensorLocalizationAwayEquiv_one_tmul]
      rfl

end Shrink

end DCAG.EtaleCohomology

end
