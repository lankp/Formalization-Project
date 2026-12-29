/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Idempotent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.Tactic.LinearCombination

@[expose] public section

universe u v

/-
# Problem Description

Stacks Tag 0C2A, Lemma 15.110.3 ("Branches of the completion", More on Algebra).

All rings are commutative with unit, and ring maps preserve the unit.

Statement. Let `A` be a ring and let `I ⊆ A` be a finitely generated ideal. Let `A → C`
be a ring map such that for all `f ∈ I` the ring map `A_f → C_f` is localization at an
idempotent. Then there exists a surjective ring map `A → C'` such that for all `f ∈ I`
the canonical ring map `A_f → (C × C')_f` is an isomorphism.

Here, for an `A`-algebra `C` and `f ∈ A`, the localization `C_f = C ⊗_A A_f` is `C` with
the image of `f` inverted, an `A_f`-algebra in the evident way; and `C × C'` is the
product ring, an `A`-algebra via `a ↦ (image of a in C, image of a in C')`.
-/

-- Background and context (as comments):
--
-- Definition 1 (Localization at an element). For a ring `A` and `f ∈ A`, the
-- localization `A_f = A[1/f]` inverts `f`. For an `A`-algebra `C`, the localization
-- `C_f = C ⊗_A A_f` is `C` with the image of `f` inverted. We model `A_f` and `C_f`
-- by Mathlib's concrete localizations `Localization.Away f` and
-- `Localization.Away (algebraMap A C f)` (these satisfy the universal property
-- `IsLocalization.Away`). The induced map `A_f → C_f` is `IsLocalization.Away.map`.
--
-- Definition 2 (Idempotent). `e` is idempotent if `e^2 = e`; in Mathlib this is
-- `IsIdempotentElem e`, i.e. `e * e = e`.
--
-- Definition 3 (Localization at an idempotent). For an idempotent `e` of `B`, the
-- localization `B_e = B[1/e]`. Since `e` is idempotent, `B → B_e` is surjective with
-- kernel `(1 - e)·B`, and `B_e ≅ B/(1-e)B`. Equivalently `B_e` is the localization of
-- `B` away from `e`, captured by `IsLocalization.Away e B_e`.
--
-- Definition 4 (A ring map "is localization at an idempotent"). A ring map
-- `φ : B → D` is localization at an idempotent if there is an idempotent `e ∈ B` and a
-- `B`-algebra isomorphism `D ≅ B_e`. Equivalently (giving `D` the `B`-algebra structure
-- induced by `φ`), `D` is the localization of `B` away from `e`, i.e.
-- `IsLocalization.Away e D` holds for that algebra structure. This is exactly the bridge
-- provided by `IsLocalization.away_of_isIdempotentElem`.

-- Proof sketch of `exists_surjective_bijective_away_prod` (decomposition into named sub-lemmas).
--
-- The proof follows the Stacks 0C2A argument. Fix finitely many generators
-- `f₁,…,f_r` of `I` (from `hI : I.FG`). The plan:
--
--   (Step B) Localization commutes with the finite product `C × C'`: the
--     canonical map `(C × C')_f → C_f × C'_f` is bijective. (Lemma
--     `IsLocalization.Away.prod` below; Mathlib has no product-localization
--     lemma, so this is built by hand from the `IsLocalization.Away` universal
--     property.)
--
--   (Step C) There is a surjection `A → C'` (a quotient `A ⧸ J`) such that for
--     EACH generator `fᵢ` the canonical map `A_{fᵢ} → (C × C')_{fᵢ}` is
--     bijective. Concretely: `h fᵢ` + `RingHom.isLocalizationAtIdempotent_iff` gives an
--     idempotent `eᵢ ∈ A_{fᵢ}` with `C_{fᵢ} ≅ (A_{fᵢ})_{eᵢ}`. Lift
--     `eᵢ = aᵢ/fᵢ^{nᵢ}` to `aᵢ ∈ A`, set `J = (a₁,…,a_r)` (suitably normalized),
--     `C' = A ⧸ J`; then `C'_{fᵢ} ≅ (A_{fᵢ})_{1-eᵢ}` is the complementary factor,
--     and `(C × C')_{fᵢ} ≅ (A_{fᵢ})_{eᵢ} × (A_{fᵢ})_{1-eᵢ} ≅ A_{fᵢ}` with the
--     canonical map the iso. (Lemma
--     `RingHom.IsLocalizationAtIdempotent.exists_complementary_quotient` below.)
--
--   (Step D / glue) For ANY `f ∈ I`, the generators `f₁,…,f_r` generate the unit
--     ideal of `A_f`, so a map of `A_f`-modules is bijective iff it is bijective
--     after further localizing at each `fᵢ`. The map `A_f → (C × C')_f`, further
--     localized at `fᵢ`, is `A_{fᵢ} → (C × C')_{fᵢ}` (localization-localization,
--     `IsLocalization.Away.mul`), which is bijective by Step C. Hence
--     `A_f → (C × C')_f` is bijective. (Lemma
--     `IsLocalization.Away.map_bijective_of_bijective_at_generators` below; uses
--     `bijective_of_isLocalized_span`, Stacks 00EO.)

/- **Idempotent Gluing Lemma (the analytic crux of Stacks Tag 0C2A).**
The locally-defined complementary idempotents glue to a single global ideal.
Concretely: under the hypotheses of `exists_surjective_bijective_away_prod`, there is a *single*
  ideal
`J ⊆ A` such that for every generator `f ∈ s` and every idempotent `e ∈ A_f`
presenting `C_f` (i.e. with `IsLocalization.Away e C_f` for the induced algebra
structure — such `e` is unique, being the characteristic idempotent of the
open-closed decomposition `Spec C_f ↪ Spec A_f`), the extension of `J` to `A_f`
is exactly the principal ideal `(e)`.

This is the substance of Stacks 0C2A: the idempotents `e_f ∈ A_f` agree on the
overlaps `A_{fg}` (by uniqueness of the idempotent presentation of the FIXED map
`A_{fg} → C_{fg}`, since `e_f` and `e_g` both cut out `Spec C_{fg}`), hence by the
sheaf condition for the structure sheaf on the affine cover `{D(f)}_{f∈s}` they
glue to a global section, producing the required `J`. A key bridge is
`IsLocalization.ker_map`, giving `ker(A_f → C_f) = K·A_f` with
`K = RingHom.ker (algebraMap A C)` a *single global* ideal; combined with
`RingHom.isLocalizationAtIdempotent_iff` this gives `(1 - e_f) = K·A_f` for every `f`, so
the *complementary* family is already globally given by `K` — the remaining task
is producing the global `J` with `J·A_f = (e_f)` (the annihilator side), which
requires the overlap-uniqueness/gluing argument above. -/

/-- In a localization away from an idempotent `e`, the image of `e` is `1`. -/
theorem IsLocalization.Away.algebraMap_eq_one_of_isIdempotentElem {S T : Type*} [CommRing S]
    [CommRing T] [Algebra S T] {e : S} (he : IsIdempotentElem e) [IsLocalization.Away e T] :
    algebraMap S T e = 1 :=
  (IsLocalization.Away.algebraMap_isUnit e).mul_eq_left.mp (by rw [← map_mul, he])
