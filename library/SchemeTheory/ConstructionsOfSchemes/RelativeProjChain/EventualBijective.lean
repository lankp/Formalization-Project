/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjChain/EventualBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective

/-!
# Graded homomorphisms bijective in all large degrees

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings whose map `𝒜 d → ℬ d` on
homogeneous components is bijective for all sufficiently large `d`. This file proves the three
assertions of Stacks 07ZE: the domain of definition `U(ψ)` is all of `Proj ℬ`, the induced
morphism `U(ψ) ⟶ Proj 𝒜` is an isomorphism, and Tag 01MY's comparison map `θ n` on the `n`-th
twist is an isomorphism for every `n : ℤ`.

Only eventual bijectivity is assumed, never generation in degree one; this is what distinguishes
07ZE from Stacks 01N1, whose third assertion
(`DCAG.AlgebraicGeometry.ProjTwistMono.isIso_projMapData_twistMap`) does assume generation in
degree one and is therefore not available here.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjChain.injective_awayMap_of_eventually_bijective` and
  `isIso_ofHom_awayMap_of_eventually_bijective`: the induced map
  `𝒜_{(f)} → ℬ_{(ψ f)}` of degree-zero homogeneous localizations is bijective for every
  homogeneous `f` of positive degree.
* `DCAG.AlgebraicGeometry.RelativeProjChain.mapDomain_eq_top_of_eventually_bijective`:
  **assertion (1)**, `U(ψ) = Proj ℬ`.
* `DCAG.AlgebraicGeometry.RelativeProjChain.isIso_mapHom_of_eventually_bijective` and
  `isIso_projMapData_hom_of_eventually_bijective`: **assertion (2)**, the induced morphism of
  schemes is an isomorphism.

## The route

Assertion (1) is Stacks 01N1's first assertion, which needs only eventual surjectivity.

Assertion (2) is local at the target. Over a standard open `D₊(f)` with `f` homogeneous of
positive degree the morphism is, up to canonical isomorphisms, `Spec` of the map
`𝒜_{(f)} → ℬ_{(ψ f)}`
(`DCAG.AlgebraicGeometry.RelativeProjChain.morphismRestrict_mapHom_eq`), so it suffices that
that ring map is bijective. Surjectivity is `surjective_awayMap_of_eventually_surjective`;
injectivity is proved here, by clearing denominators: two fractions `a / f^k` and `b / f^l` with
equal images agree after multiplying by a large power of `f`, and injectivity in the resulting
large degree is the hypothesis.

Assertion (3) combines an epimorphism with a monomorphism. `θ n` is an epimorphism with no
generation hypothesis, by Stacks 01N0
(`DCAG.AlgebraicGeometry.ProjTwistEpi.epi_projMapData_twistMap_of_eventually_surjective`). For
the monomorphism, `θ n` is by construction the inverse adjoint transpose of its adjoint form
`DCAG.AlgebraicGeometry.ProjTwistCompare.twistPushforwardMap`, whose sections are *concrete*:
over `U` it sends a family of homogeneous fractions `(a_x)` to `(ψ a / ψ s)`. So the monomorphism
is proved on the adjoint form, where it is the statement that a section killed fibrewise by `ψ`
vanishes, and transported across the adjunction by
`DCAG.AlgebraicGeometry.ProjTwistTheta.unit_comp_map_twistMap` — legitimate because assertion
(2) makes the unit of the pullback–pushforward adjunction an isomorphism.

## Implementation notes

The fibrewise vanishing step, `mk_eq_zero_of_map_mk_eq_zero`, is the only place eventual
bijectivity is used for assertion (3), and it is pure commutative algebra: if `ψ m` dies in the
localization of `B` at a homogeneous prime `y`, then some `b ∉ y` kills it, hence so does a
homogeneous component `c` of `b`; multiplying `c` by a power of a positive-degree element omitted
by `y` lifts it to an element `v` of `A` of arbitrarily large degree, which is omitted by the
contracted prime and kills `m` because `ψ (v * m) = 0` in a degree where `ψ` is injective.

Working through the adjoint form, rather than through `θ n` itself, is what keeps this file free
of the tensor-product machinery of Tag 01CD: the alternative — testing `θ n` on global sections
attached to homogeneous elements — needs the comparison between the pullback of a tensor product
and the tensor product of the pullbacks in order to multiply a section by the degree-section of a
denominator, and the multiplicativity of `θ`.

Both rings live in the single universe `u`, forced because `Proj ℬ ⟶ Proj 𝒜` must be a morphism
of `Scheme.{u}`; the two `SetLike` carriers are independent.

## References

* [Stacks Project, Tag 07ZE](https://stacks.math.columbia.edu/tag/07ZE)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousLocalization TopologicalSpace CategoryTheory Filter Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare DCAG.AlgebraicGeometry.ProjTwistTheta

namespace DCAG.AlgebraicGeometry.RelativeProjChain

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-! ### The maps of degree-zero homogeneous localizations -/

/-- **A graded homomorphism bijective in all large degrees is injective on degree-zero
homogeneous localizations.** Two fractions with the same denominator `f^•` and equal images are
equal after multiplying numerators by a power of `f` large enough that the hypothesis applies in
the resulting degree. -/
public theorem injective_awayMap_of_eventually_bijective (ψ : 𝒜 →+*ᵍ ℬ) {N : ℕ}
    (hN : ∀ d, N ≤ d → Function.Bijective (GradedRingHom.gradedAddHom ψ d))
    {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) :
    Function.Injective (Away.map ψ f) := by
  intro x y hxy
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf x
  obtain ⟨l, b, hb, rfl⟩ := Away.mk_surjective 𝒜 hf y
  apply HomogeneousLocalization.val_injective
  have hval := congrArg HomogeneousLocalization.val hxy
  simp only [Away.map_mk, Away.val_mk] at hval
  rw [Localization.mk_eq_mk'] at hval
  obtain ⟨c, hc⟩ := (IsLocalization.eq (S := Localization.Away (ψ f))).mp hval
  obtain ⟨j, hj⟩ := c.2
  rw [← hj] at hc
  have hone : 1 ≤ d := hd
  have hm : N ≤ (j + N + l + k) * d := by nlinarith
  have hmem : ∀ p q : ℕ, ∀ c : A, c ∈ 𝒜 (p * d) →
      f ^ (j + N) * (f ^ q * c) ∈ 𝒜 ((j + N + q + p) * d) := fun p q c hc => by
    simpa [nsmul_eq_mul, Nat.add_mul, add_assoc, add_comm, add_left_comm, mul_assoc] using
      SetLike.mul_mem_graded (SetLike.pow_mem_graded (j + N) hf)
        (SetLike.mul_mem_graded (SetLike.pow_mem_graded q hf) hc)
  have hu := hmem k l a ha
  have hv := hmem l k b hb
  have himg : ψ (f ^ (j + N) * (f ^ l * a)) = ψ (f ^ (j + N) * (f ^ k * b)) := by
    simpa [map_mul, pow_add, mul_assoc, mul_left_comm, mul_comm] using
      congrArg (fun z : B => (ψ f) ^ N * z) hc
  have hsub : (⟨f ^ (j + N) * (f ^ l * a), hu⟩ : 𝒜 ((j + N + l + k) * d)) =
      ⟨f ^ (j + N) * (f ^ k * b), by rwa [add_right_comm]⟩ :=
    (hN _ hm).injective (Subtype.ext himg)
  let pk : Submonoid.powers f := ⟨f ^ k, ⟨k, rfl⟩⟩
  let pl : Submonoid.powers f := ⟨f ^ l, ⟨l, rfl⟩⟩
  have hloc : Localization.mk a pk = Localization.mk b pl := by
    rw [Localization.mk_eq_mk']
    refine (IsLocalization.eq (S := Localization.Away f)).2 ⟨⟨f ^ (j + N), j + N, rfl⟩, ?_⟩
    simpa [pk, pl, mul_assoc, mul_left_comm, mul_comm] using congrArg Subtype.val hsub
  simpa [Away.val_mk, pk, pl] using hloc

/-- **The map of degree-zero homogeneous localizations is an isomorphism of rings** when `ψ` is
bijective in all large degrees and `f` is homogeneous of positive degree. -/
public theorem isIso_ofHom_awayMap_of_eventually_bijective (ψ : 𝒜 →+*ᵍ ℬ) {N : ℕ}
    (hN : ∀ d, N ≤ d → Function.Bijective (GradedRingHom.gradedAddHom ψ d))
    {d : ℕ} (hd : 0 < d) {f : A} (hf : f ∈ 𝒜 d) :
    IsIso (CommRingCat.ofHom (Away.map ψ f)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨injective_awayMap_of_eventually_bijective 𝒜 ℬ ψ hN hd hf,
    surjective_awayMap_of_eventually_surjective 𝒜 ℬ ψ
      (fun e he => (hN e he).surjective) hd hf⟩

/-! ### Assertion (1): the domain of definition is everything -/

omit [GradedRing 𝒜] in
/-- **Stacks 07ZE (1)**: a graded homomorphism bijective in all large degrees is defined on all
of `Proj ℬ`. Only surjectivity is used, so this is Stacks 01N1's first assertion. -/
@[stacks 07ZE "part (1), the domain is all of Proj B"]
public theorem mapDomain_eq_top_of_eventually_bijective (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : ∀ᶠ d : ℕ in atTop, Function.Bijective (GradedRingHom.gradedAddHom ψ d)) :
    mapDomain 𝒜 ℬ ψ = ⊤ :=
  mapDomain_eq_top_of_eventually_surjective 𝒜 ℬ ψ (hψ.mono fun _ h => h.surjective)

/-! ### Assertion (2): the induced morphism of schemes is an isomorphism -/

/-- **Stacks 07ZE (2)**: a graded homomorphism bijective in all large degrees induces an
isomorphism `U(ψ) ⟶ Proj 𝒜`.

Being an isomorphism is local at the target, and over the standard open `D₊(f)` the morphism is
`Spec` of the isomorphism `𝒜_{(f)} → ℬ_{(ψ f)}` up to canonical isomorphisms. -/
public theorem isIso_mapHom_of_eventually_bijective (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : ∀ᶠ d : ℕ in atTop, Function.Bijective (GradedRingHom.gradedAddHom ψ d)) :
    IsIso (mapHom 𝒜 ℬ ψ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hψ
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) fun x => ?_
  obtain ⟨d, f, hd, hf, hfx⟩ := exists_homogeneous_pos_notMem 𝒜 x
  refine ⟨Proj.basicOpen 𝒜 f, (Proj.mem_basicOpen 𝒜 f x).mpr hfx, ?_⟩
  have : IsIso (CommRingCat.ofHom (Away.map ψ f)) :=
    isIso_ofHom_awayMap_of_eventually_bijective 𝒜 ℬ ψ hN hd hf
  rw [MorphismProperty.isomorphisms.iff, morphismRestrict_mapHom_eq 𝒜 ℬ ψ hd hf]
  infer_instance

end DCAG.AlgebraicGeometry.RelativeProjChain

end
