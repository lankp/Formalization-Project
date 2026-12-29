/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineDescentDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Descent.EqualizerDescent
public import SchemeTheory.Descent.BigSiteColimits.AffineDescent
public import SchemeTheory.Descent.BigSiteColimits.CechAmitsur

/-!
# The descent datum carried by the sections over a covering object

Effectivity of flat descent takes as input a `Module.Descent.Datum`: a coaction which is counital
and coassociative.  A consumer arriving at one from a covering morphism `h : W ⟶ U` of a site does
not hold a coaction; what it holds is the restriction maps to a double self-product `V` of `W` over
`U`, a comparison identifying the sections over `V` with a base change of the sections over `W`,
and the same comparison one degree up on a triple self-product `V₃`.  This file turns that into a
descent datum, and then into the base-change comparison at `W` which Stacks 03DX asserts.

Two of the three fields of a descent datum are produced from restriction maps alone: counitality
from the diagonal `W ⟶ V`, which is a section of both projections, and coassociativity from the
equality `t₁₂ ≫ q₁ = t₁₃ ≫ q₁` of two of the projections of the triple self-product onto the
covering object.  Neither computes with tensor products.  The coaction itself is the one piece of
data: the comparison on the double overlap, read backwards.

The comparison and its degree-one companion are in turn determined by the base-change comparisons
over the two overlaps.  A comparison which carries `b ⊗ₜ n` to `v₁ b • (restriction of n along the
second projection)`, where `v₁` is the ring map of the first projection, is automatically
semilinear for the action of the coefficient ring of the covering object and carries `1 ⊗ₜ n` to a
restriction, so every remaining hypothesis of the datum becomes a composition of restriction maps.
What is left assumed is the three commutations of the triple self-product, the two factorisations
of the identity through the diagonal, the three identities between the ring maps, and the
semilinearity of restriction along each arrow.

The identification then runs through the descended module: it is the locus where the two
restrictions to `V` agree, which is the kernel of the degree-zero Čech differential, and the sheaf
axiom for the one-element covering `{h}` identifies that kernel with the image of restriction from
`U`.  Composing the two memberships is exactly the hypothesis `hmem` of
`Module.Descent.Datum.isBaseChange_of_mem_descended_iff`, so the conclusion is that the sections
over `W` are the base change of the sections over `U`.

## Main results

* `CategoryTheory.IsPullback.exists_diagonal`: the diagonal of a self-product, which is a section
  of both projections.
* `Module.Descent.mem_descended_iff_of_injective`: the descended module is the locus where two
  maps agree, for an injective comparison which is not assumed linear.
* `Module.Descent.exists_datum_of_comparison`: **a descent datum from a comparison on the double
  overlap, a retraction of it, and an injective comparison one degree up**, with the coaction
  characterised by the comparison, so that a later statement about the same coaction can be made.
* `Module.Descent.exists_baseChangeEquiv_of_comparison` and
  `Module.Descent.bijective_liftBaseChange_of_comparison`: **a map whose values are exactly the
  locus where the two comparisons agree exhibits the module as a base change**, in the two shapes
  a consumer of the base-change comparison uses.

## Implementation notes

The hypotheses about the two comparisons are stated in the implication form
`N.restrictₛₗ q₁.op n = e y → …` rather than with `e.symm`, because that is the form in which a
consumer proves them: it knows what restriction along a projection does to a pure tensor of the
comparison, not what the inverse comparison does to a section.

The comparisons are additive maps and the retraction is a bare function: none of the linearity of
`Module.Descent.mem_descended_iff_of_comparison`,
`Module.Descent.counit_coaction_of_retraction` or `Module.Descent.coassoc_of_comparison` is used
in their proofs, and dropping it is what lets a consumer pass the restriction maps of a presheaf
of modules directly.  Those are semilinear along five different ring maps, so there is no single
ring over which they could be read as linear maps, and the module structures over the ring of the
base which reading them as linear maps at all would need are not instances on the sections of a
presheaf of modules.  Only the coaction has to be linear, and `Module.Descent.Datum` asks for
that; it is where `hesm` is used.

`Module.Descent.mem_descended_iff_of_injective` is `Module.Descent.mem_descended_iff_of_comparison`
with the linearity of the comparison and of the two maps dropped, which is a different statement
rather than a duplicate: the comparison of a module of sections over an overlap is semilinear and
not linear, so the linear form does not apply to it.

`Module.Flat` is used only where effectivity of descent is; the datum itself needs no flatness,
and no object is assumed affine or quasi-compact anywhere in the file.

**One covering morphism or a covering family.**  The engine
`Module.Descent.exists_datum_of_comparison` is stated for arbitrary `N₂` and `N₃`, with no
presheaf and no overlap among its data, and that is deliberate: a covering family `{Yᵢ ⟶ U}` is
handled by taking `B` to be the product `∀ i, Bᵢ` of the coefficient rings, `N` the product of the
sections over the members, `N₂` the product of the sections over the fibre products of pairs and
`N₃` the product of the sections over the fibre products of triples, exactly as
`PresheafOfModules.exists_amitsurDiff₀_data` handles the sheaf condition one degree down.  No
coproduct inside the site is formed, which is what makes this route available at all: a disjoint
union of members carries no morphism to the object covered.  The statements in the
`PresheafOfModules` namespace below are the one-element specialisation, where `N₂` and `N₃` are
the sections over a double and a triple self-product of a single covering morphism; they are the
form in which the triple self-product of
`AlgebraicGeometry.FibredSite.exists_affine_triple_self_product` is consumed, and they do not
restrict the engine.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Opposite TensorProduct

universe y z v u

namespace CategoryTheory.IsPullback

/-- **The diagonal of a self-product.**  A fibre product square of a morphism with itself has a
section of both projections, namely the morphism the universal property produces from the identity
and the identity. -/
theorem exists_diagonal {C : Type u} [Category.{v} C] {U W V : C} {h : W ⟶ U} {q₁ q₂ : V ⟶ W}
    (hV : IsPullback q₁ q₂ h h) : ∃ δ : W ⟶ V, δ ≫ q₁ = 𝟙 W ∧ δ ≫ q₂ = 𝟙 W :=
  ⟨hV.lift (𝟙 W) (𝟙 W) rfl, hV.lift_fst _ _ _, hV.lift_snd _ _ _⟩

end CategoryTheory.IsPullback

namespace Module.Descent

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
variable {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

/-- **The descended module is the locus where two maps out of `N` agree**, for an injective
comparison which identifies them with the coaction and with `n ↦ 1 ⊗ₜ n`.

This is `Module.Descent.mem_descended_iff_of_comparison` with the linearity of the comparison and
of the two maps dropped, none of it being used: the comparison identifying the sections of a
presheaf of modules over a double overlap with a base change is semilinear along the ring map of a
projection, not linear over the ring of the base, so the linear form does not apply to it. -/
theorem mem_descended_iff_of_injective {N₂ : Type*} (d : Datum A B N)
    (e : B ⊗[A] N → N₂) (he : Function.Injective e) (p q : N → N₂)
    (hp : ∀ n, p n = e (d.coaction n)) (hq : ∀ n, q n = e ((1 : B) ⊗ₜ[A] n)) {n : N} :
    n ∈ d.descended ↔ p n = q n := by
  rw [Datum.mem_descended_iff, hp, hq]
  exact ⟨fun h => congrArg e h, fun h => he h⟩

/-- **A descent datum from a comparison on the double overlap, a retraction of it, and an
injective comparison on the triple overlap.**

Let `e` identify `B ⊗[A] N` additively with a group `N₂`, let `p : N →+ N₂` be a second map which
`hesm` says is compatible with the action of `B` through `e`, let `r` be a retraction of `p`
carrying `e` to the counit, and let `e₃` inject `B ⊗[A] (B ⊗[A] N)` into a group `N₃` in such a way
that two maps `u`, `v` out of `N₂` describe its two values of interest.  If `u` and `v` agree on
the values of `p`, then `N` carries a descent datum whose coaction is `p` read backwards through
`e`.

For the sections of a presheaf of modules on a covering morphism `h : W ⟶ U`, `N₂` and `N₃` are
the sections over a double and a triple self-product of `W` over `U`, `p` is restriction along the
first projection, `r` is restriction along the diagonal, and `u`, `v` are restrictions along two
of the three projections of the triple self-product; the last hypothesis is then functoriality of
restriction along one commutation.  See
`PresheafOfModules.exists_datum_of_restriction`. -/
theorem exists_datum_of_comparison {N₂ N₃ : Type*} [AddCommGroup N₂] [AddCommGroup N₃]
    (e : B ⊗[A] N ≃+ N₂) (p : N →+ N₂)
    (hesm : ∀ (b : B) (n : N) (y : B ⊗[A] N), p n = e y → p (b • n) = e (b • y))
    (r : N₂ → N) (hrp : ∀ n, r (p n) = n)
    (hre : ∀ x, r (e x) = counit A B N x)
    (e₃ : B ⊗[A] (B ⊗[A] N) →+ N₃) (he₃ : Function.Injective e₃)
    (u v : N₂ →+ N₃)
    (hu : ∀ (b : B) (n : N) (y : B ⊗[A] N), p n = e y →
      e₃ (b ⊗ₜ[A] y) = u (e (b ⊗ₜ[A] n)))
    (hv : ∀ (b : B) (n : N), e₃ (b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] n)) = v (e (b ⊗ₜ[A] n)))
    (huv : ∀ n, u (p n) = v (p n)) :
    ∃ d : Datum A B N, ∀ n, e (d.coaction n) = p n := by
  let c : N →ₗ[B] B ⊗[A] N :=
    { toFun := fun n => e.symm (p n)
      map_add' := fun n n' => by rw [map_add, map_add]
      map_smul' := fun b n => by
        refine e.injective ?_
        rw [e.apply_symm_apply]
        exact hesm b n (e.symm (p n)) (e.apply_symm_apply (p n)).symm }
  have hc : ∀ n, p n = e (c n) := fun n => (e.apply_symm_apply (p n)).symm
  have hl : ∀ (L : N →ₗ[A] B ⊗[A] N) (w : N₂ →+ N₃),
      (∀ (b : B) (n : N), e₃ (b ⊗ₜ[A] L n) = w (e (b ⊗ₜ[A] n))) →
      ∀ x : B ⊗[A] N, e₃ (AlgebraTensorModule.lTensor B B L x) = w (e x) := fun L w hL x => by
    induction x with
    | tmul b n => rw [AlgebraTensorModule.lTensor_tmul]; exact hL b n
    | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]
  have hlu := hl (c.restrictScalars A) u fun b n => hu b n (c n) (hc n)
  have hlv := hl (TensorProduct.mk A B N 1) v hv
  exact ⟨{ coaction := c
           counit_coaction := fun n => by rw [← hre, ← hc, hrp]
           coassoc := fun n => he₃ (by rw [hlu, hlv, ← hc, huv]) },
    fun n => (hc n).symm⟩

section Flat

variable {M N₂ : Type*} [AddCommGroup M] [Module A M] [Module.Flat A B]

/-- `Module.Descent.exists_baseChangeEquiv_of_comparison` as bijectivity of the base change of
`ρ`, which is the shape in which the base-change comparison of a module of sections is stated. -/
theorem bijective_liftBaseChange_of_comparison (d : Datum A B N)
    (e : B ⊗[A] N → N₂) (he : Function.Injective e) (p q : N → N₂)
    (hp : ∀ n, p n = e (d.coaction n)) (hq : ∀ n, q n = e ((1 : B) ⊗ₜ[A] n))
    (ρ : M →ₗ[A] N) (hinj : Function.Injective ρ)
    (hmem : ∀ n : N, p n = q n ↔ n ∈ LinearMap.range ρ) :
    Function.Bijective (ρ.liftBaseChange B) :=
  d.bijective_liftBaseChange_of_mem_descended_iff ρ hinj
    fun n => (mem_descended_iff_of_injective A B d e he p q hp hq).trans (hmem n)

end Flat

end Module.Descent

end
