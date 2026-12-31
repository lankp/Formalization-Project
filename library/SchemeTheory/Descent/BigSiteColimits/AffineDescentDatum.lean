/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineDescentDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CommutativeAlgebra.Descent.EqualizerDescent

/-!
# Descent data from sections over a covering

## Main results

* `CategoryTheory.IsPullback.exists_diagonal`: the diagonal of a self-product.
* `Module.Descent.exists_datum_of_comparison`: a descent datum on `N` from an isomorphism of
  `B ⊗[A] N` with a second group and an injection of `B ⊗[A] B ⊗[A] N` into a third one.
* `Module.Descent.bijective_liftBaseChange_of_comparison`: `N` is the base change of `M` if `M` is
  the set of elements on which two maps from `N` agree.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Opposite TensorProduct

universe y z v u

namespace CategoryTheory.IsPullback

/-- The fibre product of a morphism with itself has a diagonal, which is a section of both
projections. -/
theorem exists_diagonal {C : Type u} [Category.{v} C] {U W V : C} {h : W ⟶ U} {q₁ q₂ : V ⟶ W}
    (hV : IsPullback q₁ q₂ h h) : ∃ δ : W ⟶ V, δ ≫ q₁ = 𝟙 W ∧ δ ≫ q₂ = 𝟙 W :=
  ⟨hV.lift (𝟙 W) (𝟙 W) rfl, hV.lift_fst _ _ _, hV.lift_snd _ _ _⟩

end CategoryTheory.IsPullback

namespace Module.Descent

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
variable {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

/-- Let `e` be an injective map from `B ⊗[A] N`. An element `n` lies in the descended module of a
descent datum if and only if the images of `n` under `e ∘ coaction` and `n ↦ e (1 ⊗ n)` are
equal. -/
theorem mem_descended_iff_of_injective {N₂ : Type*} (d : Datum A B N)
    (e : B ⊗[A] N → N₂) (he : Function.Injective e) (p q : N → N₂)
    (hp : ∀ n, p n = e (d.coaction n)) (hq : ∀ n, q n = e ((1 : B) ⊗ₜ[A] n)) {n : N} :
    n ∈ d.descended ↔ p n = q n := by
  rw [Datum.mem_descended_iff, hp, hq]
  exact ⟨fun h ↦ congrArg e h, fun h ↦ he h⟩

/-- Let `e : B ⊗[A] N ≃ N₂` be an isomorphism of groups, `p : N → N₂` a map that is `B`-linear
through `e`, `r` a retraction of `p` that is the counit through `e`, and `e₃` an injection of
`B ⊗[A] B ⊗[A] N` into `N₃`. If the two maps `u` and `v` from `N₂` to `N₃` that describe the two
sides of coassociativity agree on the image of `p`, then `e⁻¹ ∘ p` is the coaction of a descent
datum on `N`. -/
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
    { toFun := fun n ↦ e.symm (p n)
      map_add' := fun n n' ↦ by rw [map_add, map_add]
      map_smul' := fun b n ↦ by
        refine e.injective ?_
        rw [e.apply_symm_apply]
        exact hesm b n (e.symm (p n)) (e.apply_symm_apply (p n)).symm }
  have hc : ∀ n, p n = e (c n) := fun n ↦ (e.apply_symm_apply (p n)).symm
  have hl : ∀ (L : N →ₗ[A] B ⊗[A] N) (w : N₂ →+ N₃),
      (∀ (b : B) (n : N), e₃ (b ⊗ₜ[A] L n) = w (e (b ⊗ₜ[A] n))) →
      ∀ x : B ⊗[A] N, e₃ (AlgebraTensorModule.lTensor B B L x) = w (e x) := fun L w hL x ↦ by
    induction x with
    | tmul b n => rw [AlgebraTensorModule.lTensor_tmul]; exact hL b n
    | add x x' hx hx' => rw [map_add, map_add, hx, hx', map_add, map_add]
  have hlu := hl (c.restrictScalars A) u fun b n ↦ hu b n (c n) (hc n)
  have hlv := hl (TensorProduct.mk A B N 1) v hv
  exact ⟨{ coaction := c
           counit_coaction := fun n ↦ by rw [← hre, ← hc, hrp]
           coassoc := fun n ↦ he₃ (by rw [hlu, hlv, ← hc, huv]) },
    fun n ↦ (hc n).symm⟩

section Flat

variable {M N₂ : Type*} [AddCommGroup M] [Module A M] [Module.Flat A B]

/-- Let `B` be flat over `A`, `d` a descent datum on `N`, and `ρ : M → N` an injective `A`-linear
map whose image is the set where the two maps `p` and `q` given by `d` agree. Then `B ⊗[A] M → N` is
bijective. -/
theorem bijective_liftBaseChange_of_comparison (d : Datum A B N)
    (e : B ⊗[A] N → N₂) (he : Function.Injective e) (p q : N → N₂)
    (hp : ∀ n, p n = e (d.coaction n)) (hq : ∀ n, q n = e ((1 : B) ⊗ₜ[A] n))
    (ρ : M →ₗ[A] N) (hinj : Function.Injective ρ)
    (hmem : ∀ n : N, p n = q n ↔ n ∈ LinearMap.range ρ) :
    Function.Bijective (ρ.liftBaseChange B) :=
  d.bijective_liftBaseChange_of_mem_descended_iff ρ hinj
    fun n ↦ (mem_descended_iff_of_injective A B d e he p q hp hq).trans (hmem n)

end Flat

end Module.Descent
