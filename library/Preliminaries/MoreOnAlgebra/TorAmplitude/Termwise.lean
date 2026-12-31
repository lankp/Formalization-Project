/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/Termwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.LocalRing.Module

/-!
# Termwise Tor amplitude and flatness of a cokernel

Let `K` be a cochain complex of modules over a commutative ring `R`.  It has *termwise* Tor
amplitude in `[a, b]` if `H^i(K ⊗ M) = 0` for every `R`-module `M` and every `i ∉ [a, b]`, where
`K ⊗ M` is the termwise tensor product.

## Main definitions

* `DCAG.TorAmplitude.Termwise.tensorComplex`: the termwise tensor product complex `K ⊗ M`,
  with terms `K^n ⊗ M`
  and differentials `d_K^n ⊗ id`.
* `DCAG.TorAmplitude.Termwise.IsComplexOfFlats`: every term of `K` is a flat `R`-module.
* `DCAG.TorAmplitude.Termwise.HasTorAmplitudeIn`: the termwise Tor-amplitude condition
  described above.

## Main results

* `DCAG.TorAmplitude.Termwise.cokernel_flat_of_termwise_torAmplitude`: a complex of flat
  modules satisfying the
  termwise condition for `[a, b]` has flat `Coker(d_K^{a-1}) = K^a / Im(d_K^{a-1})`, modelled by
  the categorical `cokernel (K.d (a - 1) a)`.
* `DCAG.TorAmplitude.Termwise.rTensor_range_subtype_injective_of_exact`: middle exactness of
  a tensored
  two-step complex makes `range g ⊗ M → B ⊗ M` injective.

## References

* [Stacks Project, Tag 00M5](https://stacks.math.columbia.edu/tag/00M5)
* [Stacks Project, Tag 0652](https://stacks.math.columbia.edu/tag/0652)
* [Stacks Project, Tag 0653](https://stacks.math.columbia.edu/tag/0653)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

namespace DCAG.TorAmplitude.Termwise

variable {R : Type*} [CommRing R]

/-- The termwise derived tensor product of a bounded above complex of flat modules
`K` with a module `M`: the complex with terms `K^n ⊗ M` and differentials
`d_K^n ⊗ id`. For a bounded above complex of flat modules this represents
`K ⊗^L M`. -/
noncomputable def tensorComplex (K : CochainComplex (ModuleCat R) ℤ) (M : ModuleCat R) :
    CochainComplex (ModuleCat R) ℤ :=
  ((tensorRight M).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- The `n`-th term of the termwise tensor product complex is `K^n ⊗ M`. -/
@[simp] theorem tensorComplex_X (K : CochainComplex (ModuleCat R) ℤ) (M : ModuleCat R) (n : ℤ) :
    (tensorComplex K M).X n = K.X n ⊗ M := rfl

/-- The differentials of the termwise tensor product complex are `d_K^n ⊗ id`. -/
@[simp] theorem tensorComplex_d (K : CochainComplex (ModuleCat R) ℤ) (M : ModuleCat R) (i j : ℤ) :
    (tensorComplex K M).d i j = K.d i j ▷ M := rfl

/-- A cochain complex `K` is a *complex of flat `R`-modules* if `K^n` is a flat
`R`-module for every `n`. -/
def IsComplexOfFlats (K : CochainComplex (ModuleCat R) ℤ) : Prop :=
  ∀ n : ℤ, Module.Flat R (K.X n)

/-- The *termwise* Tor-amplitude condition: `H^i(K ⊗ M) = 0` for every `R`-module `M` and every
integer `i ∉ [a, b]` (i.e. `i < a` or `b < i`), where `K ⊗ M` is the termwise tensor product
complex `tensorComplex K M`. -/
def HasTorAmplitudeIn (K : CochainComplex (ModuleCat R) ℤ) (a b : ℤ) : Prop :=
  ∀ (M : ModuleCat R) (i : ℤ), (i < a ∨ b < i) → IsZero ((tensorComplex K M).homology i)

/-- Let `f : A →ₗ B` and `g : B →ₗ D` with `g ∘ f = 0`.  If `A ⊗ M → B ⊗ M → D ⊗ M` is exact, then
`(range g) ⊗ M → D ⊗ M` is injective. -/
theorem rTensor_range_subtype_injective_of_exact
    {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module R A] [Module R B] [Module R D]
    (f : A →ₗ[R] B) (g : B →ₗ[R] D) (hfg : g ∘ₗ f = 0)
    (M : Type*) [AddCommGroup M] [Module R M]
    (hexact : Function.Exact (LinearMap.rTensor M f) (LinearMap.rTensor M g)) :
    Function.Injective (LinearMap.rTensor M (LinearMap.range g).subtype) := by
  set g' : B →ₗ[R] LinearMap.range g := g.rangeRestrict
  have hgcomp : (LinearMap.range g).subtype ∘ₗ g' = g :=
    LinearMap.subtype_comp_codRestrict g g.range (LinearMap.mem_range_self g)
  have hg'f : g' ∘ₗ f = 0 :=
    LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun hfg x)
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  obtain ⟨η, rfl⟩ := LinearMap.rTensor_surjective M g.surjective_rangeRestrict ξ
  have hg0 : LinearMap.rTensor M g η = 0 := by
    rw [← hgcomp, LinearMap.rTensor_comp]
    exact hξ
  obtain ⟨θ, hθ⟩ := (hexact η).mp hg0
  rw [← hθ, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hg'f]
  simp

/-- Let `Z` be a submodule of a flat module `D`.  If `Z ⊗ M → D ⊗ M` is injective for every module
`M`, then `D ⧸ Z` is flat ([stacks 00M5]). -/
theorem flat_quotient_of_rTensor_subtype_injective.{u, w}
    {R : Type u} [CommRing R] {D : Type w} [AddCommGroup D] [Module R D]
    (Z : Submodule R D) [Module.Flat R D]
    (hinj : ∀ (M : Type (max u w)) [AddCommGroup M] [Module R M],
      Function.Injective (LinearMap.rTensor M Z.subtype)) :
    Module.Flat R (D ⧸ Z) := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ α hα
  exact lTensor_injective_of_exact_of_exact_of_rTensor_injective
    (LinearMap.exact_subtype_mkQ Z)
    (Submodule.mkQ_surjective Z)
    (LinearMap.exact_map_mkQ_range α)
    (Submodule.mkQ_surjective (LinearMap.range α))
    (hinj (N' ⧸ LinearMap.range α))
    (Module.Flat.lTensor_preserves_injective_linearMap α hα)

/-- The flat-cokernel argument from the *termwise* Tor-amplitude condition. Let `a b : ℤ` and
let `K` be a cochain complex of flat `R`-modules such that `H^i(K ⊗ M) = 0` for every
`R`-module `M` and every `i ∉ [a, b]`. Then `Coker(d_K^(a-1)) = K^a / Im(d_K^(a-1))` is a flat
`R`-module. -/
theorem cokernel_flat_of_termwise_torAmplitude
    (K : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    (hflat : IsComplexOfFlats K)
    (htor : HasTorAmplitudeIn K a b) :
    Module.Flat R (cokernel (K.d (a - 1) a) : ModuleCat R) := by
  set g : (K.X (a - 1) : Type _) →ₗ[R] (K.X a : Type _) := (K.d (a - 1) a).hom with hg
  have hKa : Module.Flat R (K.X a : Type _) := hflat a
  have hinj : ∀ (M : Type _) [AddCommGroup M] [Module R M],
      Function.Injective (LinearMap.rTensor M (LinearMap.range g).subtype) := by
    intro M _ _
    have hexactAt : (tensorComplex K (ModuleCat.of R M)).ExactAt (a - 1) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
        (htor (ModuleCat.of R M) (a - 1) (Or.inl (by lia)))
    rw [HomologicalComplex.exactAt_iff,
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hexactAt
    have key : Function.Exact
        (LinearMap.rTensor M (K.d ((ComplexShape.up ℤ).prev (a - 1)) (a - 1)).hom)
        (LinearMap.rTensor M (K.d (a - 1) ((ComplexShape.up ℤ).next (a - 1))).hom) := hexactAt
    rw [show ((ComplexShape.up ℤ).next (a - 1)) = a by simp [CochainComplex.next]] at key
    exact rTensor_range_subtype_injective_of_exact
      (K.d ((ComplexShape.up ℤ).prev (a - 1)) (a - 1)).hom g
      (by rw [hg, ← ModuleCat.hom_comp, K.d_comp_d, ModuleCat.hom_zero]) M key
  have hflatQ : Module.Flat R ((K.X a : Type _) ⧸ LinearMap.range g) :=
    flat_quotient_of_rTensor_subtype_injective (LinearMap.range g) hinj
  exact Module.Flat.of_linearEquiv
    (ModuleCat.cokernelIsoRangeQuotient (K.d (a - 1) a)).toLinearEquiv

end DCAG.TorAmplitude.Termwise
