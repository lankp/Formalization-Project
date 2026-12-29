/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/DirectSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Presheaf

/-!
# Direct sums of Mittag-Leffler modules

## Main results

* `Module.mittagLeffler_directSum_iff`: a direct sum is Mittag-Leffler if and only if each summand
  is.

## References

* [Stacks Project, Tag 059P](https://stacks.math.columbia.edu/tag/059P)
-/

@[expose] public section

universe u v

namespace DCAG.MittagLeffler.DirectSumCriterion

open DirectSum TensorProduct

section Helpers

variable {R : Type u} [CommRing R]

/-- Reindexing an infimum along `u` does not change it, as soon as the family is `⊤` off the range
of `u`. -/
private lemma iInf_comp_eq_iInf {α : Type*} [CompleteLattice α] {ι κ : Type*} {A : ι → α}
    (u : κ → ι) (h : ∀ i ∉ Set.range u, A i = ⊤) : ⨅ j, A (u j) = ⨅ i, A i := by
  refine le_antisymm (le_iInf fun i => ?_) (le_iInf fun j => iInf_le _ _)
  by_cases hi : i ∈ Set.range u
  · obtain ⟨j, rfl⟩ := hi
    exact iInf_le _ j
  · simp [h i hi]

/-- The equivalence `(⨁ i, M i) ⊗[R] N ≃ ⨁ i, M i ⊗[R] N` reads off the `i`-th component of an
element of `(⨁ i, M i) ⊗[R] N` by tensoring the `i`-th projection with `N`. This is
`TensorProduct.directSumLeft_tmul` for an arbitrary element in place of a pure tensor. -/
private lemma directSumLeft_apply_eq_component_rTensor {ι : Type v} [DecidableEq ι]
    (M : ι → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (N : Type v)
    [AddCommGroup N] [Module R N] (x : (⨁ i, M i) ⊗[R] N) (i : ι) :
    TensorProduct.directSumLeft R R M N x i = (DirectSum.component R ι M i).rTensor N x := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => rw [TensorProduct.directSumLeft_tmul, LinearMap.rTensor_tmul,
      ← DirectSum.apply_eq_component]
  | add x y hx hy => simp [hx, hy]

/-- Tensoring a map into a direct sum with a module `N` has as kernel the intersection of the
kernels of its components tensored with `N`. -/
private lemma ker_rTensor_eq_iInf_ker_component_comp_rTensor {ι : Type v} (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {P : Type v} [AddCommGroup P] [Module R P]
    (f : P →ₗ[R] ⨁ i, M i) (N : Type v) [AddCommGroup N] [Module R N] :
    LinearMap.ker (f.rTensor N) =
      ⨅ i, LinearMap.ker ((DirectSum.component R ι M i ∘ₗ f).rTensor N) := by
  classical
  refine le_antisymm (le_iInf fun i x hx => ?_) fun x hx => ?_
  · simp only [LinearMap.mem_ker] at hx ⊢
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, hx, map_zero]
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.rTensor_comp,
      LinearMap.comp_apply] at hx ⊢
    have h0 : TensorProduct.directSumLeft R R M N (f.rTensor N x) = 0 :=
      DirectSum.ext fun i => by
        rw [directSumLeft_apply_eq_component_rTensor]; simpa using hx i
    simpa using h0

/-- Composing with a split injection `h` does not change the kernel of `f ⊗ id_N`: a left inverse
of `h` survives tensoring, so `h ⊗ id_N` is injective. -/
private lemma ker_rTensor_comp_of_leftInverse {A B P : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup P] [Module R P] {h : A →ₗ[R] B} {r : B →ₗ[R] A}
    (hr : r ∘ₗ h = LinearMap.id) (f : P →ₗ[R] A) (N : Type v) [AddCommGroup N] [Module R N] :
    LinearMap.ker ((h ∘ₗ f).rTensor N) = LinearMap.ker (f.rTensor N) := by
  have hinj : Function.Injective (h.rTensor N) :=
    Function.LeftInverse.injective (g := r.rTensor N) fun x => by
      simp [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hr]
  rw [LinearMap.rTensor_comp, LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr hinj,
    Submodule.comap_bot]

/-- A map from a finitely generated module into a direct sum has all but finitely many
components zero. -/
private lemma exists_finset_forall_component_comp_eq_zero {ι : Type v} (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {P : Type v} [AddCommGroup P] [Module R P]
    [Module.Finite R P] (f : P →ₗ[R] ⨁ i, M i) :
    ∃ s : Finset ι, ∀ i ∉ s, DirectSum.component R ι M i ∘ₗ f = 0 := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := P)
  refine ⟨t.biUnion fun p => (f p).support, fun i hi =>
    LinearMap.ker_eq_top.mp (top_le_iff.mp ?_)⟩
  rw [← ht, Submodule.span_le]
  intro p hp
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
    ← DirectSum.apply_eq_component]
  exact DFinsupp.notMem_support_iff.mp fun h => hi (Finset.mem_biUnion.mpr ⟨p, hp, h⟩)

/-- Over a finite index type a family of maps out of `P` is the family of components of a single
map into the direct sum. -/
private lemma exists_component_comp_eq {κ : Type v} [Finite κ] (Q : κ → Type v)
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)] {P : Type v} [AddCommGroup P] [Module R P]
    (g : ∀ j, P →ₗ[R] Q j) :
    ∃ G : P →ₗ[R] ⨁ j, Q j, ∀ j, DirectSum.component R κ Q j ∘ₗ G = g j := by
  classical
  let := Fintype.ofFinite κ
  exact ⟨(DirectSum.linearEquivFunOnFintype R κ Q).symm.toLinearMap ∘ₗ LinearMap.pi g,
    fun j => by ext p; rfl⟩

/-- A finite family of maps `g j : P →ₗ[R] Q j` into finitely presented modules is jointly
dominated by a single map into a finitely presented module: the direct sum `⨁ j, Q j` and the map
with components the `g j` have as kernel after tensoring with `N` the intersection of the kernels
of the `g j ⊗ id_N`. -/
private lemma exists_finitePresentation_ker_rTensor_eq_iInf {κ : Type v} [Finite κ]
    (Q : κ → Type v) [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)]
    [∀ j, Module.FinitePresentation R (Q j)] {P : Type v} [AddCommGroup P] [Module R P]
    (g : ∀ j, P →ₗ[R] Q j) :
    ∃ (T : Type v) (_ : AddCommGroup T) (_ : Module R T) (_ : Module.FinitePresentation R T)
      (G : P →ₗ[R] T), ∀ (N : Type v) [AddCommGroup N] [Module R N],
        LinearMap.ker (G.rTensor N) = ⨅ j, LinearMap.ker ((g j).rTensor N) := by
  classical
  let := Fintype.ofFinite κ
  obtain ⟨G, hG⟩ := exists_component_comp_eq Q g
  refine ⟨⨁ j, Q j, inferInstance, inferInstance,
    Module.FinitePresentation.of_equiv (DirectSum.linearEquivFunOnFintype R κ Q).symm, G,
    fun N _ _ => ?_⟩
  rw [ker_rTensor_eq_iInf_ker_component_comp_rTensor Q G N]
  exact iInf_congr fun j => by rw [hG j]

end Helpers

/-- **Stacks 059P.** Let `R` be a commutative ring and `(M i)` a family of `R`-modules indexed by a
type `ι`. Then the direct sum `⨁ i, M i` is Mittag-Leffler if and only if each `M i` is. Being
Mittag-Leffler is spelled out in the intrinsic form 059E (1): every map `f : P → M` from a finitely
presented module dominates and is dominated by a map `g : P → Q` into a finitely presented module,
domination meaning `Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every `R`-module `N`. -/
@[stacks 059P "Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M, 059N and
05CQ; the module is `Mathlib`'s `DirectSum`, as in `Module.Flat.directSum_iff`. No smallness of `R`
is assumed, neither direction using it."]
public theorem _root_.Module.mittagLeffler_directSum_iff (R : Type u) [CommRing R] {ι : Type v}
    (M : ι → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
        (f : P →ₗ[R] (⨁ i, M i)), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
          (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
            [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) ↔
      ∀ i, ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
        (f : P →ₗ[R] M i), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
          (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
            [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N) := by
  classical
  refine ⟨fun hML i P _ _ _ f => ?_, fun hML P _ _ _ f => ?_⟩
  · obtain ⟨Q, hQ₁, hQ₂, hQ₃, g, hg⟩ := hML P (DirectSum.lof R ι M i ∘ₗ f)
    refine ⟨Q, hQ₁, hQ₂, hQ₃, g, fun N _ _ => Eq.trans ?_ (hg N)⟩
    exact (ker_rTensor_comp_of_leftInverse
      (DirectSum.component_comp_lof_same (M := M) R i) f N).symm
  · obtain ⟨s, hs⟩ := exists_finset_forall_component_comp_eq_zero M f
    choose Q hQ₁ hQ₂ hQ₃ g hg using fun i => hML i P (DirectSum.component R ι M i ∘ₗ f)
    let _ : ∀ i, AddCommGroup (Q i) := hQ₁
    let _ : ∀ i, Module R (Q i) := hQ₂
    let _ : ∀ i, Module.FinitePresentation R (Q i) := hQ₃
    obtain ⟨T, hT₁, hT₂, hT₃, G, hG⟩ :=
      exists_finitePresentation_ker_rTensor_eq_iInf (fun j : ↥s => Q j.1) fun j => g j.1
    refine ⟨T, hT₁, hT₂, hT₃, G, fun N _ _ => ?_⟩
    refine ((ker_rTensor_eq_iInf_ker_component_comp_rTensor M f N).trans ?_).trans (hG N).symm
    refine (iInf_comp_eq_iInf (Subtype.val : ↥s → ι) fun i hi => ?_).symm.trans
      (iInf_congr fun j => hg j.1 N)
    rw [hs i fun h => hi ⟨⟨i, h⟩, rfl⟩]
    simp

end DCAG.MittagLeffler.DirectSumCriterion

open DirectSum

@[expose] public section

end
