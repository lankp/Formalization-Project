/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/UniversallyInjective/CharacterModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.UniversallyExact
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Lie.OfAssociative
public import Preliminaries.CommutativeAlgebra.Category.ModuleCat.Sheaf.FlatTensorShortExact
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.MoreOnAlgebra.CharacterModule.Duality

/-!
# Universally injective linear maps and character modules

The character module of `M` is `Hom(M, ℚ / ℤ)`.

## Main definitions

* `functorialCharacterModuleSection`: a linear map from the character module of `P ⊗ M` to that of
  `P ⊗ N` given by one from the character module of `M` to that of `N`.

## Main results

* `universallyInjective_iff_dual_splitSurjective`: a linear map is universally injective if and only
  if its map on character modules has a linear section.
* `exists_functorialCharacterModuleSplitting`: these sections exist for all `P ⊗ M` and are natural
  in `P`.

## References

* [Stacks Project, Tag 08WR](https://stacks.math.columbia.edu/tag/08WR)
* [Stacks Project, Tag 08WU](https://stacks.math.columbia.edu/tag/08WU)
* [Stacks Project, Tag 08WV](https://stacks.math.columbia.edu/tag/08WV)
-/

@[expose] public section

open scoped TensorProduct

universe u v

section Exactness

add_to_stacks 08WR "exactness" CharacterModule.dual_exact

add_to_stacks 08WR "reflection of injections"
  CharacterModule.dual_surjective_iff_injective

add_to_stacks 08WR "reflection of surjections"
  CharacterModule.dual_injective_iff_surjective

end Exactness

section SplitSurjective

/-- The isomorphism `CharacterModule.homEquiv` is natural in the second factor. -/
private theorem dual_lTensor_homEquiv
    {R : Type*} [CommRing R]
    {F'' F' G : Type*} [AddCommGroup F''] [AddCommGroup F'] [AddCommGroup G]
    [Module R F''] [Module R F'] [Module R G]
    (a : F'' →ₗ[R] F') (η : G →ₗ[R] CharacterModule F') :
    CharacterModule.dual (LinearMap.lTensor G a) (CharacterModule.homEquiv η) =
      CharacterModule.homEquiv (CharacterModule.dual a ∘ₗ η) := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul g m => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- A linear map is universally injective if and only if its map on character modules has a linear
section. -/
@[stacks 08WU]
theorem universallyInjective_iff_dual_splitSurjective
    {R : Type u} [CommRing R]
    {M N : Type v} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) :
    UniversallyInjective f ↔
      ∃ s : CharacterModule M →ₗ[R] CharacterModule N,
        (CharacterModule.dual f).comp s = LinearMap.id := by
  refine ⟨fun hf ↦ ?_, fun ⟨s, hs⟩ Q _ _ ↦ ?_⟩
  · obtain ⟨χ, hχ⟩ := CharacterModule.dual_surjective_of_injective _
      ((LinearMap.lTensor_inj_iff_rTensor_inj _ f).mpr (hf _))
      (CharacterModule.homEquiv (LinearMap.id : CharacterModule M →ₗ[R] CharacterModule M))
    refine ⟨CharacterModule.homEquiv.symm χ, CharacterModule.homEquiv.injective ?_⟩
    rwa [← dual_lTensor_homEquiv, LinearEquiv.apply_symm_apply]
  · rw [← LinearMap.lTensor_inj_iff_rTensor_inj, ← CharacterModule.dual_surjective_iff_injective]
    exact dual_lTensor_surjective_of_postcomp f Q fun ξ ↦
      ⟨s ∘ₗ ξ, by rw [← LinearMap.comp_assoc, hs, LinearMap.id_comp]⟩

end SplitSurjective

section Functorial

/-- The linear map from the character module of `P ⊗ M` to that of `P ⊗ N` given by composition with
`g` under the tensor-hom adjunction. -/
noncomputable def functorialCharacterModuleSection
    {R : Type u} [CommRing R]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : CharacterModule M →ₗ[R] CharacterModule N)
    (P : Type*) [AddCommGroup P] [Module R P] :
    CharacterModule (P ⊗[R] M) →ₗ[R] CharacterModule (P ⊗[R] N) :=
  (CharacterModule.homEquiv (R := R) (A := P) (B := N)).toLinearMap ∘ₗ
    (g.compRight R) ∘ₗ
    (CharacterModule.homEquiv (R := R) (A := P) (B := M)).symm.toLinearMap

/-- If `f : M → N` is universally injective, then its map on character modules has a linear section
`g` such that `functorialCharacterModuleSection g P` is a section for `P ⊗ f` and natural in `P`. -/
@[stacks 08WV]
theorem exists_functorialCharacterModuleSplitting
    {R : Type u} [CommRing R]
    {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : UniversallyInjective f) :
    ∃ g : CharacterModule M →ₗ[R] CharacterModule N,
      CharacterModule.dual f ∘ₗ g = LinearMap.id ∧
      (∀ (P : Type v) [AddCommGroup P] [Module R P],
        CharacterModule.dual (LinearMap.lTensor P f) ∘ₗ
            functorialCharacterModuleSection g P =
          LinearMap.id) ∧
      ∀ (P Q : Type v) [AddCommGroup P] [Module R P]
        [AddCommGroup Q] [Module R Q] (h : P →ₗ[R] Q),
        functorialCharacterModuleSection g P ∘ₗ
            CharacterModule.dual (LinearMap.rTensor M h) =
          CharacterModule.dual (LinearMap.rTensor N h) ∘ₗ
            functorialCharacterModuleSection g Q := by
  obtain ⟨g, hg⟩ := (universallyInjective_iff_dual_splitSurjective f).mp hf
  refine ⟨g, hg, ?_, ?_⟩
  · intro P _ _; ext x y; induction y using TensorProduct.inductionOn with
    | tmul p m =>
      exact congrArg (fun k : CharacterModule M →ₗ[R] CharacterModule M ↦
        k (CharacterModule.curry x p) m) hg
    | add y y' hy hy' => rw [map_add, map_add, hy, hy']
  · intro P Q _ _ _ _ h; ext x y; induction y using TensorProduct.inductionOn with
    | tmul p n => rfl
    | add y y' hy hy' => rw [map_add, map_add, hy, hy']

end Functorial
