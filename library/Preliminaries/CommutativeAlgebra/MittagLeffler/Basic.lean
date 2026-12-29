/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.CommutativeAlgebra.MittagLeffler.DirectSum
import Preliminaries.CommutativeAlgebra.MittagLeffler.TensorProductPi

/-!
# Mittag-Leffler modules: finitely presented and projective modules

## Main results

* `Module.mittagLeffler_of_projective`: a projective module is Mittag-Leffler.
* `Module.mittagLeffler_iff_finitePresentation_and_mittagLeffler_of_projective`: a finite module is
  Mittag-Leffler if and only if it is finitely presented; a projective module is Mittag-Leffler.

## References

* [Stacks Project, Tag 059E](https://stacks.math.columbia.edu/tag/059E)
* [Stacks Project, Tag 059R](https://stacks.math.columbia.edu/tag/059R)
-/

@[expose] public section

universe u v

namespace DCAG.MittagLeffler.OfProjective

open scoped DirectSum

/-! ### The Mittag-Leffler property passes to a retract -/

section Retract

variable {R : Type u} [CommRing R]

/-- A split injection is universally injective: if `p ∘ i = id`, then `i ⊗ id_N` is injective for
every `R`-module `N`, with left inverse `p ⊗ id_N`. This is item (1) of Lemma 058J for a split
short exact sequence. -/
private theorem injective_rTensor_of_comp_eq_id {M F : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup F] [Module R F] {i : M →ₗ[R] F} {p : F →ₗ[R] M} (hpi : p ∘ₗ i = LinearMap.id)
    (N : Type*) [AddCommGroup N] [Module R N] : Function.Injective (i.rTensor N) :=
  LinearMap.injective_of_comp_eq_id _ (p.rTensor N) <| by
    rw [← LinearMap.rTensor_comp, hpi, LinearMap.rTensor_id]

/-- Composing with a universally injective map does not change the tensored kernels: if
`i ⊗ id_N` is injective, then `Ker((i ∘ f) ⊗ id_N) = Ker(f ⊗ id_N)`. -/
private theorem ker_rTensor_comp_left_eq {M F P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup F] [Module R F] [AddCommGroup P] [Module R P] (i : M →ₗ[R] F) (f : P →ₗ[R] M)
    (N : Type*) [AddCommGroup N] [Module R N] (hi : Function.Injective (i.rTensor N)) :
    LinearMap.ker ((i ∘ₗ f).rTensor N) = LinearMap.ker (f.rTensor N) := by
  rw [LinearMap.rTensor_comp]
  exact LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hi)

/-- The Mittag-Leffler property passes to a retract: if `p ∘ i = id_M` and `F` is Mittag-Leffler,
then so is `M`. A witness for `i ∘ f` is a witness for `f`, the two having the same tensored
kernels. -/
private theorem isMittagLeffler_of_comp_eq_id {M F : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup F] [Module R F] {i : M →ₗ[R] F} {p : F →ₗ[R] M} (hpi : p ∘ₗ i = LinearMap.id)
    (hF : _root_.Module.IsMittagLefflerKerEq R F) :
    _root_.Module.IsMittagLefflerKerEq R M := by
  intro P _ _ _ f
  obtain ⟨Q, _, _, _, g, hg⟩ := hF P (i ∘ₗ f)
  exact ⟨Q, inferInstance, inferInstance, inferInstance, g, fun N _ _ =>
    (ker_rTensor_comp_left_eq i f N (injective_rTensor_of_comp_eq_id hpi N)).symm.trans (hg N)⟩

end Retract

/-! ### The three examples -/

/-- A finitely presented module is Mittag-Leffler: in the spelling 059E (1) the condition holds
with `Q = M` and `g = f`. This is the first sentence of Example 059R (1). -/
private theorem isMittagLeffler_of_finitePresentation (R : Type u) [CommRing R] (M : Type v)
    [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] :
    _root_.Module.IsMittagLefflerKerEq R M :=
  fun _ _ _ _ f => ⟨M, inferInstance, inferInstance, inferInstance, f, fun _ _ _ => rfl⟩

section Small

variable (R : Type u) [CommRing R] [Small.{v} R]

/-- **Example 059R (1).** A finitely generated `R`-module is Mittag-Leffler if and only if it is
finitely presented: the comparison maps `M ⊗ (∏_α Q α) → ∏_α (M ⊗ Q α)` are surjective by 059J,
injective exactly when `M` is Mittag-Leffler by 059M, and bijective exactly when `M` is finitely
presented by 059K. -/
private theorem isMittagLeffler_iff_finitePresentation (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    _root_.Module.IsMittagLefflerKerEq R M ↔ Module.FinitePresentation R M := by
  refine ⟨fun hML => ?_, fun _ => isMittagLeffler_of_finitePresentation R M⟩
  have hinj := (Module.mittagLeffler_iff_piRightHom_injective R M).mp hML
  have hsurj := ((Module.Finite.tfae_piRightHom_surjective R M).out 1 2).mp ‹Module.Finite R M›
  have hbij := (Module.FinitePresentation.tfae_piRightHom_bijective R M).out 2 1
  exact hbij.mp fun A Q _ _ => ⟨hinj A Q, hsurj A Q⟩

/-- **Example 059R (2).** A free module is Mittag-Leffler: a direct sum of copies of `R` is
Mittag-Leffler by 059P, `R` being finitely presented over itself. The copies are `Shrink.{v} R`,
`R` moved into the universe where the condition's quantifiers sit. -/
private theorem isMittagLeffler_directSum_shrink (ι : Type v) :
    _root_.Module.IsMittagLefflerKerEq R (⨁ _ : ι, Shrink.{v} R) :=
  have : Module.FinitePresentation R (Shrink.{v} R) :=
    Module.finitePresentation_of_projective R _
  (Module.mittagLeffler_directSum_iff R _).mpr fun _ =>
    isMittagLeffler_of_finitePresentation R (Shrink.{v} R)

/-- Every `R`-module `M` is a quotient of the free module on its underlying set: the direct sum of
copies of `R` indexed by `M` surjects onto `M`, the generator at `m` going to `m`. -/
private theorem exists_surjective_directSum_shrink (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ q : (⨁ _ : M, Shrink.{v} R) →ₗ[R] M, Function.Surjective q := by
  classical
  refine ⟨DirectSum.toModule R M M fun m =>
    LinearMap.toSpanSingleton R M m ∘ₗ (Shrink.algEquiv R R).toLinearEquiv.toLinearMap,
    fun m => ⟨DirectSum.lof R M _ m ((Shrink.algEquiv R R).symm 1),
      (DirectSum.toModule_lof R m _).trans ?_⟩⟩
  simp

/-- **Example 059R (3).** A projective `R`-module is Mittag-Leffler: it is a retract of the free
module on its underlying set, which is Mittag-Leffler by Example 059R (2), the surjection from
that free module splitting by projectivity. -/
private theorem isMittagLeffler_of_projective (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Projective R M] : _root_.Module.IsMittagLefflerKerEq R M := by
  obtain ⟨q, hq⟩ := exists_surjective_directSum_shrink R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  exact isMittagLeffler_of_comp_eq_id hs (isMittagLeffler_directSum_shrink R M)

end Small

/-- **Stacks 059R.** Let `R` be a commutative ring and `M` an `R`-module. Then (1) if `M` is
finitely generated, `M` is Mittag-Leffler if and only if `M` is finitely presented — in particular
every finitely presented module is Mittag-Leffler — and (2) if `M` is projective, in particular if
`M` is free, then `M` is Mittag-Leffler. Being Mittag-Leffler is spelled out in the intrinsic form
059E (1): every map `f : P → M` from a finitely presented module dominates and is dominated by a
map `g : P → Q` into a finitely presented module, domination meaning
`Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every `R`-module `N`.

This is the example as the source states it, over one module. The two items are independent of
each other and each is stated separately, over its own hypothesis alone, as
`Module.mittagLeffler_iff_finitePresentation` and `Module.mittagLeffler_of_projective`. -/
@[stacks 059R "Items (1) and (3) together, over one module and with the two hypotheses as
antecedents; the forms to cite are the two halves. Mittag-Leffler is spelled out inline as
condition (1) of 059E, as in 059M, 059N and 059P. Test data in the universe of `M`, whence
`Small.{v} R`."]
public theorem _root_.Module.mittagLeffler_iff_finitePresentation_and_mittagLeffler_of_projective
    (R : Type u) [CommRing R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M] :
    (Module.Finite R M →
        ((∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
            (f : P →ₗ[R] M), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
              (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
                [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) ↔
          Module.FinitePresentation R M)) ∧
      (Module.Projective R M →
        ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
          (f : P →ₗ[R] M), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
            (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
              [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) :=
  ⟨fun _ => isMittagLeffler_iff_finitePresentation R M, fun _ => isMittagLeffler_of_projective R M⟩

end DCAG.MittagLeffler.OfProjective

@[expose] public section

/-- **Stacks 059R, items (2) and (3).** Let `R` be a commutative ring and `M` a projective
`R`-module, in particular a free one, `Module.Projective.of_free` being an instance. Then `M` is
Mittag-Leffler, spelled out in the intrinsic form 059E (1): every map `f : P → M` from a finitely
presented module dominates and is dominated by a map `g : P → Q` into a finitely presented module,
domination meaning `Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every `R`-module `N`. -/
@[stacks 059R "Items (2) and (3), with the projectivity an instance hypothesis; item (2), a free
module, is this statement via `Module.Projective.of_free`."]
public theorem Module.mittagLeffler_of_projective (R : Type u) [CommRing R] [Small.{v} R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Projective R M] :
    ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
        (f : P →ₗ[R] M), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
          (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
            [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N) :=
  (Module.mittagLeffler_iff_finitePresentation_and_mittagLeffler_of_projective R M).2 inferInstance

end

end

@[expose] public section

open TensorProduct

end
