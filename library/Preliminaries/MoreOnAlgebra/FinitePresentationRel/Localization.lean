/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/FinitePresentationRel/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Preliminaries.MoreOnAlgebra.FinitePresentationRel.BaseChange

/-!
# Relative finite presentation is local

Let `R → A` be a ring map and `M` an `A`-module.

## Main results

* `Module.finitePresentationRel_localizedAway`: relative finite presentation passes to the
  localization at an element of `A`.
* `Module.finitePresentationRel_iff_of_span_eq_top`: relative finite presentation is local on the
  spectrum of `A`.

## References

* [Stacks Project, Tag 065D](https://stacks.math.columbia.edu/tag/065D)
-/

public section

universe u v w x

namespace Module

/-- If `M` is finitely presented relative to `R`, then so is its localization at an element of
`A`. -/
theorem finitePresentationRel_localizedAway {R : Type u} [CommRing R] {A : Type v} [CommRing A]
    [Algebra R A] (g : A) {M : Type w} [AddCommGroup M] [Module A M]
    (hM : Module.FinitePresentationRel R A M) :
    Module.FinitePresentationRel R (Localization.Away g) (LocalizedModule.Away g M) :=
  (finitelyPresentedRelative_baseChange R A (Localization.Away g) M hM).of_linearEquiv
    (LocalizedModule.equivTensorProduct (.powers g) M).symm

/-- An algebra of finite type over `R` with a finite family that generates the unit ideal is the
quotient of a finitely presented `R`-algebra with such a family. -/
private lemma exists_finitePresentation_surjective_span_eq_top (R : Type u) [CommRing R]
    {A : Type v} [CommRing A] [Algebra R A] [Algebra.FiniteType R A] {ι : Type x} [Finite ι]
    (f : ι → A) (hf : Ideal.span (Set.range f) = ⊤) :
    ∃ (P : Type u) (_ : CommRing P) (_ : Algebra R P) (_ : Algebra.FinitePresentation R P)
      (π : P →ₐ[R] A) (y : ι → P), Function.Surjective π ∧ (∀ i, π (y i) = f i) ∧
        Ideal.span (Set.range y) = ⊤ := by
  have := Fintype.ofFinite ι
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hf)
  obtain ⟨n, α, hα⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp inferInstance
  choose y hy using fun i ↦ hα (f i)
  choose z hz using fun i ↦ hα (g i)
  let q := ∑ i, z i * y i - 1
  have hq : ∀ a ∈ Ideal.span {q}, α a = 0 := fun a ha ↦
    (Ideal.span_singleton_le_iff_mem (RingHom.ker α)).mpr (by simp [q, hy, hz, hg]) ha
  refine ⟨MvPolynomial (Fin n) R ⧸ Ideal.span {q}, inferInstance, inferInstance,
    .quotient (Submodule.fg_span_singleton q), Ideal.Quotient.liftₐ _ α hq,
    fun i ↦ Ideal.Quotient.mk _ (y i), Ideal.Quotient.lift_surjective_of_surjective _ hq hα, hy,
    (Ideal.eq_top_iff_one _).mpr (Ideal.mem_span_range_iff_exists_fun.mpr
      ⟨fun i ↦ Ideal.Quotient.mk _ (z i), ?_⟩)⟩
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q)
  simpa only [q, map_sub, map_sum, map_mul, map_one, sub_eq_zero] using h

/-- Let `P` be a finitely presented `R`-algebra that surjects onto `A`.  If the localization of `M`
at the image of `y : P` is finitely presented relative to `R`, then `M` localized at `y` is finitely
presented over `P` localized at `y`. -/
private lemma finitePresentation_localizedAway {R P A M : Type*} [CommRing R] [CommRing P]
    [CommRing A] [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
    [Algebra.FinitePresentation R P] [AddCommGroup M] [Module A M] [Module P M]
    [IsScalarTower P A M] (h : Function.Surjective (algebraMap P A)) (y : P)
    (hM : Module.FinitePresentationRel R (Localization.Away (algebraMap P A y))
      (LocalizedModule.Away (algebraMap P A y) M)) :
    Module.FinitePresentation (Localization.Away y) (LocalizedModule.Away y M) := by
  let B := Localization.Away (algebraMap P A y)
  let N := LocalizedModule.Away (algebraMap P A y) M
  have : IsLocalization.Away (Algebra.ofId P A y) B := inferInstanceAs
    (IsLocalization.Away (algebraMap P A y) (Localization.Away (algebraMap P A y)))
  let β : Localization.Away y →ₐ[P] B := IsLocalization.Away.mapₐ _ B (Algebra.ofId P A) y
  have hβ : Function.Surjective β :=
    IsLocalization.Away.mapₐ_surjective_of_surjective (f := Algebra.ofId P A) y h
  let : Algebra (Localization.Away y) B := β.toRingHom.toAlgebra
  have : IsScalarTower P (Localization.Away y) B := .of_algebraMap_eq' β.comp_algebraMap.symm
  have : IsScalarTower R (Localization.Away y) B := .to₁₃₄ R P _ B
  let : Module (Localization.Away y) N := Module.compHom N β.toRingHom
  have : IsScalarTower (Localization.Away y) B N := ⟨fun p b m ↦ mul_smul (β p) b m⟩
  have : IsScalarTower P (Localization.Away y) N := .to₁₂₄ P _ B N
  have := hM.finitePresentation_of_surjective (Localization.Away y) hβ
  let l := (LocalizedModule.mkLinearMap (.powers (algebraMap P A y)) M).restrictScalars P
  have : IsLocalizedModule (.powers y) l := .restrictScalars_powers y _
  exact .of_equiv (LinearEquiv.extendScalarsOfIsLocalization (.powers y) (Localization.Away y)
    (IsLocalizedModule.linearEquiv (.powers y) l
      (LocalizedModule.mkLinearMap (.powers y) M)))

/-- Let `A` be of finite type over `R` and let a finite family `f` of elements of `A` generate the
unit ideal.  Then `M` is finitely presented relative to `R` if and only if each localization of `M`
at an `f i` is so. -/
@[stacks 065D]
theorem finitePresentationRel_iff_of_span_eq_top {R : Type u} [CommRing R] {A : Type v}
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] {M : Type w} [AddCommGroup M]
    [Module A M] {ι : Type x} [Finite ι] (f : ι → A) (hf : Ideal.span (Set.range f) = ⊤) :
    (∀ i, Module.FinitePresentationRel R (Localization.Away (f i))
      (LocalizedModule.Away (f i) M)) ↔ Module.FinitePresentationRel R A M := by
  refine ⟨fun h ↦ ?_, fun h i ↦ finitePresentationRel_localizedAway (f i) h⟩
  obtain ⟨P, _, _, _, π, y, hπ, hy, hspan⟩ :=
    exists_finitePresentation_surjective_span_eq_top R f hf
  obtain rfl : f = π ∘ y := funext fun i ↦ (hy i).symm
  let : Algebra P A := π.toRingHom.toAlgebra
  let : Module P M := Module.compHom M π.toRingHom
  have : IsScalarTower R P A := .of_algebraMap_eq' π.comp_algebraMap.symm
  have : IsScalarTower P A M := ⟨fun p a m ↦ mul_smul (π p) a m⟩
  rw [finitePresentationRel_iff_of_surjective P hπ]
  refine .of_localizationSpan (Set.range y) hspan ?_
  rintro ⟨_, i, rfl⟩
  exact finitePresentation_localizedAway hπ (y i) (h i)

end Module
