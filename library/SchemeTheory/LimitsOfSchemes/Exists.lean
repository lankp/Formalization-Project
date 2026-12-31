/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/Exists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.LimitsOfSchemes.Model

/-!
# Charted subalgebras exist, and are cofinal among the finitely generated ones

Let `f : W ⟶ Spec R` be an open immersion with `W` of finite type over the integers, and let
`r : Fin n → R` be a finite family whose standard opens lie inside the image of `f` and cover it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- A ring whose spectrum is of finite type over the integers is a finitely generated ring. -/
private lemma finiteType_int_of_locallyOfFiniteType (A : Type u) [CommRing A] [Algebra ℤ A]
    [LocallyOfFiniteType (terminal.from (Spec (.of A)))] : Algebra.FiniteType ℤ A := by
  let φ : ULift.{u} ℤ →+* A := (algebraMap ℤ A).comp ULift.ringEquiv.toRingHom
  let e := specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal
  have : MorphismProperty.RespectsIso @LocallyOfFiniteType :=
    MorphismProperty.respectsIso_of_isStableUnderComposition
      (P := @LocallyOfFiniteType) (fun _ _ _ _ ↦ inferInstance)
  have h : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom φ) ≫ e.hom) := by
    rwa [show Spec.map (CommRingCat.ofHom φ) ≫ e.hom = terminal.from _ from Subsingleton.elim _ _]
  have hφ : φ.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    ((MorphismProperty.cancel_right_of_respectsIso (P := @LocallyOfFiniteType) _ e.hom).mp h)
  let ψ : ℤ →+* ULift.{u} ℤ := ULift.ringEquiv.symm.toRingHom
  refine RingHom.finiteType_algebraMap.mp ?_
  convert hφ.comp (RingHom.FiniteType.of_surjective ψ ULift.ringEquiv.symm.surjective) using 1
  exact Subsingleton.elim _ _

/-- A standard open of `Spec R` inside the image of an open immersion from a scheme of finite type
over the integers has a localization of finite type. -/
lemma finiteType_localization_away_of_basicOpen_le {W : Scheme.{u}} (f : W ⟶ Spec (.of R))
    [LocallyOfFiniteType (terminal.from W)] [IsOpenImmersion f] (a : R)
    (ha : (PrimeSpectrum.basicOpen a : (Spec (.of R)).Opens) ≤ f.opensRange) :
    Algebra.FiniteType ℤ (Localization.Away a) := by
  let U : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen a
  have hU : Set.range U.ι ⊆ Set.range f := by
    rintro y ⟨z, rfl⟩
    exact ha z.2
  let g : U.toScheme ⟶ W := IsOpenImmersion.lift f U.ι hU
  have : IsOpenImmersion (g ≫ f) := by
    rw [IsOpenImmersion.lift_fac]
    infer_instance
  have : IsOpenImmersion g := IsOpenImmersion.of_comp g f
  have : LocallyOfFiniteType (terminal.from U.toScheme) := by
    rw [← terminal.comp_from g]
    infer_instance
  have : LocallyOfFiniteType (terminal.from (Spec (.of (Localization.Away a)))) := by
    rw [← terminal.comp_from (basicOpenIsoSpecAway (R := CommRingCat.of R) a).inv]
    infer_instance
  exact finiteType_int_of_locallyOfFiniteType (Localization.Away a)

/-- At an element whose localization is of finite type, some finitely generated subalgebra
containing it has numerators for the localization. -/
lemma exists_hasAwayNumerators (a : R) (hft : Algebra.FiniteType ℤ (Localization.Away a)) :
    ∃ A : Subalgebra ℤ R, A.FG ∧ a ∈ A ∧ HasAwayNumerators A a := by
  classical
  obtain ⟨s, hs⟩ := (hft.out : (⊤ : Subalgebra ℤ (Localization.Away a)).FG)
  have hnums := fun (x : Localization.Away a) (_ : x ∈ s) ↦ IsLocalization.Away.surj a x
  let num : {x // x ∈ s} → R := fun x ↦
    Classical.choose (Classical.choose_spec (hnums x.1 x.2))
  let t : Finset R := insert a (s.attach.image num)
  let A : Subalgebra ℤ R := Algebra.adjoin ℤ (t : Set R)
  refine ⟨A, Subalgebra.fg_adjoin_finset t,
    Algebra.subset_adjoin (Finset.mem_insert_self a _), s, hs, ?_⟩
  intro x hx
  let y : {x // x ∈ s} := ⟨x, hx⟩
  have hnum_mem : num y ∈ t :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, Finset.mem_attach _ _, rfl⟩)
  let b : A := ⟨num y, Algebra.subset_adjoin hnum_mem⟩
  refine ⟨b, Classical.choose (hnums x hx), ?_⟩
  simpa [b, num, y] using Classical.choose_spec (Classical.choose_spec (hnums x hx))

/-- Every finitely generated subalgebra lies in one charted by a given finite family with
localizations of finite type. -/
theorem exists_isChartedSubalgebra_ge {n : ℕ} (r : Fin n → R)
    (hft : ∀ l, Algebra.FiniteType ℤ (Localization.Away (r l)))
    (C : Subalgebra ℤ R) (hC : C.FG) :
    ∃ A : Subalgebra ℤ R, IsChartedSubalgebra A r ∧ C ≤ A := by
  classical
  choose A hAfg hAmem hAnum using fun l ↦ exists_hasAwayNumerators (r l) (hft l)
  have hsupFG : (Finset.univ.sup A).FG := by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction with
    | empty => exact Subalgebra.fg_bot
    | @insert i s _ ih =>
      rw [Finset.sup_insert]
      exact (hAfg i).sup ih
  have hle : ∀ l, A l ≤ C ⊔ Finset.univ.sup A := fun l ↦
    (Finset.le_sup (f := A) (Finset.mem_univ l)).trans le_sup_right
  refine ⟨C ⊔ Finset.univ.sup A, ⟨hC.sup hsupFG, fun l ↦ hle l (hAmem l),
    fun l ↦ (hAnum l).mono (hle l)⟩, le_sup_left⟩

end AlgebraicGeometry
