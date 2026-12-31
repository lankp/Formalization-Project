/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/SheafCondition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; statements and proofs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Algebraic spaces are separated for fpqc coverings

The fpqc topology on the big fppf category over $S$ is induced from the one on schemes. Two sections
of an algebraic space that agree on an fpqc covering are equal.

## Main results

* `AlgebraicGeometry.isSheaf_fpqc_of_isSheafFor`: the sheaf condition for the fpqc topology follows
  from the one for the coverings.
* `AlgebraicGeometry.IsAlgebraicSpace.isSeparatedFor_fpqc`: an algebraic space is separated for
  every fpqc covering.

## References

* [Stacks Project, Tag 0APL](https://stacks.math.columbia.edu/tag/0APL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A presheaf on the big fppf category over $S$ that satisfies the sheaf condition for every fpqc
covering is a sheaf for the fpqc topology. -/
theorem isSheaf_fpqc_of_isSheafFor {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (h : ∀ ⦃X : BigFppfOver B S hS⦄ (R : Presieve X),
      R ∈ Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS) X →
      Presieve.IsSheafFor F R) :
    Presheaf.IsSheaf
      ((Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS)).toGrothendieck) F := by
  rw [isSheaf_iff_isSheaf_of_type,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  exact h

/-- A monomorphism of the big fppf category over $S$ through which every member of an fpqc covering
of its target factors is an isomorphism. -/
private theorem isIso_of_mono_of_exists_fac {X E : BigFppfOver B S hS} {R : Presieve X}
    (hR : R ∈ Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS) X) (p : E ⟶ X) [Mono p]
    (h : ∀ ⦃Z : BigFppfOver B S hS⦄ (f : Z ⟶ X), R f → ∃ l : Z ⟶ E, l ≫ p = f) : IsIso p := by
  have hiso : MorphismProperty.isomorphisms Scheme.{u} ((BigFppfOver.toScheme B S hS).map p) := by
    refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
      (K := Scheme.fpqcPrecoverage) hR ?_
    rintro _ _ _ (@⟨Z, v, hv⟩)
    obtain ⟨l, hl⟩ := h v hv
    have := (IsPullback.of_hasPullback p v).mono_snd_of_mono
    have : IsSplitEpi (pullback.snd p v) :=
      IsSplitEpi.mk' ⟨pullback.lift l (𝟙 _) (by rw [hl, Category.id_comp]), pullback.lift_snd _ _ _⟩
    have := isIso_of_mono_of_isSplitEpi (pullback.snd p v)
    have : IsIso (pullbackComparison (BigFppfOver.toScheme B S hS) p v ≫ pullback.snd _ _) := by
      rw [pullbackComparison_comp_snd]
      infer_instance
    exact IsIso.of_isIso_comp_left (pullbackComparison (BigFppfOver.toScheme B S hS) p v) _
  have : IsIso (B.inclusion.map ((BigFppfOver.forget B S hS).map p)) := hiso
  have : IsIso ((BigFppfOver.forget B S hS).map p) := isIso_of_reflects_iso _ B.inclusion
  exact isIso_of_reflects_iso _ (Over.forget (B.obj hS))

/-- Two sections of an algebraic space that agree on the members of an fpqc covering are equal. -/
theorem IsAlgebraicSpace.isSeparatedFor_fpqc {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {X : BigFppfOver B S hS} {R : Presieve X}
    (hR : R ∈ Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS) X) :
    Presieve.IsSeparatedFor F R := by
  intro x t₁ t₂ h₁ h₂
  let a : yoneda.obj X ⟶ F := yonedaEquiv.symm t₁
  let b : yoneda.obj X ⟶ F := yonedaEquiv.symm t₂
  have key ⦃Z : BigFppfOver B S hS⦄ (f : Z ⟶ X) (hf : R f) :
      yoneda.map f ≫ a = yoneda.map f ≫ b := by
    rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left, h₁ f hf, h₂ f hf]
  have hrep : yoneda.relativelyRepresentable (diag F) := hF.diagonal_representable
  have hpb := hrep.isPullback (prod.lift a b)
  have : IsSplitMono (diag F) := IsSplitMono.mk' ⟨prod.fst, by simp⟩
  have : Mono (yoneda.map (hrep.snd (prod.lift a b))) := hpb.mono_snd_of_mono
  have : Mono (hrep.snd (prod.lift a b)) := yoneda.mono_of_mono_map this
  have := isIso_of_mono_of_exists_fac hR (hrep.snd (prod.lift a b)) fun Z f hf ↦
    ⟨hrep.lift (yoneda.map f ≫ a) f (by apply prod.hom_ext <;> simp [key f hf]),
      hrep.lift_snd _ _ _⟩
  have hab : prod.lift a b = (inv (yoneda.map (hrep.snd (prod.lift a b))) ≫
      hrep.fst (prod.lift a b)) ≫ diag F := by
    rw [Category.assoc, hpb.w, IsIso.inv_hom_id_assoc]
  refine yonedaEquiv.symm.injective ((prod.lift_fst a b).symm.trans (Eq.trans ?_
    (prod.lift_snd a b)))
  rw [hab]
  simp [diag]

end AlgebraicGeometry

end
