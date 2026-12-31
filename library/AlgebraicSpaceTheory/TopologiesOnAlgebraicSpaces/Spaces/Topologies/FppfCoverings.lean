/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/FppfCoverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionAffine
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison

/-!
# Fppf coverings are surjections of sheaves

The members of an fppf covering are jointly a surjection of fppf sheaves onto its target.

## Main results

* `AlgebraicGeometry.Space.isLocallySurjective_coproductDesc_of_isFppfCovering`: the map from the
  coproduct of an fppf covering, in the category of fppf sheaves, to its target is surjective.
* `AlgebraicGeometry.Space.isLocallySurjective_of_surjective_flat_locallyOfFinitePresentation`: a
  surjective flat morphism locally of finite presentation is a surjection of fppf sheaves.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0469
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS} in
/-- A section of the target of an fppf covering lifts to the members, locally on the site. -/
private theorem IsFppfCovering.exists_app_eq {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : ∀ i, X i ⟶ F}
    (hf : IsFppfCovering B S hS X f) {U : BigFppfOver B S hS} (ξ : F.obj (op U)) :
    ∃ R ∈ BigFppfOver.topology B S hS U, ∀ ⦃W : BigFppfOver B S hS⦄ (k : W ⟶ U), R k →
      ∃ (i : I) (z : (X i).obj (op W)), (f i).app (op W) z = F.map k.op ξ := by
  obtain ⟨T, q, b, hb, hq⟩ := hf.exists_pullback_refinement (yonedaEquiv.symm ξ)
  refine ⟨_, BigFppfOver.sieve_generate_ofArrows_mem_topology T q hq, ?_⟩
  rintro W _ ⟨_, l, _, ⟨i⟩, rfl⟩
  refine ⟨i, yonedaEquiv (yoneda.map l ≫ b i), ?_⟩
  rw [← yonedaEquiv_comp, Category.assoc, hb, ← Category.assoc, ← yoneda.map_comp]
  exact yonedaEquiv.symm.injective (by rw [Equiv.symm_apply_apply, yonedaEquiv_symm_map]; rfl)

/-- **Stacks 0469.** The map from the coproduct of an fppf covering of an algebraic space, in the
category of fppf sheaves, to the space is a surjection of fppf sheaves. -/
@[stacks 0469]
theorem isLocallySurjective_coproductDesc_of_isFppfCovering
    {I : Type v} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f : ∀ i, X i ⟶ F)
    (hf : IsFppfCovering B S hS X f)
    (G : Sheaf (BigFppfOver.topology B S hS) (Type u))
    (ι : ∀ i, (⟨X i, (hf.source_isAlgebraicSpace i).isSheaf⟩ :
      Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ G)
    (hG : IsColimit (Cofan.mk G ι)) :
    Sheaf.IsLocallySurjective
      (hG.desc (Cofan.mk
        (⟨F, hf.target_isAlgebraicSpace.isSheaf⟩ :
          Sheaf (BigFppfOver.topology B S hS) (Type u))
        (fun i ↦
          (Sheaf.homEquiv (X :=
            (⟨X i, (hf.source_isAlgebraicSpace i).isSheaf⟩ :
              Sheaf (BigFppfOver.topology B S hS) (Type u)))
            (Y :=
            (⟨F, hf.target_isAlgebraicSpace.isSheaf⟩ :
              Sheaf (BigFppfOver.topology B S hS) (Type u)))).symm (f i)))) := by
  let F' : Sheaf (BigFppfOver.topology B S hS) (Type u) := ⟨F, hf.target_isAlgebraicSpace.isSheaf⟩
  let X' (i : I) : Sheaf (BigFppfOver.topology B S hS) (Type u) :=
    ⟨X i, (hf.source_isAlgebraicSpace i).isSheaf⟩
  let f' (i : I) : X' i ⟶ F' := Sheaf.homEquiv.symm (f i)
  refine ⟨fun {U} ξ ↦ ?_⟩
  obtain ⟨R, hR, h⟩ := hf.exists_app_eq ξ
  refine (BigFppfOver.topology B S hS).superset_covering (fun W k hk ↦ ?_) hR
  obtain ⟨i, z, hz⟩ := h k hk
  have hι : ι i ≫ hG.desc (Cofan.mk F' f') = f' i := hG.fac (Cofan.mk F' f') ⟨i⟩
  exact ⟨(ι i).hom.app (op W) z,
    .trans (congrArg (fun m : X' i ⟶ F' ↦ m.hom.app (op W) z) hι) hz⟩

/-- A surjective flat morphism of algebraic spaces that is locally of finite presentation is a
surjection of fppf sheaves. -/
theorem isLocallySurjective_of_surjective_flat_locallyOfFinitePresentation
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y) (hsurj : IsSurjective B S hS f) (hflat : IsFlat B S hS f)
    (hfp : IsLocallyOfFinitePresentation B S hS f) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) f := by
  have hf : IsFppfCovering B S hS (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) :=
    ⟨hY, fun _ ↦ hX, fun _ ↦ hflat, fun _ ↦ hfp, (isJointlySurjective_const_iff B S hS f).2 hsurj⟩
  refine ⟨fun {U} ξ ↦ ?_⟩
  obtain ⟨R, hR, h⟩ := hf.exists_app_eq ξ
  refine (BigFppfOver.topology B S hS).superset_covering (fun W k hk ↦ ?_) hR
  obtain ⟨-, z, hz⟩ := h k hk
  exact ⟨z, hz⟩

end AlgebraicGeometry.Space

end
