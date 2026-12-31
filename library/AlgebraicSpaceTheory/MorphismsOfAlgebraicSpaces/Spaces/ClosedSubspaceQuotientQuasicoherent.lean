/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceQuotientQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspaceStructureSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite

/-!
# The structure sheaf of a closed subspace is quasi-coherent

Let `i : Z ⟶ X` be the inclusion of a closed subspace with ideal `𝓘`. The quotient `𝒪_X/𝓘` is
isomorphic to `i_*𝒪_Z`, and it is quasi-coherent.

## References

* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 09RP](https://stacks.math.columbia.edu/tag/09RP)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Sections

variable {B S hS} {X : AlgebraicSpaces B S hS}

/-- An isomorphism of modules is bijective on sections. -/
theorem bijective_val_app_of_iso {M N : Modules.{u, u} B S hS X.1 X.2} (e : M ≅ N)
    (U : (SmallEtale B S hS X.1)ᵒᵖ) : Function.Bijective (e.hom.val.app U) := by
  let e' := (SheafOfModules.evaluation _ U).mapIso e
  have : IsIso ((SheafOfModules.evaluation _ U).map e.hom) :=
    ⟨e'.inv, e'.hom_inv_id, e'.inv_hom_id⟩
  exact ConcreteCategory.bijective_of_isIso ((SheafOfModules.evaluation _ U).map e.hom)

/-- A morphism of modules that is an isomorphism is bijective on sections. -/
theorem bijective_val_app_of_isIso_module {M N : Modules.{u, u} B S hS X.1 X.2} (φ : M ⟶ N)
    (hφ : IsIso φ) (U : (SmallEtale B S hS X.1)ᵒᵖ) : Function.Bijective (φ.val.app U) :=
  bijective_val_app_of_iso
    (⟨φ, @inv _ _ _ _ φ hφ, @IsIso.hom_inv_id _ _ _ _ φ hφ, @IsIso.inv_hom_id _ _ _ _ φ hφ⟩ :
      M ≅ N) U

end Sections

variable {X Y : AlgebraicSpaces B S hS}

/-- The structure map on sections is the structure map of the chart followed by the comparison of
the two forms of the direct image. -/
theorem structureSharp_app_hom_eq (f : X ⟶ Y) (V : (SmallEtale B S hS Y.1)ᵒᵖ) :
    ⇑(ConcreteCategory.hom ((structureSharp B S hS f).hom.app V)) =
      ⇑(ConcreteCategory.hom (((smallEtaleDirectImageRanIso B S hS f).inv.app
          (structureRingSheaf B S hS X).ringSheaf).hom.app V)) ∘
        ⇑(ConcreteCategory.hom (structureMapApp B S hS f V.unop)) :=
  rfl

/-- The comparison of the two forms of the direct image and its inverse compose to the identity on
sections of the structure sheaf. -/
theorem smallEtaleDirectImageRanIso_hom_inv_app_app (f : X ⟶ Y)
    (V : (SmallEtale B S hS Y.1)ᵒᵖ) :
    ((smallEtaleDirectImageRanIso B S hS f).hom.app
        (structureRingSheaf B S hS X).ringSheaf).hom.app V ≫
      ((smallEtaleDirectImageRanIso B S hS f).inv.app
        (structureRingSheaf B S hS X).ringSheaf).hom.app V = 𝟙 _ :=
  congrArg (fun k ↦ k.hom.app V)
    ((smallEtaleDirectImageRanIso B S hS f).hom_inv_id_app
      (structureRingSheaf B S hS X).ringSheaf)

/-- The inverse of the comparison of the two forms of the direct image is surjective on sections of
the structure sheaf. -/
theorem surjective_smallEtaleDirectImageRanIso_inv_app_app (f : X ⟶ Y)
    (V : (SmallEtale B S hS Y.1)ᵒᵖ) :
    Function.Surjective (((smallEtaleDirectImageRanIso B S hS f).inv.app
      (structureRingSheaf B S hS X).ringSheaf).hom.app V) := fun t ↦ by
  refine ⟨((smallEtaleDirectImageRanIso B S hS f).hom.app
    (structureRingSheaf B S hS X).ringSheaf).hom.app V t, ?_⟩
  rw [← CategoryTheory.comp_apply, smallEtaleDirectImageRanIso_hom_inv_app_app,
    CategoryTheory.id_apply]

/-- Let `f : X ⟶ Y` be a closed immersion of algebraic spaces. The structure map `𝒪_Y ⟶ f_*𝒪_X` is
surjective on the sections over an affine étale chart. -/
theorem surjective_structureSharp_app_of_isAffine (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) (V : SmallEtale B S hS Y.1)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)) :
    Function.Surjective ((structureSharp B S hS f).hom.app (op V)) := by
  rw [structureSharp_app_hom_eq]
  exact Function.Surjective.comp
    (surjective_smallEtaleDirectImageRanIso_inv_app_app B S hS f (op V))
    (surjective_structureMapApp_of_isAffine B S hS f hf V hV)

section Quotient

variable (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1)

/-- The projection `𝒪_X ⟶ i_*𝒪_Z` is the structure map of `i` on sections. -/
theorem structureProjection_val_app_hom_eq (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    ⇑(ConcreteCategory.hom ((structureProjection B S hS X Z).val.app U)) =
      ⇑(ConcreteCategory.hom ((structureSharp B S hS
        (subspaceInclusion B S hS X Z)).hom.app U)) :=
  rfl

/-- The projection `𝒪_X ⟶ i_*𝒪_Z` is surjective on the sections over an affine étale chart. -/
theorem surjective_structureProjection_val_app_of_isAffine (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left)) :
    Function.Surjective ((structureProjection B S hS X Z).val.app (op U)) := by
  rw [structureProjection_val_app_hom_eq]
  exact surjective_structureSharp_app_of_isAffine B S hS
    (subspaceInclusion B S hS X Z) Z.2.2 U hU

/-- The projection `𝒪_X ⟶ 𝒪_X/𝓘` is surjective on the sections over an affine étale chart. -/
theorem surjective_cokernel_π_definingIdealSheaf_val_app_of_isAffine
    (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left)) :
    Function.Surjective
      ((cokernel.π (definingIdealSheaf B S hS X Z).ι).val.app (op U)) := by
  intro y
  have hbij := bijective_val_app_of_iso
    (conormalAlgebraDegreeZeroIso B S hS X Z) (op U)
  obtain ⟨a, ha⟩ := surjective_structureProjection_val_app_of_isAffine B S hS X Z U hU
    ((conormalAlgebraDegreeZeroIso B S hS X Z).hom.val.app (op U) y)
  refine ⟨a, hbij.1 ?_⟩
  refine Eq.trans ?_ ha
  exact congrArg (fun k ↦ k.val.app (op U) a)
    (cokernel_π_comp_conormalAlgebraDegreeZeroIso_hom B S hS X Z)

/-- The quotient `𝒪_X/𝓘` by the ideal of a closed subspace is quasi-coherent. -/
theorem isQuasicoherentOnSite_cokernel_definingIdealSheaf :
    (cokernel (definingIdealSheaf B S hS X Z).ι).IsQuasicoherentOnSite := by
  have hmono : Mono (definingIdealSheaf B S hS X Z).ι :=
    (definingIdealShortComplex_shortExact B S hS X Z).mono_f
  have hiso : IsIso (Abelian.factorThruImage (definingIdealSheaf B S hS X Z).ι) :=
    isIso_of_mono_of_epi _
  refine isQuasicoherentOnSite_cokernel_of_isCartesian B S hS X.1 X.2
    (definingIdealSheaf B S hS X Z).ι
    (definingIdealSheaf_isCartesianOnAffineCharts B S hS X Z)
    isCartesianOnAffineCharts_unit ?_ ?_
  · intro U hU
    exact surjective_cokernel_π_definingIdealSheaf_val_app_of_isAffine B S hS X Z U hU
  · intro U _
    exact (bijective_val_app_of_isIso_module
      (Abelian.factorThruImage (definingIdealSheaf B S hS X Z).ι) hiso (op U)).2

/-- Let `i : Z ⟶ X` be the inclusion of a closed subspace. The module `i_*𝒪_Z` is quasi-coherent. -/
theorem isQuasicoherentOnSite_pushforwardStructureSheaf :
    (pushforwardStructureSheaf B S hS X Z).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (conormalAlgebraDegreeZeroIso B S hS X Z)
    (isQuasicoherentOnSite_cokernel_definingIdealSheaf B S hS X Z)

end Quotient

end AlgebraicGeometry.Space

end
