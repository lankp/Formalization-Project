/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/QuasiAffineClosedInFinitePresentationQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationQuotientQcqs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.QuasiAffineClosedInFinitePresentationAssembly
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentExtension
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SymmetricAlgebraSheafUngradedLift
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PushforwardAlgebraQcqs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SymmetricAlgebraSheafQuasicoherent

/-!
# Quasi-affine morphisms of finite type are closed in morphisms of finite presentation

Let `f : X ⟶ Y` be a quasi-affine morphism of algebraic spaces over `S`, locally of finite type,
with `Y` quasi-compact and quasi-separated. Then `f` is a closed immersion `X ⟶ X'` followed by a
morphism `X' ⟶ Y` of finite presentation.

## Main results

* `AlgebraicGeometry.Space.exists_symmetricAlgebra_algebraHom_of_hom_underlyingModule`: let `G` be a
  quasi-coherent module of finite presentation and `p : G ⟶ A` a morphism of modules into an algebra
  sheaf. There is a morphism of algebras from a quasi-coherent algebra of finite presentation to `A`
  whose image over a chart contains given sections in the image of `p`.
* `AlgebraicGeometry.Space.exists_isFiniteTypeOnSite_submodule_of_finset`: finitely many sections of
  a quasi-coherent module over an affine étale chart of a quasi-compact quasi-separated algebraic
  space lie in a quasi-coherent submodule of finite type.
* `Space.exists_isFinitePresentation_isClosedImmersion_of_isQuasiAffineHom_of_qcqs`: let `f : X ⟶ Y`
  be a morphism of algebraic spaces over `S` which is locally of finite type and quasi-affine, with
  `Y` quasi-compact and quasi-separated. Then there are a morphism of finite presentation
  `f' : X' ⟶ Y` and a closed immersion `i : X ⟶ X'` with `i ≫ f' = f`.

## References

* [Stacks Project, Tag 0871](https://stacks.math.columbia.edu/tag/0871)
* [Stacks Project, Tag 086Y](https://stacks.math.columbia.edu/tag/086Y)
* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace SheafOfModules

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat}

/-- A sheaf of modules of finite presentation on a site is quasi-coherent. -/
@[ega "0 5.2.5" "more general"]
theorem IsFinitePresentationOnSite.isQuasicoherentOnSite {M : SheafOfModules R}
    (h : M.IsFinitePresentationOnSite) : M.IsQuasicoherentOnSite where
  locally_hasGlobalPresentation U := by
    obtain ⟨I, V, f, hcov, hp⟩ := h.locally_hasFiniteGlobalPresentation U
    exact ⟨I, V, f, hcov, fun i ↦ (hp i).hasGlobalPresentation⟩

end SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `G` be a quasi-coherent module of finite presentation and `p : G ⟶ A` a morphism of modules
into an algebra sheaf. There is a morphism of algebras from a quasi-coherent algebra of finite
presentation to `A` whose image over a chart contains given sections in the image of `p`. -/
theorem exists_symmetricAlgebra_algebraHom_of_hom_underlyingModule (W : AlgebraicSpaces B S hS)
    (A : AlgebraSheaf.{u, u} B S hS W.1 W.2)
    (G : SheafOfModules.{u} (structureRingSheaf B S hS W)) (hG : G.IsQuasicoherentOnSite)
    (hfp : SheafOfModules.IsFinitePresentationOnSite G) (p : G ⟶ AlgebraSheaf.underlyingModule A)
    (U : SmallEtale B S hS W.1) (s : Set (A.right.obj.obj (op U)))
    (hs : s ⊆ Set.range (p.val.app (op U))) :
    ∃ (C : QuasicoherentAlgebra B S hS W) (_ : AlgebraSheaf.SectionsBelowCutoff B S hS C.obj),
      C.obj.IsFinitePresentation ∧ ∃ φ : C.obj ⟶ A, s ⊆ Set.range (φ.right.hom.app (op U)) := by
  refine ⟨⟨symmetricAlgebraSheaf B S hS W G, isQuasicoherent_symmetricAlgebraSheaf B S hS W G hG⟩,
    sectionsBelowCutoff_symmetricAlgebraSheaf B S hS W G hG hfp,
    isFinitePresentation_symmetricAlgebraSheaf B S hS W G hG hfp,
    SymAlgSheaf.algebraLift B S hS W A G p, fun t ht ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hs ht
  exact ⟨_, SymAlgSheaf.algebraLift_ungradedIncl_gen B S hS W A G p (op U) g⟩

/-- Finitely many sections of a quasi-coherent module over an affine étale chart of a quasi-compact
quasi-separated algebraic space lie in a quasi-coherent submodule of finite type. -/
theorem exists_isFiniteTypeOnSite_submodule_of_finset
    {X : AlgebraicSpaces B S hS} (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (U : SmallEtale B S hS X.1) (hU : IsAffine (chartScheme U))
    (s : Finset (F.val.obj (op U))) :
    ∃ N : F.Submodule, SheafOfModules.IsFiniteTypeOnSite N.toSheafOfModules ∧
      N.toSheafOfModules.IsQuasicoherentOnSite ∧ ∀ σ ∈ s, σ ∈ N.obj (op U) := by
  have hcart := isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 F hF
  obtain ⟨D, hD⟩ := (chartExtensionProperty_id (hX := X.2) hqc hqs hcart).exists_forall_mem
    hcart s (fun _ ↦ U) (fun _ ↦ U.1.hom) (fun _ ↦ Category.comp_id _) (fun _ ↦ hU) id
  exact ⟨D.toSubmodule F, D.isFiniteTypeOnSite_toSubmodule hcart,
    (isQuasicoherentOnSite_iff_isCartesianOnAffineCharts B S hS X.1 X.2 _).2
      (D.isCartesianOnAffineCharts_toSubmodule hcart), fun σ hσ ↦ hD σ hσ⟩

/-- Let `N` be a quasi-coherent submodule of `F` and `π : G ⟶ N` an epimorphism from a
quasi-coherent module. Over an affine chart, sections of `N` lie in the image of `G ⟶ F`. -/
theorem subset_range_comp_ι_of_epi {X : AlgebraicSpaces B S hS}
    {F : Modules.{u, u} B S hS X.1 X.2} (N : F.Submodule)
    (hN : N.toSheafOfModules.IsQuasicoherentOnSite) {G : Modules.{u, u} B S hS X.1 X.2}
    (hG : G.IsQuasicoherentOnSite) (π : G ⟶ N.toSheafOfModules) (hπ : Epi π)
    (U : SmallEtale B S hS X.1)
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U))
    (s : Set (F.val.obj (op U))) (hs : ∀ σ ∈ s, σ ∈ N.obj (op U)) :
    s ⊆ Set.range ((π ≫ N.ι).val.app (op U)) := by
  intro σ hσ
  obtain ⟨g, hg⟩ := surjective_val_app_of_epi_of_isQuasicoherentOnSite π hπ hG hN U hU
    (⟨σ, hs σ hσ⟩ : N.toSheafOfModules.val.obj (op U))
  exact ⟨g, congrArg (fun t : N.toSheafOfModules.val.obj (op U) ↦ N.ι.val.app (op U) t) hg⟩

/-- A quasi-affine morphism is quasi-separated. -/
theorem isQuasiSeparated_of_isQuasiAffineHom {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQuasiAffineHom B S hS f.hom) : IsQuasiSeparated B S hS f.hom := by
  have h := ((isQuasiAffineHom_tfae_of_isAlgebraicSpace Y.2 X.2 f.hom).out 2 1).mp hf
  exact (isQuasiSeparated_iff_presheaf B S hS f.hom Y.2 X.2 h.rep).2
    (MorphismProperty.relative_monotone (MorphismProperty.monotone_inverseImage _
      fun _ _ k (_ : @_root_.AlgebraicGeometry.IsQuasiAffineHom _ _ k) ↦
        (inferInstance : QuasiSeparated k)) _ h)

/-- Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S` which is locally of finite type and
quasi-affine, with `Y` quasi-compact and quasi-separated. Then there are a morphism of finite
presentation `f' : X' ⟶ Y` and a closed immersion `i : X ⟶ X'` with `i ≫ f' = f`. -/
@[stacks 0871]
theorem exists_isFinitePresentation_isClosedImmersion_of_isQuasiAffineHom_of_qcqs
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hft : IsLocallyOfFiniteType B S hS f) (hfqa : IsQuasiAffineHom B S hS f)
    (hYqc : IsQuasiCompactSpace B S hS Y)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y) :
    ∃ (X' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (f' : X' ⟶ Y) (i : X ⟶ X'),
      IsAlgebraicSpace B S hS X' ∧ IsFinitePresentation B S hS f' ∧
        IsClosedImmersion B S hS i ∧ i ≫ f' = f := by
  let Ys : AlgebraicSpaces B S hS := ⟨Y, hY⟩
  let Xs : AlgebraicSpaces B S hS := ⟨X, hX⟩
  let g : Xs ⟶ Ys := ObjectProperty.homMk (P := IsAlgebraicSpace B S hS) (X := Xs) (Y := Ys) f
  obtain ⟨U, hU, s, hs⟩ := exists_finset_forall_algebraHom_exists_isClosedImmersion B S hS
    g hfqa hft hYqc hYqs
  let F : Modules.{u, u} B S hS Ys.1 Ys.2 :=
    AlgebraSheaf.underlyingModule (pushforwardAlgebra B S hS (Over.mk g))
  have hF : F.IsQuasicoherentOnSite :=
    isQuasicoherent_pushforwardAlgebra B S hS (Over.mk g)
      (isQuasiCompact_of_isQuasiAffineHom hfqa)
      (isQuasiSeparated_of_isQuasiAffineHom B S hS g hfqa)
  let s' : Finset (F.val.obj (op U)) := s
  obtain ⟨N, hNft, hNqc, hsN⟩ := exists_isFiniteTypeOnSite_submodule_of_finset B S hS
    (X := Ys) hYqc hYqs F hF U hU s'
  have := hNft
  obtain ⟨G, hGfp, π, hπ⟩ := exists_epi_of_isFinitePresentationOnSite_of_isFiniteType B S hS
    hY hYqc hYqs N.toSheafOfModules hNqc
  have hGqc : G.IsQuasicoherentOnSite := hGfp.isQuasicoherentOnSite
  have hrange : (s' : Set (F.val.obj (op U))) ⊆ Set.range ((π ≫ N.ι).val.app (op U)) :=
    subset_range_comp_ι_of_epi B S hS N hNqc hGqc π hπ U hU (s' : Set _) (fun σ hσ ↦ hsN σ hσ)
  obtain ⟨C, hC, hCfp, φ, hφ⟩ := exists_symmetricAlgebra_algebraHom_of_hom_underlyingModule B S hS
    Ys (pushforwardAlgebra B S hS (Over.mk g)) G hGqc hGfp (π ≫ N.ι) U (s : Set _) hrange
  exact hs C hC hCfp φ hφ
end AlgebraicGeometry.Space

end
