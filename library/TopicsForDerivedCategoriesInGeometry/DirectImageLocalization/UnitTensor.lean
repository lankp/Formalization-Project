/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Projection
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureTransform
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperShriekPullback

/-!
# The unit of a morphism and the unit at the structure sheaf

Let `g : Y' ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces.  By the
projection formula, the unit `E ⟶ Rg_*Lg^*E` for `E ∈ D_qc(Y)` is the derived tensor product of
the unit `𝒪_Y ⟶ Rg_*𝒪_{Y'}` with `E`.  Hence its cone is the derived tensor product of the cone of
`𝒪_Y ⟶ Rg_*𝒪_{Y'}` with `E`, and it has a left inverse if `𝒪_Y ⟶ Rg_*𝒪_{Y'}` has one.

## Main results

* `DCAG.DirectImageLocalization.exists_iso_unit_app_eq`: the unit at `E`.
* `DCAG.DirectImageLocalization.exists_distinguished_unit_app_tensorObj`: its cone.
* `DCAG.DirectImageLocalization.isSplitMono_unit_app`: left inverses.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 5.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08IN.

## Tags

projection formula, derived direct image, unit, derived tensor product
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic DCAG.RelativelyQuasiPerfect

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y)

/-- The morphism `Lg^*(𝒪_Y ⊗^L E) ⟶ 𝒪_{Y'} ⊗^L Lg^*E` adjoint to the composite of
`η_{𝒪_Y} ⊗^L E` with the projection morphism is the canonical isomorphism: by a triangle identity,
the counit cancels the unit. -/
private theorem homEquiv_symm_structureUnit_comp_projection (E : D B S hS Y) :
    ((pullPushAdj g).homEquiv _ _).symm (((tensor Y).map (structureUnit g)).app E ≫
        smallEtaleProjectionFormulaMap B S hS g (structureObj Y') E) =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (structureObj Y, E) ≫
        ((tensor Y').map (pullStructureIso g).hom).app ((pull g).obj E) := by
  rw [smallEtaleProjectionFormulaMap_eq_homEquiv, Adjunction.homEquiv_naturality_left_symm,
    Equiv.symm_apply_apply, ← Category.assoc,
    ← Mates.pullTensorIso_naturality_left g (structureUnit g) E, Category.assoc]
  congr 1
  rw [DCAG.Cohomology.DerivedProjectionFormula.uncurry_map_id_right, ← NatTrans.comp_app,
    ← Functor.map_comp, Examples.Elliptic.pull_structureUnit_counit]

/-- The composite of `E ≅ 𝒪_Y ⊗^L E`, `η_{𝒪_Y} ⊗^L E`, the projection morphism and
`𝒪_{Y'} ⊗^L Lg^*E ≅ Lg^*E` is the unit of `E`: its adjoint is the identity of `Lg^*E`. -/
private theorem unit_app_eq (E : D B S hS Y) :
    (pullPushAdj g).unit.app E = (tensorLeftUnitor Y).inv.app E ≫
      ((tensor Y).map (structureUnit g)).app E ≫
        smallEtaleProjectionFormulaMap B S hS g (structureObj Y') E ≫
          (push g).map ((tensorLeftUnitor Y').hom.app ((pull g).obj E)) := by
  apply ((pullPushAdj g).homEquiv _ _).symm.injective
  have h := pullTensorIso_comp_tensorLeftUnitor g E
  have h₁ : ((pullPushAdj g).homEquiv _ _).symm ((pullPushAdj g).unit.app E) = 𝟙 _ :=
    (Equiv.symm_apply_eq _).2 ((pullPushAdj g).homEquiv_id E).symm
  rw [h₁, Adjunction.homEquiv_naturality_left_symm, ← Category.assoc (((tensor Y).map _).app E),
    Adjunction.homEquiv_naturality_right_symm, homEquiv_symm_structureUnit_comp_projection,
    Category.assoc]
  refine ((congrArg ((pull g).map ((tensorLeftUnitor Y).inv.app E) ≫ ·) h).trans ?_).symm
  rw [← Functor.map_comp, Iso.inv_hom_id_app]
  exact (pull g).map_id E

/-- **Lemma 5.1** (`lem:completion-unit-tensor`), the first assertion: let `g : Y' ⟶ Y` be
quasi-compact and quasi-separated and `E ∈ D_qc(Y)`.  There is an isomorphism
`σ_E : Rg_*𝒪_{Y'} ⊗^L E ⟶ Rg_*Lg^*E` such that the unit `E ⟶ Rg_*Lg^*E` is the composite of
`E ≅ 𝒪_Y ⊗^L E`, the morphism `η_{𝒪_Y} ⊗^L E` and `σ_E`.  Here `η_{𝒪_Y} : 𝒪_Y ⟶ Rg_*𝒪_{Y'}` is
`structureUnit g`, and `σ_E` is the projection morphism (Stacks, Tag 08IN, AxiomMath's
`isIso_smallEtaleProjectionFormulaMap`) followed by `𝒪_{Y'} ⊗^L Lg^*E ≅ Lg^*E`.

Source statement: "Let $g\colon Y^\prime \to Y$ be a quasi-compact quasi-separated morphism of
Noetherian algebraic spaces. Pick $E \in D_{\operatorname{qc}}(Y)$. Then there exists an isomorphism
$\sigma_E\colon \mathbf{R}g_\ast\mathcal{O}_{Y^\prime} \otimes^{\mathbf{L}} E \to
\mathbf{R}g_\ast\mathbf{L}g^\ast E$ such that the unit $\eta_E$ is the composite of
$E \cong \mathcal{O}_Y \otimes^{\mathbf{L}} E$, $\eta_{\mathcal{O}_Y} \otimes^{\mathbf{L}}
\operatorname{id}_E$, and $\sigma_E$."

The spaces need not be Noetherian. -/
@[paper Lan26m "lem:completion-unit-tensor"]
theorem exists_iso_unit_app_eq (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) {E : D B S hS Y} (hE : Dqc Y E) :
    ∃ σ : tensorObj ((push g).obj (structureObj Y')) E ≅ (push g).obj ((pull g).obj E),
      (pullPushAdj g).unit.app E = (tensorLeftUnitor Y).inv.app E ≫
        ((tensor Y).map (structureUnit g)).app E ≫ σ.hom := by
  have := isIso_smallEtaleProjectionFormulaMap B S hS g hqc hqs _ (Dqc_structureObj Y') E hE
  exact ⟨asIso (smallEtaleProjectionFormulaMap B S hS g (structureObj Y') E) ≪≫
    (push g).mapIso ((tensorLeftUnitor Y').app ((pull g).obj E)), unit_app_eq g E⟩

/-- A morphism that is isomorphic to the first morphism of a distinguished triangle has the same
cone. -/
private theorem exists_distinguished_of_eq {C : Type*} [Category* C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {T : Triangle C} (hT : T ∈ distTriang C) {X₁ X₂ : C} (s : X₁ ≅ T.obj₁) (t : T.obj₂ ≅ X₂)
    {u : X₁ ⟶ X₂} (hu : u = s.hom ≫ T.mor₁ ≫ t.hom) :
    ∃ (b : X₂ ⟶ T.obj₃) (c : T.obj₃ ⟶ X₁⟦(1 : ℤ)⟧), Triangle.mk u b c ∈ distTriang C :=
  ⟨t.inv ≫ T.mor₂, T.mor₃ ≫ s.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ s t.symm (Iso.refl _) (by simp [hu]) (by simp)
      (by simp [← Functor.map_comp]))⟩

/-- **Lemma 5.1** (`lem:completion-unit-tensor`), the second assertion: if `K` is a cone of
`η_{𝒪_Y} : 𝒪_Y ⟶ Rg_*𝒪_{Y'}`, then `K ⊗^L E` is a cone of the unit `E ⟶ Rg_*Lg^*E`, for
`E ∈ D_qc(Y)`.

Source statement: "In particular, if $K$ is a cone of $\eta_{\mathcal{O}_Y}$, then
$K \otimes^{\mathbf{L}} E$ is a cone of $\eta_E$." -/
@[paper Lan26m "lem:completion-unit-tensor" "(cones)"]
theorem exists_distinguished_unit_app_tensorObj (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) {K : D B S hS Y}
    {k : (push g).obj (structureObj Y') ⟶ K} {d : K ⟶ (structureObj Y)⟦(1 : ℤ)⟧}
    (hK : Triangle.mk (structureUnit g) k d ∈ distTriang _) {E : D B S hS Y} (hE : Dqc Y E) :
    ∃ (b : (push g).obj ((pull g).obj E) ⟶ tensorObj K E) (c : tensorObj K E ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ((pullPushAdj g).unit.app E) b c ∈ distTriang _ := by
  obtain ⟨σ, hσ⟩ := exists_iso_unit_app_eq g hqc hqs hE
  have h := ((tensor Y).flip.obj E).map_distinguished _ hK
  exact exists_distinguished_of_eq h ((tensorLeftUnitor Y).app E).symm σ hσ

/-- **Lemma 5.1** (`lem:completion-unit-tensor`), the last assertion: if
`η_{𝒪_Y} : 𝒪_Y ⟶ Rg_*𝒪_{Y'}` has a left inverse, then so does the unit `E ⟶ Rg_*Lg^*E`, for
`E ∈ D_qc(Y)`.

Source statement: "Moreover, if $\eta_{\mathcal{O}_Y}$ has a left inverse, then so does
$\eta_E$." -/
@[paper Lan26m "lem:completion-unit-tensor" "(left inverses)"]
theorem isSplitMono_unit_app (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) (h : IsSplitMono (structureUnit g)) {E : D B S hS Y}
    (hE : Dqc Y E) : IsSplitMono ((pullPushAdj g).unit.app E) := by
  obtain ⟨σ, hσ⟩ := exists_iso_unit_app_eq g hqc hqs hE
  have : IsSplitMono (((tensor Y).map (structureUnit g)).app E) :=
    inferInstanceAs (IsSplitMono (((tensor Y).flip.obj E).map (structureUnit g)))
  rw [hσ]
  infer_instance

end DCAG.DirectImageLocalization
