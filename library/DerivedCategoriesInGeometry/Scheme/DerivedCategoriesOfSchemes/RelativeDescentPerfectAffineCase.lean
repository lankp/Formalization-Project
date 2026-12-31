/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentPerfectAffineCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineCase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseOpen

/-!
# Descent of relatively perfect objects over an affine open of the fixed stage

Consider a relative descent situation (`AlgebraicGeometry.RelativeDescentSituation`,
[Stacks, Tag 0DI6]): a limit `S = lim Sᵢ` of quasi-compact and quasi-separated schemes with affine
transition morphisms, a flat morphism `X₀ ⟶ S₀` of finite presentation over one stage, and its base
changes `Xᵢ` and `X` to `Sᵢ` and `S`.  Let `W₀` be an affine open of `S₀`
and `V₀` an affine open of `X₀` contained in the preimage of `W₀`.  Write `R₀ = Γ(W₀)`,
`Rᵢ = Γ(gᵢ⁻¹(W₀))`, `R = colim Rᵢ` and `A₀ = Γ(V₀)`.  The parts `Vᵢ` and `V` of `Xᵢ` and `X` over
`V₀` are the spectra of `Rᵢ ⊗_{R₀} A₀` and `R ⊗_{R₀} A₀`, over the open subschemes
`gᵢ⁻¹(W₀) = Spec Rᵢ` of `Sᵢ` and `g⁻¹(W₀) = Spec R` of `S`.  Each `S`-perfect object of `D(𝒪_V)` is
the derived pullback of an `Sᵢ`-perfect object of some `D(𝒪_{Vᵢ})`.

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.stageArrowIso`,
  `AlgebraicGeometry.RelativeDescentSituation.limitArrowIso`: the morphisms `Vᵢ ⟶ gᵢ⁻¹(W₀)` and
  `V ⟶ g⁻¹(W₀)` as spectra of ring maps.

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.projection_comp_stageSpecIso_hom`: the projection
  `V ⟶ Vᵢ` is the spectrum of `Rᵢ ⊗_{R₀} A₀ ⟶ R ⊗_{R₀} A₀`.
* `restrictPerfectEssentiallySurjective_of_isAffineOpenOverAffine` in
  `AlgebraicGeometry.RelativeDescentSituation`: descent of relatively perfect objects over `V₀`.

## References

* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DI8](https://stacks.math.columbia.edu/tag/0DI8)
* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry StrictlyPerfect
open scoped TensorProduct
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

attribute [local implicit_reducible] restrict

variable (W₀ : (D.descent.system.obj (op D.descent.base)).Opens)
  (V₀ : D.X₀.left.Opens) (hV₀ : IsAffineOpen V₀) (hVW : V₀ ≤ D.X₀.hom ⁻¹ᵁ W₀)
  (hW₀ : IsAffineOpen W₀)

/-! ### The bases as spectra -/

/-- The isomorphism `g⁻¹(W₀) ≅ Spec R` for the preimage of `W₀` in the limit `S`. -/
def limitBaseSpecIso :
    (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀ : _).toScheme ≅
      Spec (CommRingCat.of (D.baseRingAlgCocone W₀).pt) :=
  have : IsAffine (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀ : _).toScheme :=
    D.isAffineOpen_preimage_baseProjection W₀ hW₀
  Scheme.isoSpec _

/-- The isomorphism `gᵢ⁻¹(W₀) ≅ Spec Rᵢ` for the preimage of `W₀` in the stage `Sᵢ`. -/
def stageBaseSpecIso (i : D.LaterIndex) :
    (D.baseMap i ⁻¹ᵁ W₀ : _).toScheme ≅ Spec (CommRingCat.of ((D.baseRingAlgDiagram W₀).obj i)) :=
  have : IsAffine (D.baseMap i ⁻¹ᵁ W₀ : _).toScheme := D.isAffineOpen_preimage_baseMap W₀ hW₀ i
  Scheme.isoSpec _

/-! ### The maps on global sections -/

/-- The composite `R ⟶ R ⊗_{R₀} A₀ ≅ Γ(V)` is the map on global sections of `V ⟶ g⁻¹(W₀)`. -/
theorem includeLeft_comp_limitAlgebraIsoSections_hom :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    CommRingCat.ofHom (algebraMap (D.baseRingAlgCocone W₀).pt
        ((D.baseRingAlgCocone W₀).pt ⊗[Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤))) ≫
        (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).hom =
      (D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW).appTop) :=
  IsPushout.inl_isoIsPushout_hom _ _ _
    (D.isPushout_appTop_restrictToBasePreimageLimit W₀ V₀ hV₀ hVW hW₀)

/-- The composite `Rᵢ ⟶ Rᵢ ⊗_{R₀} A₀ ≅ Γ(Vᵢ)` is the map on global sections of `Vᵢ ⟶ gᵢ⁻¹(W₀)`. -/
theorem includeLeft_comp_stageAlgebraIsoSections_hom (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    CommRingCat.ofHom (algebraMap ((D.baseRingAlgDiagram W₀).obj i)
        (PseudoCoherence.stageAlgebra (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i)) ≫
        (D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i).hom =
      (D.restrictToBasePreimage W₀ V₀ hV₀ hVW i).appTop) :=
  IsPushout.inl_isoIsPushout_hom _ _ _
    (D.isPushout_appTop_restrictToBasePreimage W₀ V₀ hV₀ hVW hW₀ i)

/-- The composite `A₀ ⟶ Rᵢ ⊗_{R₀} A₀ ≅ Γ(Vᵢ)` is the map on global sections of `Vᵢ ⟶ V₀`. -/
theorem includeRight_comp_stageAlgebraIsoSections_hom (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    D.stageAlgebraUnit W₀ V₀ hVW i ≫ (D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i).hom =
      ((D.restrict V₀ hV₀.isCompact).toFixedStage i).appTop) :=
  IsPushout.inr_isoIsPushout_hom _ _ _
    (D.isPushout_appTop_restrictToBasePreimage W₀ V₀ hV₀ hVW hW₀ i)

/-- The composite `A₀ ⟶ R ⊗_{R₀} A₀ ≅ Γ(V)` is the map on global sections of `V ⟶ V₀`. -/
theorem includeRight_comp_limitAlgebraIsoSections_hom :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    D.limitAlgebraUnit W₀ V₀ hVW ≫ (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).hom =
      ((D.restrict V₀ hV₀.isCompact).limitToFixedStage).appTop) :=
  IsPushout.inr_isoIsPushout_hom _ _ _
    (D.isPushout_appTop_restrictToBasePreimageLimit W₀ V₀ hV₀ hVW hW₀)

/-! ### The morphisms to the preimages of `W₀` as spectra -/

/-- **The morphism `V ⟶ g⁻¹(W₀)` is the spectrum of `R ⟶ R ⊗_{R₀} A₀`.** -/
theorem limitSpecIso_hom_comp_specMap :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    (D.limitSpecIso W₀ V₀ hV₀ hVW hW₀).hom ≫
        AffineRelativeTorAmplitude.specMap (D.baseRingAlgCocone W₀).pt
          ((D.baseRingAlgCocone W₀).pt ⊗[Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤)) =
      D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW ≫ (D.limitBaseSpecIso W₀ hW₀).hom) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).limitScheme) :=
    D.isAffine_restrict_limitScheme V₀ hV₀
  have : IsAffine (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀ : _).toScheme :=
    D.isAffineOpen_preimage_baseProjection W₀ hW₀
  Scheme.isoSpec_trans_mapIso_hom_comp (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀) _
    (D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW)
    (D.includeLeft_comp_limitAlgebraIsoSections_hom W₀ V₀ hV₀ hVW hW₀)

/-- **The morphism `Vᵢ ⟶ gᵢ⁻¹(W₀)` is the spectrum of `Rᵢ ⟶ Rᵢ ⊗_{R₀} A₀`.** -/
theorem stageSpecIso_hom_comp_specMap (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    (D.stageSpecIso W₀ V₀ hV₀ hVW hW₀ i).hom ≫
        AffineRelativeTorAmplitude.specMap ((D.baseRingAlgDiagram W₀).obj i)
          (PseudoCoherence.stageAlgebra (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i) =
      D.restrictToBasePreimage W₀ V₀ hV₀ hVW i ≫ (D.stageBaseSpecIso W₀ hW₀ i).hom) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).schemeAt i) :=
    D.isAffine_restrict_schemeAt V₀ hV₀ i
  have : IsAffine (D.baseMap i ⁻¹ᵁ W₀ : _).toScheme := D.isAffineOpen_preimage_baseMap W₀ hW₀ i
  Scheme.isoSpec_trans_mapIso_hom_comp (D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i) _
    (D.restrictToBasePreimage W₀ V₀ hV₀ hVW i)
    (D.includeLeft_comp_stageAlgebraIsoSections_hom W₀ V₀ hV₀ hVW hW₀ i)

/-! ### The projection to a stage as a spectrum -/

/-- The composites `Rᵢ ⟶ Rᵢ ⊗_{R₀} A₀ ⟶ R ⊗_{R₀} A₀` and `Rᵢ ⟶ R ⟶ R ⊗_{R₀} A₀` agree. -/
theorem includeLeft_comp_stageToLimitMap (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    CommRingCat.ofHom (algebraMap ((D.baseRingAlgDiagram W₀).obj i)
        (PseudoCoherence.stageAlgebra (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i)) ≫
        CommRingCat.ofHom (PseudoCoherence.stageToLimitMap (D.baseRingAlgCocone W₀)
          Γ(V₀.toScheme, ⊤) i) =
      (D.baseProjectionPreimage W₀ i).appTop ≫
        CommRingCat.ofHom (algebraMap (D.baseRingAlgCocone W₀).pt
          ((D.baseRingAlgCocone W₀).pt ⊗[Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤)))) := by
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  ext x
  exact Algebra.TensorProduct.map_tmul _ _ x 1

/-- The composite `A₀ ⟶ Rᵢ ⊗_{R₀} A₀ ⟶ R ⊗_{R₀} A₀` is the map `A₀ ⟶ R ⊗_{R₀} A₀`. -/
theorem includeRight_comp_stageToLimitMap (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    D.stageAlgebraUnit W₀ V₀ hVW i ≫
        CommRingCat.ofHom (PseudoCoherence.stageToLimitMap (D.baseRingAlgCocone W₀)
          Γ(V₀.toScheme, ⊤) i) =
      D.limitAlgebraUnit W₀ V₀ hVW) := by
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  ext x
  change (PseudoCoherence.stageToLimitMap (D.baseRingAlgCocone W₀) Γ(V₀.toScheme, ⊤) i)
    ((1 : (D.baseRingAlgDiagram W₀).obj i) ⊗ₜ x) = 1 ⊗ₜ x
  simp [PseudoCoherence.stageToLimitMap]

/-- The two maps `Rᵢ ⊗_{R₀} A₀ ⟶ Γ(V)`, through `Γ(Vᵢ)` and through `R ⊗_{R₀} A₀`, agree on `Rᵢ`. -/
private theorem includeLeft_comp_stageAlgebraIsoSections_hom_comp_projection (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    CommRingCat.ofHom (algebraMap ((D.baseRingAlgDiagram W₀).obj i)
        (PseudoCoherence.stageAlgebra (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i)) ≫
        (D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i).hom ≫
          ((D.restrict V₀ hV₀.isCompact).projection i).appTop =
      CommRingCat.ofHom (algebraMap ((D.baseRingAlgDiagram W₀).obj i)
        (PseudoCoherence.stageAlgebra (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i)) ≫
        CommRingCat.ofHom (PseudoCoherence.stageToLimitMap (D.baseRingAlgCocone W₀)
          Γ(V₀.toScheme, ⊤) i) ≫ (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).hom) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have e₁ := (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ((D.restrict V₀ hV₀.isCompact).projection i).appTop)
      (D.includeLeft_comp_stageAlgebraIsoSections_hom W₀ V₀ hV₀ hVW hW₀ i))
  have e₂ : (D.restrictToBasePreimage W₀ V₀ hV₀ hVW i).appTop ≫
        ((D.restrict V₀ hV₀.isCompact).projection i).appTop =
      (D.baseProjectionPreimage W₀ i).appTop ≫
        (D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW).appTop :=
    congrArg Scheme.Hom.appTop
      (D.restrictToBasePreimageLimit_comp_baseProjectionPreimage W₀ V₀ hV₀ hVW i).symm
  have e₃ := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).hom)
      (D.includeLeft_comp_stageToLimitMap W₀ V₀ hVW i)).trans
      ((Category.assoc _ _ _).trans (congrArg ((D.baseProjectionPreimage W₀ i).appTop ≫ ·)
        (D.includeLeft_comp_limitAlgebraIsoSections_hom W₀ V₀ hV₀ hVW hW₀))))
  e₁.trans (e₂.trans e₃.symm)

/-- The two maps `Rᵢ ⊗_{R₀} A₀ ⟶ Γ(V)`, through `Γ(Vᵢ)` and through `R ⊗_{R₀} A₀`, agree on `A₀`. -/
private theorem stageAlgebraUnit_comp_stageAlgebraIsoSections_hom_comp_projection
    (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    D.stageAlgebraUnit W₀ V₀ hVW i ≫ (D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i).hom ≫
          ((D.restrict V₀ hV₀.isCompact).projection i).appTop =
      D.stageAlgebraUnit W₀ V₀ hVW i ≫
        CommRingCat.ofHom (PseudoCoherence.stageToLimitMap (D.baseRingAlgCocone W₀)
          Γ(V₀.toScheme, ⊤) i) ≫ (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).hom) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have e₁ := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ((D.restrict V₀ hV₀.isCompact).projection i).appTop)
      (D.includeRight_comp_stageAlgebraIsoSections_hom W₀ V₀ hV₀ hVW hW₀ i)).trans
      (congrArg Scheme.Hom.appTop
        ((D.restrict V₀ hV₀.isCompact).projection_comp_toFixedStage i)))
  have e₂ := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).hom)
      (D.includeRight_comp_stageToLimitMap W₀ V₀ hVW i)).trans
      (D.includeRight_comp_limitAlgebraIsoSections_hom W₀ V₀ hV₀ hVW hW₀))
  e₁.trans e₂.symm

/-- **On global sections, the projection `V ⟶ Vᵢ` is the map `Rᵢ ⊗_{R₀} A₀ ⟶ R ⊗_{R₀} A₀`.** -/
theorem stageAlgebraIsoSections_hom_comp_projection_appTop (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    (D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i).hom ≫
        ((D.restrict V₀ hV₀.isCompact).projection i).appTop =
      CommRingCat.ofHom (PseudoCoherence.stageToLimitMap (D.baseRingAlgCocone W₀)
          Γ(V₀.toScheme, ⊤) i) ≫ (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).hom) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  (CommRingCat.isPushout_tensorProduct Γ(W₀.toScheme, ⊤) ((D.baseRingAlgDiagram W₀).obj i)
    Γ(V₀.toScheme, ⊤)).hom_ext
    (D.includeLeft_comp_stageAlgebraIsoSections_hom_comp_projection W₀ V₀ hV₀ hVW hW₀ i)
    (D.stageAlgebraUnit_comp_stageAlgebraIsoSections_hom_comp_projection W₀ V₀ hV₀ hVW hW₀ i)

/-- **The projection `V ⟶ Vᵢ` is the spectrum of `Rᵢ ⊗_{R₀} A₀ ⟶ R ⊗_{R₀} A₀`.** -/
theorem projection_comp_stageSpecIso_hom (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    (D.restrict V₀ hV₀.isCompact).projection i ≫ (D.stageSpecIso W₀ V₀ hV₀ hVW hW₀ i).hom =
      (D.limitSpecIso W₀ V₀ hV₀ hVW hW₀).hom ≫
        Spec.map (CommRingCat.ofHom (PseudoCoherence.stageToLimitMap (D.baseRingAlgCocone W₀)
          Γ(V₀.toScheme, ⊤) i))) := by
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).schemeAt i) :=
    D.isAffine_restrict_schemeAt V₀ hV₀ i
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).limitScheme) :=
    D.isAffine_restrict_limitScheme V₀ hV₀
  calc (D.restrict V₀ hV₀.isCompact).projection i ≫
        (((D.restrict V₀ hV₀.isCompact).schemeAt i).isoSpec.hom ≫
          Spec.map (D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i).hom)
      = ((D.restrict V₀ hV₀.isCompact).limitScheme.isoSpec.hom ≫
          Spec.map ((D.restrict V₀ hV₀.isCompact).projection i).appTop) ≫
          Spec.map (D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i).hom := by
        rw [← Category.assoc, Scheme.isoSpec_hom_naturality]
    _ = (D.restrict V₀ hV₀.isCompact).limitScheme.isoSpec.hom ≫
          Spec.map ((D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i).hom ≫
            ((D.restrict V₀ hV₀.isCompact).projection i).appTop) := by
        rw [Spec.map_comp, Category.assoc]
    _ = (D.restrict V₀ hV₀.isCompact).limitScheme.isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (PseudoCoherence.stageToLimitMap (D.baseRingAlgCocone W₀)
            Γ(V₀.toScheme, ⊤) i) ≫ (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).hom) := by
        rw [D.stageAlgebraIsoSections_hom_comp_projection_appTop W₀ V₀ hV₀ hVW hW₀ i]
    _ = ((D.restrict V₀ hV₀.isCompact).limitScheme.isoSpec.hom ≫
          Spec.map (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).hom) ≫
          Spec.map (CommRingCat.ofHom (PseudoCoherence.stageToLimitMap (D.baseRingAlgCocone W₀)
            Γ(V₀.toScheme, ⊤) i)) := by
        rw [Spec.map_comp, Category.assoc]

/-! ### The morphisms to the preimages of `W₀` as arrows -/

/-- The isomorphism of the arrows `V ⟶ g⁻¹(W₀)` and `Spec (R ⊗_{R₀} A₀) ⟶ Spec R`. -/
def limitArrowIso :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    Arrow.mk (D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW) ≅
      Arrow.mk (AffineRelativeTorAmplitude.specMap (D.baseRingAlgCocone W₀).pt
        ((D.baseRingAlgCocone W₀).pt ⊗[Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤)))) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  Arrow.isoMk (D.limitSpecIso W₀ V₀ hV₀ hVW hW₀) (D.limitBaseSpecIso W₀ hW₀)
    (D.limitSpecIso_hom_comp_specMap W₀ V₀ hV₀ hVW hW₀)

/-- The isomorphism of the arrows `Vᵢ ⟶ gᵢ⁻¹(W₀)` and `Spec (Rᵢ ⊗_{R₀} A₀) ⟶ Spec Rᵢ`. -/
def stageArrowIso (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    Arrow.mk (D.restrictToBasePreimage W₀ V₀ hV₀ hVW i) ≅
      Arrow.mk (AffineRelativeTorAmplitude.specMap ((D.baseRingAlgDiagram W₀).obj i)
        (PseudoCoherence.stageAlgebra (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i))) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  Arrow.isoMk (D.stageSpecIso W₀ V₀ hV₀ hVW hW₀ i) (D.stageBaseSpecIso W₀ hW₀ i)
    (D.stageSpecIso_hom_comp_specMap W₀ V₀ hV₀ hVW hW₀ i)

/-- The morphism `V ⟶ g⁻¹(W₀)` is the composite
`V ≅ Spec (R ⊗_{R₀} A₀) ⟶ Spec R ≅ g⁻¹(W₀)`. -/
theorem restrictToBasePreimageLimit_eq :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW =
      ((D.limitSpecIso W₀ V₀ hV₀ hVW hW₀).hom ≫
        AffineRelativeTorAmplitude.specMap (D.baseRingAlgCocone W₀).pt
          ((D.baseRingAlgCocone W₀).pt ⊗[Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤))) ≫
        (D.limitBaseSpecIso W₀ hW₀).inv) :=
  (Iso.eq_comp_inv _).2 (D.limitSpecIso_hom_comp_specMap W₀ V₀ hV₀ hVW hW₀).symm

/-- The morphism `Vᵢ ⟶ gᵢ⁻¹(W₀)` is the composite
`Vᵢ ≅ Spec (Rᵢ ⊗_{R₀} A₀) ⟶ Spec Rᵢ ≅ gᵢ⁻¹(W₀)`. -/
theorem restrictToBasePreimage_eq (i : D.LaterIndex) :
    (letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    D.restrictToBasePreimage W₀ V₀ hV₀ hVW i =
      ((D.stageSpecIso W₀ V₀ hV₀ hVW hW₀ i).hom ≫
        AffineRelativeTorAmplitude.specMap ((D.baseRingAlgDiagram W₀).obj i)
          (PseudoCoherence.stageAlgebra (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i)) ≫
        (D.stageBaseSpecIso W₀ hW₀ i).inv) :=
  (Iso.eq_comp_inv _).2 (D.stageSpecIso_hom_comp_specMap W₀ V₀ hV₀ hVW hW₀ i).symm

include hW₀ in
/-- The morphism `V ⟶ g⁻¹(W₀)` is flat and locally of finite presentation. -/
theorem flat_and_locallyOfFinitePresentation_restrictToBasePreimageLimit :
    Flat (D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW) ∧
      LocallyOfFinitePresentation (D.restrictToBasePreimageLimit W₀ V₀ hV₀ hVW) := by
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : Module.Flat Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    D.moduleFlat_appTop_resLE W₀ V₀ hVW hW₀ hV₀
  have : Algebra.FinitePresentation Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    D.algebraFinitePresentation_appTop_resLE W₀ V₀ hVW hW₀ hV₀
  rw [D.restrictToBasePreimageLimit_eq W₀ V₀ hV₀ hVW hW₀]
  exact ⟨inferInstance, inferInstance⟩

include hW₀ in
/-- The morphism `Vᵢ ⟶ gᵢ⁻¹(W₀)` is flat and locally of finite presentation. -/
theorem flat_and_locallyOfFinitePresentation_restrictToBasePreimage (i : D.LaterIndex) :
    Flat (D.restrictToBasePreimage W₀ V₀ hV₀ hVW i) ∧
      LocallyOfFinitePresentation (D.restrictToBasePreimage W₀ V₀ hV₀ hVW i) := by
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : Module.Flat Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    D.moduleFlat_appTop_resLE W₀ V₀ hVW hW₀ hV₀
  have : Algebra.FinitePresentation Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    D.algebraFinitePresentation_appTop_resLE W₀ V₀ hVW hW₀ hV₀
  rw [D.restrictToBasePreimage_eq W₀ V₀ hV₀ hVW hW₀ i]
  exact ⟨inferInstance, inferInstance⟩

/-! ### Descent of relatively perfect objects -/

/-- Relative perfectness is invariant under an isomorphism of arrows of schemes. -/
private theorem isPerfectRelativeTo_iff_of_arrowIso {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} [Flat f] [LocallyOfFinitePresentation f] [Flat f']
    [LocallyOfFinitePresentation f'] [CompactSpace X.carrier] (φ : Arrow.mk f ≅ Arrow.mk f')
    (E : DerivedCategory (OXMod.{u, u} X'.toRingedSpace)) :
    f.IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _)
        ((derivedPullback φ.hom.left.toLRSHom.toShHom).obj E) ↔
      f'.IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u} _) E :=
  Scheme.Hom.isPerfectRelativeTo_arrowIso_iff f f' (Scheme.forgetToRingedSpace.mapArrow.mapIso φ) E

/-- Let `E` be an object of `D(𝒪_V)` whose derived pullback along `Spec (R ⊗_{R₀} A₀) ≅ V` is the
derived pullback of an object `Ei` over `Spec (Rᵢ ⊗_{R₀} A₀)`.  Then `E` is the derived pullback
along `V ⟶ Vᵢ` of that of `Ei` along `Vᵢ ≅ Spec (Rᵢ ⊗_{R₀} A₀)`. -/
private def derivedPullbackProjectionStageSpecIso (i : D.LaterIndex)
    (E : DerivedCategory (OXMod.{u, u} (D.restrict V₀ hV₀.isCompact).limitScheme.toRingedSpace)) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    ∀ (Ei : DerivedCategory (OXMod.{u, u} (Spec (CommRingCat.of (PseudoCoherence.stageAlgebra
        (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i))).toRingedSpace)),
      ((derivedPullback (Spec.map (CommRingCat.ofHom (PseudoCoherence.stageToLimitMap
          (D.baseRingAlgCocone W₀) Γ(V₀.toScheme, ⊤) i))).toLRSHom.toShHom).obj Ei ≅
        (derivedPullback (D.limitSpecIso W₀ V₀ hV₀ hVW hW₀).inv.toLRSHom.toShHom).obj E) →
      ((derivedPullback ((D.restrict V₀ hV₀.isCompact).projection i).toLRSHom.toShHom).obj
          ((derivedPullback (D.stageSpecIso W₀ V₀ hV₀ hVW hW₀ i).hom.toLRSHom.toShHom).obj Ei) ≅
        E) :=
  letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  fun Ei e ↦
  (DCAG.DerivedPullback.schemeFactorIso ((D.restrict V₀ hV₀.isCompact).projection i)
      (D.stageSpecIso W₀ V₀ hV₀ hVW hW₀ i).hom _
      (D.projection_comp_stageSpecIso_hom W₀ V₀ hV₀ hVW hW₀ i)).app Ei ≪≫
    ((DCAG.DerivedPullback.schemeFactorIso (D.limitSpecIso W₀ V₀ hV₀ hVW hW₀).hom
      (Spec.map (CommRingCat.ofHom (PseudoCoherence.stageToLimitMap (D.baseRingAlgCocone W₀)
        Γ(V₀.toScheme, ⊤) i))) _ rfl).app Ei).symm ≪≫
    (derivedPullback (D.limitSpecIso W₀ V₀ hV₀ hVW hW₀).hom.toLRSHom.toShHom).mapIso e ≪≫
    (DCAG.Cohomology.TorAmplitude.derivedPullbackHomCompInvIso
      (Scheme.forgetToRingedSpace.mapIso (D.limitSpecIso W₀ V₀ hV₀ hVW hW₀)).symm).app E

include hW₀ hVW in
/-- **Descent of relatively perfect objects, [Stacks, Tag 0DI8], over an affine open `V₀` of `X₀`
contained in the preimage of an affine open `W₀` of `S₀`.** -/
theorem restrictPerfectEssentiallySurjective_of_le_preimage :
    D.RestrictPerfectEssentiallySurjective V₀ hV₀.isCompact := by
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : Module.Flat Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    D.moduleFlat_appTop_resLE W₀ V₀ hVW hW₀ hV₀
  have : Algebra.FinitePresentation Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    D.algebraFinitePresentation_appTop_resLE W₀ V₀ hVW hW₀ hV₀
  have : IsFiltered D.LaterIndex := D.isFiltered_laterIndex
  have := D.flat
  have : LocallyOfFinitePresentation D.X₀.hom := D.finitePresentation.locallyOfFinitePresentation
  have : IsAffine (D.restrict V₀ hV₀.isCompact).limitScheme :=
    D.isAffine_restrict_limitScheme V₀ hV₀
  obtain ⟨_, _⟩ :=
    D.flat_and_locallyOfFinitePresentation_restrictToBasePreimageLimit W₀ V₀ hV₀ hVW hW₀
  intro E hE
  have h₁ := (Scheme.Hom.isPerfectRelativeTo_baseOpen_iff _
    (D.descent.limitCone.π.app (op D.descent.base) ⁻¹ᵁ W₀).ι
    (D.restrictToBasePreimageLimit_comp_ι W₀ V₀ hV₀ hVW) E).1 hE
  obtain ⟨i, Ei, hEi, ⟨e⟩⟩ := AffinePerfectDescent.exists_isPerfectRelativeTo_stage
    _ (D.baseRingAlgCocone W₀) (PseudoCoherence.isColimitMapCoconeUliftFunctor
      (D.isColimitBaseRingAlgCocone W₀ hW₀)) Γ(V₀.toScheme, ⊤) _
    ((isPerfectRelativeTo_iff_of_arrowIso (D.limitArrowIso W₀ V₀ hV₀ hVW hW₀).symm E).2 h₁)
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).schemeAt i) :=
    D.isAffine_restrict_schemeAt V₀ hV₀ i
  obtain ⟨_, _⟩ :=
    D.flat_and_locallyOfFinitePresentation_restrictToBasePreimage W₀ V₀ hV₀ hVW hW₀ i
  exact ⟨i, (derivedPullback (D.stageSpecIso W₀ V₀ hV₀ hVW hW₀ i).hom.toLRSHom.toShHom).obj Ei,
    (Scheme.Hom.isPerfectRelativeTo_baseOpen_iff (D.restrictToBasePreimage W₀ V₀ hV₀ hVW i)
      (D.baseMap i ⁻¹ᵁ W₀).ι (D.restrictToBasePreimage_comp_ι W₀ V₀ hV₀ hVW i) _).2
      ((isPerfectRelativeTo_iff_of_arrowIso (D.stageArrowIso W₀ V₀ hV₀ hVW hW₀ i) Ei).2 hEi),
    ⟨D.derivedPullbackProjectionStageSpecIso W₀ V₀ hV₀ hVW hW₀ i E Ei e⟩⟩

/-- **Descent of relatively perfect objects, [Stacks, Tag 0DI8], over an affine open of `X₀` lying
over an affine open of `S₀`.** -/
theorem restrictPerfectEssentiallySurjective_of_isAffineOpenOverAffine
    (hQ : D.IsAffineOpenOverAffine V₀) :
    D.RestrictPerfectEssentiallySurjective V₀ hV₀.isCompact := by
  obtain ⟨W₀, hW₀, hVW⟩ := hQ
  exact D.restrictPerfectEssentiallySurjective_of_le_preimage W₀ V₀ hV₀ hVW hW₀

end AlgebraicGeometry.RelativeDescentSituation

end
