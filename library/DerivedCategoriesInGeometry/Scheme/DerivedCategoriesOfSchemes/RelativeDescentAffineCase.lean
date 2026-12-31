/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentAffineCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeRestriction
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.ColimitHom
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsSelfIso
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.Schemes.Modules.TildeExactness

/-!
# Descent of derived morphisms over an affine open of the fixed stage

Consider a relative descent situation (`AlgebraicGeometry.RelativeDescentSituation`, [Stacks, Tag
0DI6]): a limit `S = lim Sᵢ` of quasi-compact and quasi-separated schemes with affine transition
morphisms, a flat morphism `X₀ ⟶ S₀` of finite presentation over one stage, and its base changes
`Xᵢ` and `X` to `Sᵢ` and `S`.  Let `W₀` be an affine open of `S₀` and `V₀` an affine open of `X₀`
contained in the preimage of `W₀`.  The parts `Vᵢ` and `V` of `Xᵢ` and `X` over `V₀` are the spectra
of `Rᵢ ⊗_{R₀} A₀` and `R ⊗_{R₀} A₀`, with `R₀ = Γ(W₀)`, `Rᵢ = Γ(gᵢ⁻¹(W₀))`, `R = colim Rᵢ` and
`A₀ = Γ(V₀)`.  If the morphism sets of the derived categories of `Vᵢ` and `V` are identified with
those of these rings, the descent of morphisms in the derived categories of rings ([Stacks, Tag
0DHX]) gives `colim Hom(K|_{Vᵢ}, L|_{Vᵢ}) = Hom(K|_V, L|_V)`, for `K` given by a pseudo-coherent
object of `D(A₀)` and `L` by one of finite Tor dimension over `R₀`.

## Main definitions

* `AlgebraicGeometry.derivedTildeObj`: the complex of sheaves on `Spec R` of an object of `D(R)`.
* `AlgebraicGeometry.RelativeDescentSituation.AffineDerivedHomEquiv`: objects of `D(A₀)` for
  `K₀|_{V₀}` and `L₀|_{V₀}` and bijections between the morphism sets over the schemes and over the
  rings.
* `AlgebraicGeometry.RelativeDescentSituation.AffineDerivedHomEquiv.IsNatural`: these bijections
  commute with the transition maps and with the maps to the limit.
* `AlgebraicGeometry.RelativeDescentSituation.stageSpecIso`,
  `AlgebraicGeometry.RelativeDescentSituation.limitSpecIso`: the isomorphisms
  `Vᵢ ≅ Spec (Rᵢ ⊗_{R₀} A₀)` and `V ≅ Spec (R ⊗_{R₀} A₀)`.

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.stageSpecIso_hom_comp`,
  `AlgebraicGeometry.RelativeDescentSituation.limitSpecIso_hom_comp`: the morphisms `Vᵢ ⟶ V₀` and
  `V ⟶ V₀` are the spectra of `A₀ ⟶ Rᵢ ⊗_{R₀} A₀` and `A₀ ⟶ R ⊗_{R₀} A₀`.
* `AlgebraicGeometry.RelativeDescentSituation.restrictHomDescent_of_affineDerivedHomEquiv`: descent
  of derived morphisms over `V₀`, given natural bijections as above.

## Implementation notes

`AlgebraicGeometry.derivedTildeObj` is stated for a variable `R : CommRingCat`: Lean finds no
instance about `AlgebraicGeometry.tilde.functor` at `CommRingCat.of A`.

## References

* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.TorAmplitude
open scoped TensorProduct
open CochainComplex.DerivedExtensionScalars
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-! ### The complex of sheaves of an object of `D(R)` -/

/-- The object `M^~` of `D(𝒪_{Spec R})` for an object `M` of `D(R)`. -/
def derivedTildeObj (R : CommRingCat.{u}) (M : DerivedCategory (ModuleCat.{u} R)) :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing (Spec R).toRingedSpace)) :=
  (tilde.functor R).mapDerivedCategory.obj M

/-- **If `E` has quasi-coherent cohomology sheaves, so has `E⟦m⟧`.** -/
theorem isQuasicoherent_homology_shift {X : Scheme.{u}} (E : DerivedCategory X.Modules)
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsQuasicoherent)
    (m n : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj (E⟦m⟧)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (((DerivedCategory.homologyFunctor X.Modules 0).shiftIso m n (m + n) rfl).app E).symm
    (hE (m + n))

/-- Let `f : X ⟶ Y` be a morphism of affine schemes and `e : A ≅ Γ(X)`.  If the map on global
sections of `f` is `a : Γ(Y) ⟶ A` followed by `e`, then `Spec a` corresponds to `f`. -/
theorem Scheme.isoSpec_trans_mapIso_hom_comp {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    {A : CommRingCat.{u}} (e : A ≅ Γ(X, ⊤)) (a : Γ(Y, ⊤) ⟶ A) (f : X ⟶ Y)
    (h : a ≫ e.hom = f.appTop) :
    (X.isoSpec ≪≫ Scheme.Spec.mapIso e.op).hom ≫ Spec.map a = f ≫ Y.isoSpec.hom := by
  simp [← Spec.map_comp, h, Scheme.isoSpec_hom_naturality]

/-- The isomorphism `M^~ ≅ N^~` of an isomorphism `M ≅ N` in `D(R)`. -/
def derivedTildeObjMapIso (R : CommRingCat.{u}) {M N : DerivedCategory (ModuleCat.{u} R)}
    (e : M ≅ N) : derivedTildeObj R M ≅ derivedTildeObj R N :=
  (tilde.functor R).mapDerivedCategory.mapIso e

end AlgebraicGeometry

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

attribute [local implicit_reducible] restrict

/-! ### Morphism sets over the schemes and over the rings -/

section Translation

variable (W₀ : (D.descent.system.obj (op D.descent.base)).Opens)
  (V₀ : D.X₀.left.Opens) (hV₀ : IsAffineOpen V₀) (hVW : V₀ ≤ D.X₀.hom ⁻¹ᵁ W₀)
  (K₀ L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))

/-- **The affine dictionary over `V₀`**: a pseudo-coherent object `𝕂` and an object `𝕃` of finite
Tor dimension over `Γ(W₀)` in `D(Γ(V₀))`, with bijections from the morphisms between the derived
pullbacks of `K₀|_{V₀}` and `L₀|_{V₀}` to `Vᵢ`, and to `V`, onto the morphisms between the derived
extensions of scalars of `𝕂` and `𝕃` to `Rᵢ ⊗_{R₀} Γ(V₀)`, and to `R ⊗_{R₀} Γ(V₀)`. -/
structure AffineDerivedHomEquiv where
  /-- The object `𝕂` of `D(Γ(V₀))` for `K₀|_{V₀}`. -/
  moduleFst : DerivedCategory (ModuleCat.{u} Γ(V₀.toScheme, ⊤))
  /-- The object `𝕃` of `D(Γ(V₀))` for `L₀|_{V₀}`. -/
  moduleSnd : DerivedCategory (ModuleCat.{u} Γ(V₀.toScheme, ⊤))
  /-- The object `𝕂` is pseudo-coherent over `Γ(V₀)`. -/
  isPseudoCoherent_moduleFst : DCAG.PseudoCoherence.IsPseudoCoherent moduleFst
  /-- The object `𝕃` has finite Tor dimension over `Γ(W₀)`. -/
  hasFiniteTorDimension_moduleSnd :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    HasFiniteTorDimensionCanonical Γ(W₀.toScheme, ⊤)
      ((ModuleCat.restrictScalars
        (algebraMap Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤))).mapDerivedCategory.obj moduleSnd)
  /-- The bijection between the morphism sets over `Vᵢ` and over `Rᵢ ⊗_{R₀} Γ(V₀)`. -/
  stageEquiv :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    ∀ i : D.LaterIndex,
      ((D.restrict V₀ hV₀.isCompact).homFunctor
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj K₀)
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj L₀)).obj i ≃
      (PseudoCoherence.stageDerivedObj (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i moduleFst ⟶
        PseudoCoherence.stageDerivedObj (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i moduleSnd)
  /-- The bijection between the morphism sets over `V` and over `R ⊗_{R₀} Γ(V₀)`. -/
  limitEquiv :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    ((D.restrict V₀ hV₀.isCompact).homCocone
        ((derivedPullback V₀.ι.toLRSHom.toShHom).obj K₀)
        ((derivedPullback V₀.ι.toLRSHom.toShHom).obj L₀)).pt ≃
      (PseudoCoherence.limitDerivedObj (D.baseRingAlgCocone W₀) Γ(V₀.toScheme, ⊤) moduleFst ⟶
        PseudoCoherence.limitDerivedObj (D.baseRingAlgCocone W₀) Γ(V₀.toScheme, ⊤) moduleSnd)

/-- **The affine dictionary is natural**: its bijections carry the maps that derived pullback along
`Vⱼ ⟶ Vᵢ` and `V ⟶ Vᵢ` induces on morphism sets to those of derived extension of scalars. -/
def AffineDerivedHomEquiv.IsNatural
    (a : D.AffineDerivedHomEquiv W₀ V₀ hV₀ hVW K₀ L₀) : Prop :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  (∀ {i j : D.LaterIndex} (f : i ⟶ j) (φ : _),
      a.stageEquiv j ((D.restrict V₀ hV₀.isCompact).homTransition
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj K₀)
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj L₀) (leOfHom f) φ) =
        PseudoCoherence.stageDerivedHomTransition (D.baseRingAlgDiagram W₀)
          Γ(V₀.toScheme, ⊤) f a.moduleFst a.moduleSnd (a.stageEquiv i φ)) ∧
    ∀ (i : D.LaterIndex) (φ : _),
      a.limitEquiv ((D.restrict V₀ hV₀.isCompact).homComparison
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj K₀)
          ((derivedPullback V₀.ι.toLRSHom.toShHom).obj L₀) i φ) =
        PseudoCoherence.stageDerivedHomComparison (D.baseRingAlgCocone W₀)
          Γ(V₀.toScheme, ⊤) i a.moduleFst a.moduleSnd (a.stageEquiv i φ)

/-- There is a natural affine dictionary over `V₀` for `K₀` and `L₀`. -/
def AffineRingTranslation : Prop :=
  ∃ a : D.AffineDerivedHomEquiv W₀ V₀ hV₀ hVW K₀ L₀, a.IsNatural

/-! ### The stages and the limit as spectra -/

/-- **The isomorphism `Vᵢ ≅ Spec (Rᵢ ⊗_{R₀} A₀)`.** -/
def stageSpecIso (hW₀ : IsAffineOpen W₀) (i : D.LaterIndex) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    (D.restrict V₀ hV₀.isCompact).schemeAt i ≅
      Spec (CommRingCat.of (PseudoCoherence.stageAlgebra
        (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i)) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).schemeAt i) :=
    D.isAffine_restrict_schemeAt V₀ hV₀ i
  Scheme.isoSpec _ ≪≫ Scheme.Spec.mapIso (D.stageAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀ i).op

/-- **The isomorphism `V ≅ Spec (R ⊗_{R₀} A₀)`.** -/
def limitSpecIso (hW₀ : IsAffineOpen W₀) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    (D.restrict V₀ hV₀.isCompact).limitScheme ≅
      Spec (CommRingCat.of
        ((D.baseRingAlgCocone W₀).pt ⊗[Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤))) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).limitScheme) :=
    D.isAffine_restrict_limitScheme V₀ hV₀
  Scheme.isoSpec _ ≪≫ Scheme.Spec.mapIso (D.limitAlgebraIsoSections W₀ V₀ hV₀ hVW hW₀).op

/-- The ring map `A₀ ⟶ Rᵢ ⊗_{R₀} A₀`, as a morphism of `CommRingCat`. -/
def stageAlgebraUnit (i : D.LaterIndex) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    Γ(V₀.toScheme, ⊤) ⟶ CommRingCat.of (PseudoCoherence.stageAlgebra
      (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  CommRingCat.ofHom
    (PseudoCoherence.baseToStageMap (D.baseRingAlgDiagram W₀) Γ(V₀.toScheme, ⊤) i)

/-- The ring map `A₀ ⟶ R ⊗_{R₀} A₀`, as a morphism of `CommRingCat`. -/
def limitAlgebraUnit :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    Γ(V₀.toScheme, ⊤) ⟶ CommRingCat.of
      ((D.baseRingAlgCocone W₀).pt ⊗[Γ(W₀.toScheme, ⊤)] Γ(V₀.toScheme, ⊤)) :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  CommRingCat.ofHom (PseudoCoherence.baseToLimitMap (D.baseRingAlgCocone W₀) Γ(V₀.toScheme, ⊤))

/-- **The morphism `Vᵢ ⟶ V₀` is the spectrum of `A₀ ⟶ Rᵢ ⊗_{R₀} A₀`.** -/
theorem stageSpecIso_hom_comp (hW₀ : IsAffineOpen W₀) (i : D.LaterIndex) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    haveI : IsAffine V₀.toScheme := hV₀
    (D.stageSpecIso W₀ V₀ hV₀ hVW hW₀ i).hom ≫
        Spec.map (D.stageAlgebraUnit W₀ V₀ hVW i) =
      (D.restrict V₀ hV₀.isCompact).toFixedStage i ≫ (Scheme.isoSpec V₀.toScheme).hom :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine V₀.toScheme := hV₀
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).schemeAt i) :=
    D.isAffine_restrict_schemeAt V₀ hV₀ i
  have : IsAffine (D.restrict V₀ hV₀.isCompact).X₀.left := D.isAffine_restrict_X₀ V₀ hV₀
  Scheme.isoSpec_trans_mapIso_hom_comp _ _ _
    (IsPushout.inr_isoIsPushout_hom _ _ _
      (D.isPushout_appTop_restrictToBasePreimage W₀ V₀ hV₀ hVW hW₀ i))

/-- **The morphism `V ⟶ V₀` is the spectrum of `A₀ ⟶ R ⊗_{R₀} A₀`.** -/
theorem limitSpecIso_hom_comp (hW₀ : IsAffineOpen W₀) :
    letI : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
      ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
    haveI : IsAffine V₀.toScheme := hV₀
    (D.limitSpecIso W₀ V₀ hV₀ hVW hW₀).hom ≫ Spec.map (D.limitAlgebraUnit W₀ V₀ hVW) =
      (D.restrict V₀ hV₀.isCompact).limitToFixedStage ≫ (Scheme.isoSpec V₀.toScheme).hom :=
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : IsAffine V₀.toScheme := hV₀
  have : IsAffine ((D.restrict V₀ hV₀.isCompact).limitScheme) :=
    D.isAffine_restrict_limitScheme V₀ hV₀
  have : IsAffine (D.restrict V₀ hV₀.isCompact).X₀.left := D.isAffine_restrict_X₀ V₀ hV₀
  Scheme.isoSpec_trans_mapIso_hom_comp _ _ _
    (IsPushout.inr_isoIsPushout_hom _ _ _
      (D.isPushout_appTop_restrictToBasePreimageLimit W₀ V₀ hV₀ hVW hW₀))

/-! ### Descent of derived morphisms -/

/-- **Descent of derived morphisms, [Stacks, Tag 0DI7], over an affine open of `X₀` lying over an
affine open of `S₀`**, given a natural affine dictionary. -/
theorem restrictHomDescent_of_affineDerivedHomEquiv (hW₀ : IsAffineOpen W₀)
    (a : D.AffineDerivedHomEquiv W₀ V₀ hV₀ hVW K₀ L₀) (ha : a.IsNatural) :
    D.RestrictHomDescent K₀ L₀ V₀ hV₀.isCompact := by
  let : Algebra Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    ((D.X₀.hom.resLE W₀ V₀ hVW).appTop).hom.toAlgebra
  have : Module.Flat Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    D.moduleFlat_appTop_resLE W₀ V₀ hVW hW₀ hV₀
  have : Algebra.FinitePresentation Γ(W₀.toScheme, ⊤) Γ(V₀.toScheme, ⊤) :=
    D.algebraFinitePresentation_appTop_resLE W₀ V₀ hVW hW₀ hV₀
  have : IsFiltered D.LaterIndex := D.isFiltered_laterIndex
  have hc := PseudoCoherence.isColimitMapCoconeUliftFunctor
    (D.isColimitBaseRingAlgCocone W₀ hW₀)
  obtain ⟨htransition, hcomparison⟩ := ha
  refine ⟨fun ψ ↦ ?_, fun i φ φ' hφ ↦ ?_⟩
  · obtain ⟨i, φr, hφr⟩ := PseudoCoherence.exists_stageDerivedHom
      (D.baseRingAlgDiagram W₀) (D.baseRingAlgCocone W₀) hc Γ(V₀.toScheme, ⊤)
      a.moduleFst a.moduleSnd a.isPseudoCoherent_moduleFst
      a.hasFiniteTorDimension_moduleSnd (a.limitEquiv ψ)
    exact ⟨i, (a.stageEquiv i).symm φr, a.limitEquiv.injective
      ((hcomparison i _).trans
        ((congrArg _ ((a.stageEquiv i).apply_symm_apply φr)).trans hφr))⟩
  · obtain ⟨j, f, hf⟩ := PseudoCoherence.exists_stageDerivedHomTransition_eq
      (D.baseRingAlgDiagram W₀) (D.baseRingAlgCocone W₀) hc Γ(V₀.toScheme, ⊤)
      a.moduleFst a.moduleSnd a.isPseudoCoherent_moduleFst
      a.hasFiniteTorDimension_moduleSnd i (a.stageEquiv i φ) (a.stageEquiv i φ')
      (((hcomparison i φ).symm.trans (congrArg a.limitEquiv hφ)).trans (hcomparison i φ'))
    exact ⟨j, leOfHom f, (a.stageEquiv j).injective
      ((htransition f φ).trans (hf.trans (htransition f φ').symm))⟩

/-- **Descent of derived morphisms, [Stacks, Tag 0DI7], over an affine open of `X₀` lying over an
affine open of `S₀`**, if there is a natural affine dictionary. -/
theorem restrictHomDescent_of_affineRingTranslation (hW₀ : IsAffineOpen W₀)
    (h : D.AffineRingTranslation W₀ V₀ hV₀ hVW K₀ L₀) :
    D.RestrictHomDescent K₀ L₀ V₀ hV₀.isCompact :=
  let ⟨a, ha⟩ := h
  D.restrictHomDescent_of_affineDerivedHomEquiv W₀ V₀ hV₀ hVW K₀ L₀ hW₀ a ha

end Translation

end AlgebraicGeometry.RelativeDescentSituation

end
