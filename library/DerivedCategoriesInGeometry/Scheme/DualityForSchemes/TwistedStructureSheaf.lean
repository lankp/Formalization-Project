/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedFourierMukai
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeSheafPseudoCoherentHomQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AnyModelRightAdjoint.QcqsRightAdjointAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.InternalHom.LocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedStructureSheaf.Defs
public import Preliminaries.Categories.Adjunction.RepresentableOfAdjunction
public import SchemeTheory.ResolutionOfSurfaces.Duality.ExceptionalDualizingSheafIdentification

/-!
# The twisted inverse image of the structure sheaf

Let $g \colon X \to Y$ be a morphism of quasi-compact and quasi-separated schemes and let
$g^\times$ be the right adjoint of $\mathbf{R}g_*$ on complexes with quasi-coherent cohomology
([Stacks, Tag 0A9E]).  AxiomMath constructs $g^\times$ on a locally small model of the derived
category.  This file transports it to the standard model and describes the functor which
$\mathbf{R}\mathcal{H}om(E, g^\times\mathcal{O}_Y)$ represents.

## Main results

* `AlgebraicGeometry.Scheme.Hom.derivedQuasiCoherent_relativeDual`: this complex has quasi-coherent
  cohomology for pseudo-coherent $E$.
* `AlgebraicGeometry.Scheme.Hom.relativeDualRepresentableBy`: it represents
  $M \mapsto \operatorname{Hom}(\mathbf{R}g_*(M \otimes^{\mathbf{L}} E), \mathcal{O}_Y)$.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 08J8, 0A6H, 0A9E, 0A9I.
-/

@[expose] public noncomputable section

open CategoryTheory DerivedCategoryB Limits DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y]

/-- The functor $\mathbf{R}g_*$ on the complexes with quasi-coherent cohomology. -/
abbrev derivedPushforwardQc : quasiCoherentDerivedCategory X ⥤ quasiCoherentDerivedCategory Y :=
  AnyModel.restrictedDerivedPushforward g (HasDerivedCategory.standard _)
    (HasDerivedCategory.standard _)

/-- The adjunction $\mathbf{R}g_* \dashv g^\times$ ([Stacks, Tag 0A9E]). -/
def twistedInverseImageQcAdj : g.derivedPushforwardQc ⊣ g.twistedInverseImageQc :=
  let a := AnyModel.quasiCoherentDerivedPushforwardModelIso g (HasDerivedCategory.standard _)
    (HasDerivedCategory.standard _) (Scheme.Modules.hasDerivedCategory X)
    (Scheme.Modules.hasDerivedCategory Y)
    (AnyModel.isQuasicoherent_homology_derivedPushforward_of_qcqs g _ _)
    (AnyModel.isQuasicoherent_homology_derivedPushforward_of_qcqs g _ _)
  (((X.quasiCoherentModelEquiv.toAdjunction.comp (AnyModel.twistedInverseImageAdjunction g
      (Scheme.Modules.hasDerivedCategory X) (Scheme.Modules.hasDerivedCategory Y))).ofNatIsoLeft
      a.symm).comp Y.quasiCoherentModelEquiv.symm.toAdjunction).ofNatIsoLeft
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ Y.quasiCoherentModelEquiv.unitIso.symm ≪≫
      Functor.rightUnitor _)

omit [CompactSpace X] [QuasiSeparatedSpace X] in
/-- Vanishing of a cohomology sheaf does not depend on the model of the derived category. -/
theorem _root_.AlgebraicGeometry.Scheme.isZero_homology_quasiCoherentModelEquiv_iff
    (K : quasiCoherentDerivedCategory X) (n : ℤ) :
    IsZero ((@DerivedCategory.homologyFunctor X.Modules _ _
        (Scheme.Modules.hasDerivedCategory X) n).obj
        (X.quasiCoherentModelEquiv.functor.obj K).obj) ↔
      IsZero ((DerivedCategory.homologyFunctor X.Modules n).obj K.obj) :=
  ((DCAG.DerivedModel.modelEquivCompHomologyFunctorIso (HasDerivedCategory.standard _)
    (Scheme.Modules.hasDerivedCategory X) n).app K.obj).isZero_iff

/-- The functor $g^\times$ preserves the complexes which are bounded below ([Stacks,
Tag 0A9I]). -/
theorem isBoundedBelow_twistedInverseImageQc_obj (K : quasiCoherentDerivedCategory Y)
    (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    DerivedCategoryB.IsBoundedBelow (g.twistedInverseImageQc.obj K).obj := by
  obtain ⟨m, hm⟩ := hK
  let a := @isBoundedBelow_twistedInverseImage_obj X Y g _ _ _ _
    (Y.quasiCoherentModelEquiv.functor.obj K)
    ⟨m, fun n hn ↦ (isZero_homology_quasiCoherentModelEquiv_iff K n).2 (hm n hn)⟩
  obtain ⟨l, hl⟩ := a
  refine ⟨l, fun n hn ↦ (isZero_homology_quasiCoherentModelEquiv_iff _ n).1 ?_⟩
  exact ((@DerivedCategory.homologyFunctor X.Modules _ _
    (Scheme.Modules.hasDerivedCategory X) n).mapIso ((ObjectProperty.ι _).mapIso
      (X.quasiCoherentModelEquiv.counitIso.app _))).isZero_iff.2 (hl n hn)

/-- A module in degree zero is bounded below. -/
theorem _root_.DerivedCategoryB.isBoundedBelow_singleFunctor_zero_obj {A : Type*} [Category* A]
    [Abelian A] [HasDerivedCategory A] (M : A) :
    DerivedCategoryB.IsBoundedBelow ((DerivedCategory.singleFunctor A 0).obj M) :=
  ⟨0, fun n hn ↦ DerivedCategory.isZero_of_isGE _ 0 n hn⟩

/-- The complex $\mathbf{R}\mathcal{H}om(E, g^\times\mathcal{O}_Y)$ has quasi-coherent
cohomology for pseudo-coherent $E$ ([Stacks, Tag 0A6H]). -/
theorem derivedQuasiCoherent_relativeDual {E : DerivedCategory X.Modules}
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) :
    derivedQuasiCoherent X (g.relativeDual E) :=
  derivedCategoryB_derivedSheafHom_of_isPseudoCoherent X E _ hE
    ⟨g.isBoundedBelow_twistedInverseImageQc_obj _ (isBoundedBelow_singleFunctor_zero_obj _),
      g.twistedStructureSheaf.property⟩

/-- The functor $M \mapsto M \otimes^{\mathbf{L}} E$ on the complexes with quasi-coherent
cohomology ([Stacks, Tag 08DX]). -/
def _root_.AlgebraicGeometry.Scheme.tensorRightQc {X : Scheme.{u}} {E : DerivedCategory X.Modules}
    (hE : derivedQuasiCoherent X E) :
    quasiCoherentDerivedCategory X ⥤ quasiCoherentDerivedCategory X :=
  (derivedQuasiCoherent X).lift ((derivedQuasiCoherent X).ι ⋙
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
      X.toRingedSpace.sheaf).flip.obj E) fun M ↦ isQCohAll_derivedTensor M.property hE

/-- The functor $M \mapsto \mathbf{R}g_*(M \otimes^{\mathbf{L}} E)$ on the complexes with
quasi-coherent cohomology. -/
def tensorPushforwardQc {E : DerivedCategory X.Modules} (hE : derivedQuasiCoherent X E) :
    quasiCoherentDerivedCategory X ⥤ quasiCoherentDerivedCategory Y :=
  Scheme.tensorRightQc hE ⋙ g.derivedPushforwardQc

/-- The complex $\mathbf{R}\mathcal{H}om(E, g^\times\mathcal{O}_Y)$ represents the functor $M
\mapsto \operatorname{Hom}(\mathbf{R}g_*(M \otimes^{\mathbf{L}} E), \mathcal{O}_Y)$ on the complexes
with quasi-coherent cohomology, by the adjunction between the derived tensor product and
$\mathbf{R}\mathcal{H}om$ ([Stacks, Tag 08J8]) and that between $\mathbf{R}g_*$ and $g^\times$
([Stacks, Tag 0A9E]). -/
def relativeDualRepresentableBy {E : DerivedCategory X.Modules}
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E)
    (hE' : derivedQuasiCoherent X E) :
    ((g.tensorPushforwardQc hE').op ⋙ yoneda.obj Y.structureSheafQc).RepresentableBy
      ⟨g.relativeDual E, g.derivedQuasiCoherent_relativeDual hE⟩ :=
  let a := (RingedSite.derivedTensorSheafHomAdjunction (DCAG.SheafOfModules.ringedSite X.sheaf)
    E).ofNatIsoLeft (((flipFunctor _ _ _).mapIso
      (DCAG.SheafOfModules.DerivedMonoidal.interfaceTensorCanonicalIso
        (DCAG.SheafOfModules.ringedSite X.sheaf))).app E)
  (a.representableByLift _ g.twistedStructureSheaf _).compAdjunction g.twistedInverseImageQcAdj

end AlgebraicGeometry.Scheme.Hom
