/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjectExtensionStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberQuasicoherence
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleImageFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceQuasiCompactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# Extension of quasi-coherent submodules of finite type: the induction step

An algebraic space `Y` has the extension property if each quasi-coherent submodule of finite type
of `F|_U`, for `F` quasi-coherent on `Y` and `U ⊆ Y` a quasi-compact open subspace, is the
restriction of a quasi-coherent submodule of finite type of `F`.  Let `(U ⊆ W, V ⟶ W)` be an
elementary distinguished square with `W` quasi-separated, `U` quasi-compact and `V` affine.  If `U`
and `V` have the extension property, then so has `W`.  This is the induction step in the proof of
Stacks 0853.

## Main definitions

* `AlgebraicGeometry.Space.ExtensionProperty`: the extension property.

## Main results

* `AlgebraicGeometry.Space.extensionProperty_of_isAffineSpace`: affine spaces have the extension
  property.
* `AlgebraicGeometry.Space.exists_etaleSubmodule_twoOpen_glue`: submodules over two open subspaces
  glue.
* `AlgebraicGeometry.Space.extensionProperty_of_isElementaryDistinguishedSquare`: the induction
  step.

## Implementation notes

Let `G` be the given submodule over `U'`.  It extends over `U` to a submodule that agrees with `G`
over `U ∩ U'`, and both glue to a submodule over `U ∪ U'`.  This extends over `V` in the same way,
and the two submodules over `U ∪ U'` and `V` glue.  Agreement is checked on the germs at geometric
points.

## References

* [Stacks Project, Tag 0853](https://stacks.math.columbia.edu/tag/0853)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The extension property of an algebraic space `Y`: every quasi-coherent submodule of finite
type of the restriction of a quasi-coherent module to a quasi-compact open subspace is the
restriction of a quasi-coherent submodule of finite type of the module. -/
def ExtensionProperty (Y : AlgebraicSpaces B S hS) : Prop :=
  ∀ (F : Modules.{u, u} B S hS Y.1 Y.2), F.IsQuasicoherentOnSite →
    ∀ (U : Subfunctor Y.1) (hU : IsOpenSubspace B S hS U),
      IsQuasiCompactSpace B S hS U.toFunctor →
      ∀ G : ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U hU)
        (isEtale_openSubspaceHom B S hS U hU)).obj F).Submodule,
        G.toSheafOfModules.IsQuasicoherentOnSite → G.toSheafOfModules.IsFiniteType →
          ∃ K : F.Submodule, K.toSheafOfModules.IsQuasicoherentOnSite ∧
            K.toSheafOfModules.IsFiniteType ∧
            etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U hU) K = G

/-- Affine algebraic spaces have the extension property. -/
theorem extensionProperty_of_isAffineSpace
    (V : AlgebraicSpaces B S hS) (hVa : IsAffineSpace B S hS V.1) :
    ExtensionProperty B S hS V :=
  fun F hF U hU hUqc G hGq hGf ↦
    exists_etaleSubmodule_extension_of_isAffineSpace B S hS V hVa U hU hUqc F hF G hGq hGf

/-- The restriction of a module of finite type along an étale morphism is of finite type. -/
theorem isFiniteType_etaleModulePullback {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom) (M : Modules.{u, u} B S hS X.1 X.2) (hM : M.IsFiniteType) :
    ((etaleModulePullback.{u, u} B S hS g hg).obj M).IsFiniteType :=
  let e := (modulePullbackIsoEtaleModulePullback B S hS g hg).app M
  have : Epi e.hom := ⟨fun a b hab ↦ by simpa using congrArg (e.inv ≫ ·) hab⟩
  DCAG.SheafOfModules.isFiniteType_of_epi
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
    e.hom
    (DCAG.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite _
      (isFiniteTypeOnSite_modulePullback B S hS g _
        (DCAG.SheafOfModules.isFiniteTypeOnSite_of_isFiniteType _ hM)))

/-- A submodule is quasi-coherent of finite type if its restrictions to the members of an étale
covering are. -/
theorem isQuasicoherentOnSite_isFiniteType_of_etaleSubmoduleRestrict {X : AlgebraicSpaces B S hS}
    {I : Type u} (Yi : I → AlgebraicSpaces B S hS) (f : ∀ i, Yi i ⟶ X)
    (hf : ∀ i, IsEtale B S hS (f i).hom)
    (hcov : IsEtaleCovering B S hS (fun i ↦ (Yi i).1) (fun i ↦ (f i).hom))
    {M : Modules.{u, u} B S hS X.1 X.2} (K : M.Submodule)
    (h : ∀ i,
      (etaleSubmoduleRestrict B S hS (f i) (hf i) K).toSheafOfModules.IsQuasicoherentOnSite ∧
      (etaleSubmoduleRestrict B S hS (f i) (hf i) K).toSheafOfModules.IsFiniteType) :
    K.toSheafOfModules.IsQuasicoherentOnSite ∧ K.toSheafOfModules.IsFiniteType := by
  have := QuasiCoherentDescent.isCoverDense_memberFunctor B S hS Yi f hf hcov
  refine ⟨QuasiCoherentDescent.isQuasicoherentOnSite_of_forall_etaleModulePullback B S hS Yi f hf
    _ fun i ↦ ?_, QuasiCoherentDescent.isFiniteType_of_forall_etaleModulePullback B S hS Yi f hf
    _ fun i ↦ ?_⟩
  · exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      (etaleSubmoduleRestrictIso B S hS (f i) (hf i) K) (h i).1
  · let e := etaleSubmoduleRestrictIso B S hS (f i) (hf i) K
    have : Epi e.hom := ⟨fun g k hgk ↦ by simpa using congrArg (e.inv ≫ ·) hgk⟩
    exact DCAG.SheafOfModules.isFiniteType_of_epi
      (R := (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (Yi i).1 (Yi i).2).O))
      e.hom (h i).2

section TwoOpens

variable {W : AlgebraicSpaces B S hS} {U₁ U₂ : Subfunctor W.1}
  (hU₁ : IsOpenSubspace B S hS U₁) (hU₂ : IsOpenSubspace B S hS U₂)

/-- The two members of a pair of open subspaces. -/
def twoOpenMember : ULift.{u} Bool → AlgebraicSpaces B S hS
  | ⟨true⟩ => openSubspaceSpace B S hS U₁ hU₁
  | ⟨false⟩ => openSubspaceSpace B S hS U₂ hU₂

/-- The inclusions of the two members of a pair of open subspaces. -/
def twoOpenMemberHom : ∀ b, twoOpenMember B S hS hU₁ hU₂ b ⟶ W
  | ⟨true⟩ => openSubspaceHom B S hS U₁ hU₁
  | ⟨false⟩ => openSubspaceHom B S hS U₂ hU₂

/-- The inclusions of the two members of a pair of open subspaces are étale. -/
theorem isEtale_twoOpenMemberHom : ∀ b, IsEtale B S hS (twoOpenMemberHom B S hS hU₁ hU₂ b).hom
  | ⟨true⟩ => isEtale_openSubspaceHom B S hS U₁ hU₁
  | ⟨false⟩ => isEtale_openSubspaceHom B S hS U₂ hU₂

variable {F : Modules.{u, u} B S hS W.1 W.2}

/-- The submodules over the two members of a pair of open subspaces. -/
def twoOpenMemberSubmodule
    (G₁ : ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U₁ hU₁)
      (isEtale_openSubspaceHom B S hS U₁ hU₁)).obj F).Submodule)
    (G₂ : ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U₂ hU₂)
      (isEtale_openSubspaceHom B S hS U₂ hU₂)).obj F).Submodule) :
    ∀ b, ((etaleModulePullback.{u, u} B S hS (twoOpenMemberHom B S hS hU₁ hU₂ b)
      (isEtale_twoOpenMemberHom B S hS hU₁ hU₂ b)).obj F).Submodule
  | ⟨true⟩ => G₁
  | ⟨false⟩ => G₂

/-- Submodules over two open subspaces with the same germs at the geometric points of both are the
restrictions of one submodule. -/
theorem exists_etaleSubmodule_twoOpen_glue
    (G₁ : ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U₁ hU₁)
      (isEtale_openSubspaceHom B S hS U₁ hU₁)).obj F).Submodule)
    (G₂ : ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U₂ hU₂)
      (isEtale_openSubspaceHom B S hS U₂ hU₂)).obj F).Submodule)
    (h : ∀ (x : GeometricPoint B S hS W.1)
      (t₁ : GeometricPointLift B S hS (openSubspaceHom B S hS U₁ hU₁).hom x)
      (t₂ : GeometricPointLift B S hS (openSubspaceHom B S hS U₂ hU₂).hom x),
      etaleGermSet B S hS _ (isEtale_openSubspaceHom B S hS U₁ hU₁) G₁ t₁ =
        etaleGermSet B S hS _ (isEtale_openSubspaceHom B S hS U₂ hU₂) G₂ t₂) :
    ∃ N : F.Submodule,
      etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U₁ hU₁) N = G₁ ∧
        etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U₂ hU₂) N = G₂ := by
  have hcomp : EtaleSubmoduleFamily.Compatible B S hS (twoOpenMember B S hS hU₁ hU₂)
      (twoOpenMemberHom B S hS hU₁ hU₂) (isEtale_twoOpenMemberHom B S hS hU₁ hU₂)
      (twoOpenMemberSubmodule B S hS hU₁ hU₂ G₁ G₂) := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ V V' φ n hn
    · refine map_mem_of_etaleGermSet_subset B S hS _ (isEtale_openSubspaceHom B S hS U₂ hU₂) _
        (isEtale_openSubspaceHom B S hS U₂ hU₂) G₂ G₂ (fun x t t' ↦ ?_) V V' φ n hn
      have : Subsingleton (GeometricPointLift B S hS (openSubspaceHom B S hS U₂ hU₂).hom x) :=
        subsingleton_geometricPointLift_of_mono B S hS U₂.ι inferInstance x
      rw [Subsingleton.elim t' t]
    · exact map_mem_of_etaleGermSet_subset B S hS _ (isEtale_openSubspaceHom B S hS U₂ hU₂) _
        (isEtale_openSubspaceHom B S hS U₁ hU₁) G₂ G₁
        (fun x t t' ↦ (h x t' t).le) V V' φ n hn
    · exact map_mem_of_etaleGermSet_subset B S hS _ (isEtale_openSubspaceHom B S hS U₁ hU₁) _
        (isEtale_openSubspaceHom B S hS U₂ hU₂) G₁ G₂
        (fun x t t' ↦ (h x t t').ge) V V' φ n hn
    · refine map_mem_of_etaleGermSet_subset B S hS _ (isEtale_openSubspaceHom B S hS U₁ hU₁) _
        (isEtale_openSubspaceHom B S hS U₁ hU₁) G₁ G₁ (fun x t t' ↦ ?_) V V' φ n hn
      have : Subsingleton (GeometricPointLift B S hS (openSubspaceHom B S hS U₁ hU₁).hom x) :=
        subsingleton_geometricPointLift_of_mono B S hS U₁.ι inferInstance x
      rw [Subsingleton.elim t' t]
  exact ⟨etaleSubmoduleGlue B S hS _ _ _ (twoOpenMemberSubmodule B S hS hU₁ hU₂ G₁ G₂),
    etaleSubmoduleRestrict_etaleSubmoduleGlue B S hS _ _ _ _ hcomp ⟨true⟩,
    etaleSubmoduleRestrict_etaleSubmoduleGlue B S hS _ _ _ _ hcomp ⟨false⟩⟩

end TwoOpens

/-- A module that is isomorphic to a module of finite type is of finite type. -/
theorem isFiniteType_of_iso' {Y : AlgebraicSpaces B S hS} {M N : Modules.{u, u} B S hS Y.1 Y.2}
    (e : M ≅ N) (h : M.IsFiniteType) : N.IsFiniteType :=
  have : Epi e.hom := ⟨fun a b hab ↦ by simpa using congrArg (e.inv ≫ ·) hab⟩
  DCAG.SheafOfModules.isFiniteType_of_epi
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
    e.hom h

/-- The restriction along an étale morphism of a quasi-coherent submodule of finite type is
quasi-coherent of finite type. -/
theorem etaleSubmoduleAlong_isQuasicoherentOnSite_isFiniteType {X Y Z : AlgebraicSpaces B S hS}
    {M : Modules.{u, u} B S hS X.1 X.2} (k : Y ⟶ Z) (hk : IsEtale B S hS k.hom)
    (h : Z ⟶ X) (hh : IsEtale B S hS h.hom) (hkh : IsEtale B S hS (k ≫ h).hom)
    (N : ((etaleModulePullback.{u, u} B S hS h hh).obj M).Submodule)
    (hNq : N.toSheafOfModules.IsQuasicoherentOnSite) (hNf : N.toSheafOfModules.IsFiniteType) :
    (etaleSubmoduleAlong B S hS k hk h hh hkh N).toSheafOfModules.IsQuasicoherentOnSite ∧
      (etaleSubmoduleAlong B S hS k hk h hh hkh N).toSheafOfModules.IsFiniteType :=
  ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso
      (etaleSubmoduleAlongIso B S hS k hk h hh hkh N).symm
      (isQuasicoherentOnSite_etaleModulePullback B S hS k hk _ hNq),
    isFiniteType_of_iso' B S hS (etaleSubmoduleAlongIso B S hS k hk h hh hkh N).symm
      (isFiniteType_etaleModulePullback B S hS k hk _ hNf)⟩

/-- A geometric point that lifts to an open subspace has its value in this subspace. -/
theorem value_mem_of_geometricPointLift {W : AlgebraicSpaces B S hS} (U : Subfunctor W.1)
    (hU : IsOpenSubspace B S hS U) {x : GeometricPoint B S hS W.1}
    (t : GeometricPointLift B S hS (openSubspaceHom B S hS U hU).hom x) :
    x.val.value ∈ U.obj (op (x.val.siteObject B S hS W.1)) := by
  rw [← t.2]
  exact t.1.2

/-- Every point of the target of an elementary distinguished square is a point of the open
subspace or the image of a point of the étale space. -/
theorem points_covered_of_isElementaryDistinguishedSquare {W : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (x : points B S hS W.1) :
    x ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι) ∨
      ∃ y : points B S hS V, pointsMap B S hS V fV y = x := by
  classical
  by_cases hx : x ∈ Set.range (pointsMap B S hS Uo.toFunctor Uo.ι)
  · exact Or.inl hx
  · right
    let D := reducedClosedSubspace B S hS W.1 W.2
      (Set.range (pointsMap B S hS Uo.toFunctor Uo.ι))ᶜ hsq.isClosedComplement
    have hxD : x ∈ Set.range (pointsMap B S hS D.toFunctor D.ι) := by
      rw [range_pointsMap_ι_reducedClosedSubspace]
      exact hx
    obtain ⟨z, rfl⟩ := hxD
    have : IsIso (D.fromPreimage fV) := hsq.isIsoOverComplement
    obtain ⟨p, hp⟩ := pointsMap_surjective_of_isIso B S hS (D.fromPreimage fV) z
    refine ⟨pointsMap B S hS (D.preimage fV).toFunctor (D.preimage fV).ι p, ?_⟩
    rw [← pointsMap_comp_apply, ← Subfunctor.fromPreimage_ι, pointsMap_comp_apply, hp]

/-- The two members of a cover by two étale morphisms. -/
def pairMember (Y₁ Y₂ : AlgebraicSpaces B S hS) : ULift.{u} Bool → AlgebraicSpaces B S hS
  | ⟨true⟩ => Y₁
  | ⟨false⟩ => Y₂

/-- The morphisms of a cover by two étale morphisms. -/
def pairMemberHom {Y Y₁ Y₂ : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Y) (g₂ : Y₂ ⟶ Y) :
    ∀ b, pairMember B S hS Y₁ Y₂ b ⟶ Y
  | ⟨true⟩ => g₁
  | ⟨false⟩ => g₂

/-- A submodule is quasi-coherent of finite type if its restrictions along two étale morphisms
that cover the space are. -/
theorem isQuasicoherentOnSite_isFiniteType_of_pair {Y Y₁ Y₂ : AlgebraicSpaces B S hS}
    (g₁ : Y₁ ⟶ Y) (g₂ : Y₂ ⟶ Y) (hg₁ : IsEtale B S hS g₁.hom) (hg₂ : IsEtale B S hS g₂.hom)
    (hcov : ∀ z : points B S hS Y.1, z ∈ Set.range (pointsMap B S hS Y₁.1 g₁.hom) ∨
      z ∈ Set.range (pointsMap B S hS Y₂.1 g₂.hom))
    {M : Modules.{u, u} B S hS Y.1 Y.2} (K : M.Submodule)
    (h₁ : (etaleSubmoduleRestrict B S hS g₁ hg₁ K).toSheafOfModules.IsQuasicoherentOnSite ∧
      (etaleSubmoduleRestrict B S hS g₁ hg₁ K).toSheafOfModules.IsFiniteType)
    (h₂ : (etaleSubmoduleRestrict B S hS g₂ hg₂ K).toSheafOfModules.IsQuasicoherentOnSite ∧
      (etaleSubmoduleRestrict B S hS g₂ hg₂ K).toSheafOfModules.IsFiniteType) :
    K.toSheafOfModules.IsQuasicoherentOnSite ∧ K.toSheafOfModules.IsFiniteType := by
  have hg : ∀ b, IsEtale B S hS (pairMemberHom B S hS g₁ g₂ b).hom
    | ⟨true⟩ => hg₁
    | ⟨false⟩ => hg₂
  refine isQuasicoherentOnSite_isFiniteType_of_etaleSubmoduleRestrict B S hS
    (pairMember B S hS Y₁ Y₂) (pairMemberHom B S hS g₁ g₂) hg
    ⟨Y.2, fun b ↦ (pairMember B S hS Y₁ Y₂ b).2, hg, ?_⟩ K ?_
  · refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    rcases hcov z with hz | hz
    · exact Set.mem_iUnion.mpr ⟨⟨true⟩, hz⟩
    · exact Set.mem_iUnion.mpr ⟨⟨false⟩, hz⟩
  · rintro ⟨_ | _⟩
    · exact h₂
    · exact h₁

/-! ### Extension along an étale morphism -/

/-- Let `P ⟶ Y ⟶ X` and `P ⟶ Z ⟶ X` be étale with the same composite, and `G` a quasi-coherent
submodule of finite type of `F|_Z`.  Then `G|_P` is quasi-coherent of finite type, and a submodule
of `F|_Y` that restricts to it has the germs of `G` at the geometric points of `P`. -/
private theorem exists_etaleSubmodule_of_square {X Y Z P : AlgebraicSpaces B S hS} {a : P ⟶ Y}
    {j : Y ⟶ X} {b : P ⟶ Z} {i : Z ⟶ X} (ha : IsEtale B S hS a.hom) (hj : IsEtale B S hS j.hom)
    (hb : IsEtale B S hS b.hom) (hi : IsEtale B S hS i.hom) (e : b ≫ i = a ≫ j)
    {F : Modules.{u, u} B S hS X.1 X.2}
    (G : ((etaleModulePullback.{u, u} B S hS i hi).obj F).Submodule)
    (hGq : G.toSheafOfModules.IsQuasicoherentOnSite) (hGf : G.toSheafOfModules.IsFiniteType) :
    ∃ G₀ : ((etaleModulePullback.{u, u} B S hS a ha).obj
        ((etaleModulePullback.{u, u} B S hS j hj).obj F)).Submodule,
      G₀.toSheafOfModules.IsQuasicoherentOnSite ∧ G₀.toSheafOfModules.IsFiniteType ∧
      ∀ A, etaleSubmoduleRestrict B S hS a ha A = G₀ → ∀ {x : GeometricPoint B S hS X.1}
        (t : GeometricPointLift B S hS j.hom x) (t' : GeometricPointLift B S hS i.hom x)
        (p : GeometricPointLift B S hS a.hom (liftGeometricPoint B S hS j t))
        (p' : GeometricPointLift B S hS b.hom (liftGeometricPoint B S hS i t')), p.1 = p'.1 →
          etaleGermSet B S hS j hj A t = etaleGermSet B S hS i hi G t' := by
  have haj : IsEtale B S hS (a ≫ j).hom := isEtale_comp B S hS ha hj
  have hbi : IsEtale B S hS (b ≫ i).hom := e ▸ haj
  let C := etaleSubmoduleCongr B S hS e hbi haj (etaleSubmoduleAlong B S hS b hb i hi hbi G)
  obtain ⟨hq, hf⟩ := etaleSubmoduleAlong_isQuasicoherentOnSite_isFiniteType B S hS b hb i hi hbi G
    hGq hGf
  rw [← isQuasicoherentOnSite_etaleSubmoduleCongr_iff B S hS e hbi haj] at hq
  rw [← isFiniteType_etaleSubmoduleCongr_iff B S hS e hbi haj] at hf
  have hiso := (etaleSubmoduleCompToIterIso B S hS a ha j hj haj C).symm
  refine ⟨etaleSubmoduleCompToIter B S hS a ha j hj haj C, .of_iso hiso hq,
    isFiniteType_of_iso' B S hS hiso hf, fun A hA x t t' p p' hp ↦ ?_⟩
  have hA' : etaleSubmoduleAlong B S hS a ha j hj haj A = C :=
    congrArg (etaleSubmoduleIterToComp B S hS a ha j hj haj) hA
  rw [← etaleGermSet_along B S hS j hj a ha haj A t p, hA',
    ← etaleGermSet_along B S hS i hi b hb hbi G t' p']
  exact etaleGermSet_etaleSubmoduleCongr B S hS e hbi haj _ _ _ hp.symm

/-- Let `f : Y ⟶ W` be étale and quasi-compact, where `Y` has the extension property, and let `G`
be a quasi-coherent submodule of finite type of `F|_U` for a quasi-compact open subspace `U ⊆
W`.  Then `F|_Y` has a quasi-coherent submodule of finite type with the germs of `G` at the
geometric points over `U`. -/
private theorem exists_extension_along_etale {W Y : AlgebraicSpaces B S hS} (f : Y ⟶ W)
    (hf : IsEtale B S hS f.hom) (hfqc : IsQuasiCompact B S hS f.hom)
    (hY : ExtensionProperty B S hS Y) {U : Subfunctor W.1} (hU : IsOpenSubspace B S hS U)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    {F : Modules.{u, u} B S hS W.1 W.2} (hF : F.IsQuasicoherentOnSite)
    (G : ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U hU)
      (isEtale_openSubspaceHom B S hS U hU)).obj F).Submodule)
    (hGq : G.toSheafOfModules.IsQuasicoherentOnSite) (hGf : G.toSheafOfModules.IsFiniteType) :
    ∃ A : ((etaleModulePullback.{u, u} B S hS f hf).obj F).Submodule,
      A.toSheafOfModules.IsQuasicoherentOnSite ∧ A.toSheafOfModules.IsFiniteType ∧
      ∀ (x : GeometricPoint B S hS W.1) (t : GeometricPointLift B S hS f.hom x)
        (t' : GeometricPointLift B S hS (openSubspaceHom B S hS U hU).hom x),
        etaleGermSet B S hS f hf A t =
          etaleGermSet B S hS _ (isEtale_openSubspaceHom B S hS U hU) G t' := by
  have hU₁ := isOpenSubspace_preimage B S hS f.hom U W.2 Y.2 hU
  let a := openSubspaceHom B S hS (W := Y) (U.preimage f.hom) hU₁
  have ha : IsEtale B S hS a.hom := isEtale_openSubspaceHom B S hS _ hU₁
  let b : openSubspaceSpace B S hS (W := Y) (U.preimage f.hom) hU₁ ⟶
      openSubspaceSpace B S hS U hU :=
    ObjectProperty.homMk (U.fromPreimage f.hom)
  have e : b ≫ openSubspaceHom B S hS U hU = a ≫ f :=
    ObjectProperty.hom_ext _ (Subfunctor.fromPreimage_ι U f.hom)
  have hb : IsEtale B S hS b.hom := isEtale_of_comp_mono B S hS (U.fromPreimage f.hom) U.ι
    ((Subfunctor.fromPreimage_ι U f.hom).symm ▸ isEtale_comp B S hS ha hf)
  obtain ⟨G₀, hq, hft, hG₀⟩ := exists_etaleSubmodule_of_square B S hS ha hf hb
    (isEtale_openSubspaceHom B S hS U hU) e G hGq hGf
  obtain ⟨A, hAq, hAf, hA⟩ := hY _
    (isQuasicoherentOnSite_etaleModulePullback B S hS f hf F hF) _ hU₁
    (isQuasiCompactSpace_preimage_of_isQuasiCompact B S hS W.2 Y.2 f.hom hfqc hU hUqc) G₀ hq hft
  refine ⟨A, hAq, hAf, fun x t t' ↦ ?_⟩
  have hmem : f.hom.app _ t.1 ∈ U.obj (op (x.val.siteObject B S hS W.1)) :=
    t.2.symm ▸ value_mem_of_geometricPointLift B S hS U hU t'
  exact hG₀ A hA t t' ⟨⟨t.1, hmem⟩, rfl⟩ ⟨⟨t.1, hmem⟩, Subtype.ext (t.2.trans t'.2.symm)⟩ rfl

/-! ### Restriction to a smaller open subspace -/

section OfLe

variable {W : AlgebraicSpaces B S hS} {U U' : Subfunctor W.1} (hU : IsOpenSubspace B S hS U)
  (hU' : IsOpenSubspace B S hS U') (h : U ≤ U')

/-- The inclusion of an open subspace in a larger one. -/
private def openSubspaceHomOfLe : openSubspaceSpace B S hS U hU ⟶ openSubspaceSpace B S hS U' hU' :=
  ObjectProperty.homMk (Subfunctor.homOfLe h)

/-- The inclusions of open subspaces are compatible. -/
private theorem openSubspaceHomOfLe_comp : openSubspaceHomOfLe B S hS hU hU' h ≫
    openSubspaceHom B S hS U' hU' = openSubspaceHom B S hS U hU :=
  ObjectProperty.hom_ext _ (Subfunctor.homOfLe_ι h)

/-- The inclusion of an open subspace in a larger one is étale. -/
private theorem isEtale_openSubspaceHomOfLe :
    IsEtale B S hS (openSubspaceHomOfLe B S hS hU hU' h).hom :=
  isEtale_of_comp_mono B S hS (Subfunctor.homOfLe h) U'.ι
    ((Subfunctor.homOfLe_ι h).symm ▸ isEtale_openSubspaceHom B S hS U hU)

/-- The composite of the inclusions of open subspaces is étale. -/
private theorem isEtale_openSubspaceHomOfLe_comp : IsEtale B S hS
    (openSubspaceHomOfLe B S hS hU hU' h ≫ openSubspaceHom B S hS U' hU').hom :=
  openSubspaceHomOfLe_comp B S hS hU hU' h ▸ isEtale_openSubspaceHom B S hS U hU

/-- A point of the larger open subspace whose image lies in the smaller one comes from the smaller
one. -/
private theorem mem_range_openSubspaceHomOfLe {z : points B S hS U'.toFunctor}
    (hz : pointsMap B S hS _ U'.ι z ∈ Set.range (pointsMap B S hS _ U.ι)) :
    z ∈ Set.range (pointsMap B S hS _ (openSubspaceHomOfLe B S hS hU hU' h).hom) := by
  obtain ⟨w, hw⟩ := hz
  refine ⟨w, pointsMap_injective_of_mono B S hS U'.ι
    ((pointsMap_comp_apply B S hS (Subfunctor.homOfLe h) U'.ι w).symm.trans ?_)⟩
  rwa [Subfunctor.homOfLe_ι]

variable {F : Modules.{u, u} B S hS W.1 W.2}

/-- If the restriction of `N` to `U` is quasi-coherent of finite type, then so is that of
`N|_{U'}` to `U ⊆ U'`. -/
private theorem isQuasicoherentOnSite_isFiniteType_restrict_ofLe (N : F.Submodule)
    (hN : (etaleSubmoduleRestrict B S hS _
        (isEtale_openSubspaceHom B S hS U hU) N).toSheafOfModules.IsQuasicoherentOnSite ∧
      (etaleSubmoduleRestrict B S hS _
        (isEtale_openSubspaceHom B S hS U hU) N).toSheafOfModules.IsFiniteType) :
    (etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHomOfLe B S hS hU hU' h)
        (etaleSubmoduleRestrict B S hS _
          (isEtale_openSubspaceHom B S hS U' hU') N)).toSheafOfModules.IsQuasicoherentOnSite ∧
      (etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHomOfLe B S hS hU hU' h)
        (etaleSubmoduleRestrict B S hS _
          (isEtale_openSubspaceHom B S hS U' hU') N)).toSheafOfModules.IsFiniteType := by
  have hc := isEtale_openSubspaceHomOfLe_comp B S hS hU hU' h
  rw [← etaleSubmoduleCongr_restrict B S hS (openSubspaceHomOfLe_comp B S hS hU hU' h) hc,
    isQuasicoherentOnSite_etaleSubmoduleCongr_iff, isFiniteType_etaleSubmoduleCongr_iff] at hN
  have hiso := etaleSubmoduleIterToCompIso B S hS _ (isEtale_openSubspaceHomOfLe B S hS hU hU' h) _
    (isEtale_openSubspaceHom B S hS U' hU') hc (etaleSubmoduleRestrict B S hS _
      (isEtale_openSubspaceHomOfLe B S hS hU hU' h) (etaleSubmoduleRestrict B S hS _
        (isEtale_openSubspaceHom B S hS U' hU') N))
  exact ⟨.of_iso hiso hN.1, isFiniteType_of_iso' B S hS hiso hN.2⟩

include h in
/-- Submodules that agree over an open subspace agree over every smaller one. -/
private theorem etaleSubmoduleRestrict_eq_of_le {K N : F.Submodule}
    (hKN : etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U' hU') K =
      etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U' hU') N) :
    etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U hU) K =
      etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U hU) N := by
  have hc := isEtale_openSubspaceHomOfLe_comp B S hS hU hU' h
  have ha := isEtale_openSubspaceHomOfLe B S hS hU hU' h
  rw [← etaleSubmoduleCongr_restrict B S hS (openSubspaceHomOfLe_comp B S hS hU hU' h) hc,
    ← etaleSubmoduleCongr_restrict B S hS (openSubspaceHomOfLe_comp B S hS hU hU' h) hc,
    ← etaleSubmoduleAlong_restrict B S hS _ ha _ (isEtale_openSubspaceHom B S hS U' hU') hc, hKN,
    etaleSubmoduleAlong_restrict]

end OfLe

/-! ### The induction step -/

/-- An affine algebraic space is quasi-compact. -/
private theorem isQuasiCompactSpace_of_isAffineSpace {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hV : IsAffineSpace B S hS V) : IsQuasiCompactSpace B S hS V := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hV
  exact .of_iso B S hS (isQuasiCompactSpace_yoneda_of_isAffine B S hS T hT) e.symm

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `W` quasi-separated, and `V`
affine with the extension property.  Let `U'' ⊆ W` be a quasi-compact open subspace that contains
`U`.  Then every quasi-coherent submodule of finite type of `F|_{U''}` extends to `W`. -/
theorem extension_of_isElementaryDistinguishedSquare_of_le
    {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1) (hVa : IsAffineSpace B S hS V)
    (hPV : ExtensionProperty B S hS (edsEtale B S hS hsq))
    (U'' : Subfunctor W.1) (hU'' : IsOpenSubspace B S hS U'') (hUoU'' : Uo ≤ U'')
    (hU''qc : IsQuasiCompactSpace B S hS U''.toFunctor)
    (F : Modules.{u, u} B S hS W.1 W.2) (hF : F.IsQuasicoherentOnSite)
    (G'' : ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS U'' hU'')
      (isEtale_openSubspaceHom B S hS U'' hU'')).obj F).Submodule)
    (hG''q : G''.toSheafOfModules.IsQuasicoherentOnSite)
    (hG''f : G''.toSheafOfModules.IsFiniteType) :
    ∃ K : F.Submodule, K.toSheafOfModules.IsQuasicoherentOnSite ∧
      K.toSheafOfModules.IsFiniteType ∧
      etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U'' hU'') K = G'' := by
  obtain ⟨A, hAq, hAf, hA⟩ := exists_extension_along_etale B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq) (isQuasiCompact_of_isQuasiCompactSpace B S hS W.2 hWqs
      (isQuasiCompactSpace_of_isAffineSpace B S hS hVa) fV) hPV hU'' hU''qc hF G'' hG''q hG''f
  obtain ⟨K, hKj, hKf⟩ := exists_etaleSubmodule_eds_glue B S hS hsq U'' hU'' hUoU'' hA
  have hK := isQuasicoherentOnSite_isFiniteType_of_pair B S hS (openSubspaceHom B S hS U'' hU'')
    (edsEtaleHom B S hS hsq) (isEtale_openSubspaceHom B S hS U'' hU'')
    (isEtale_edsEtaleHom B S hS hsq) (fun z ↦ ?_) K (hKj.symm ▸ ⟨hG''q, hG''f⟩)
    (hKf.symm ▸ ⟨hAq, hAf⟩)
  · exact ⟨K, hK.1, hK.2, hKj⟩
  · refine (points_covered_of_isElementaryDistinguishedSquare B S hS hsq z).imp_left ?_
    rintro ⟨w, rfl⟩
    exact ⟨pointsMap B S hS _ (Subfunctor.homOfLe hUoU'') w, (pointsMap_comp_apply B S hS
      (Subfunctor.homOfLe hUoU'') U''.ι w).symm.trans (by rw [Subfunctor.homOfLe_ι])⟩

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `W` quasi-separated, `U`
quasi-compact and `V` affine. If `U` and `V` have the extension property, then so has `W`. -/
theorem extensionProperty_of_isElementaryDistinguishedSquare
    {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hUoqc : IsQuasiCompactSpace B S hS Uo.toFunctor) (hVa : IsAffineSpace B S hS V)
    (hPU : ExtensionProperty B S hS (openSubspaceSpace B S hS Uo hsq.isOpenSubspace))
    (hPV : ExtensionProperty B S hS (edsEtale B S hS hsq)) :
    ExtensionProperty B S hS W := by
  intro F hF U' hU' hU'qc G hGq hGf
  have hUo := hsq.isOpenSubspace
  obtain ⟨A, hAq, hAf, hA⟩ := exists_extension_along_etale B S hS (openSubspaceHom B S hS Uo hUo)
    (isEtale_openSubspaceHom B S hS Uo hUo)
    (isQuasiCompact_of_isQuasiCompactSpace B S hS W.2 hWqs hUoqc Uo.ι) hPU hU' hU'qc hF G hGq hGf
  obtain ⟨N, hNA, hNG⟩ := exists_etaleSubmodule_twoOpen_glue B S hS hUo hU' A G hA
  obtain ⟨U'', hU'', hUoU'', hU'U'', hrange⟩ :=
    exists_openSubspace_range_eq_union B S hS W.2 hUo hU'
  have hU''qc : IsQuasiCompactSpace B S hS U''.toFunctor :=
    isQuasiCompactSpace_of_isCompact_range B S hS W.2 hU''
      (hrange ▸ (isCompact_range_of_isQuasiCompactSpace B S hS hUo hUoqc).union
        (isCompact_range_of_isQuasiCompactSpace B S hS hU' hU'qc))
  have hN := isQuasicoherentOnSite_isFiniteType_of_pair B S hS
    (openSubspaceHomOfLe B S hS hUo hU'' hUoU'') (openSubspaceHomOfLe B S hS hU' hU'' hU'U'')
    (isEtale_openSubspaceHomOfLe B S hS hUo hU'' hUoU'')
    (isEtale_openSubspaceHomOfLe B S hS hU' hU'' hU'U'')
    (fun z ↦ (hrange.subset (Set.mem_range_self z)).imp
      (mem_range_openSubspaceHomOfLe B S hS hUo hU'' hUoU'')
      (mem_range_openSubspaceHomOfLe B S hS hU' hU'' hU'U''))
    (etaleSubmoduleRestrict B S hS _ (isEtale_openSubspaceHom B S hS U'' hU'') N)
    (isQuasicoherentOnSite_isFiniteType_restrict_ofLe B S hS hUo hU'' hUoU'' N (hNA ▸ ⟨hAq, hAf⟩))
    (isQuasicoherentOnSite_isFiniteType_restrict_ofLe B S hS hU' hU'' hU'U'' N (hNG ▸ ⟨hGq, hGf⟩))
  obtain ⟨K, hKq, hKf, hK⟩ := extension_of_isElementaryDistinguishedSquare_of_le B S hS hsq
    hWqs hVa hPV U'' hU'' hUoU'' hU''qc F hF _ hN.1 hN.2
  exact ⟨K, hKq, hKf, (etaleSubmoduleRestrict_eq_of_le B S hS hU' hU'' hU'U'' hK).trans hNG⟩

end AlgebraicGeometry.Space

end
