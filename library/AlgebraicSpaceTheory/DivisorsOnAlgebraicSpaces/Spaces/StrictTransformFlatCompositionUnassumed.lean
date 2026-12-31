/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformFlatCompositionUnassumed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FlatModuleSupportedSections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ReesProjBaseChangeComposition
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformEtaleRestriction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformExceptionalPreimage
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformOffExceptional
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformSpaceComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EffectiveCartierChartPairs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffinePushforwardQuasicoherentExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedFunctionsKernelIdeal
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import SchemeTheory.Descent.AffineOpenEtaleLocal
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.ReesSituationComparison
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# The strict transform of flat modules, and under two blowups

## Main results

* `AlgebraicGeometry.Space.exists_modulePullback_supportedQuotientIso`: the quotient of a module by
  its sections supported on a closed set commutes with isomorphisms of spaces.
* `AlgebraicGeometry.Space.isIso_strictTransformSheafQuotient_of_isFlatOverAtGeometricPoint`: the
  strict transform of a module flat over the points of the centre is its pullback.
* `AlgebraicGeometry.Space.exists_strictTransformSheaf_comp_iso`,
  `AlgebraicGeometry.Space.exists_strictTransformSpace_comp_iso`: the strict transform of a module
  and of a space under two blowups.

## References

* [Stacks Project, Tag 0865](https://stacks.math.columbia.edu/tag/0865)
* [Stacks Project, Tag 0868](https://stacks.math.columbia.edu/tag/0868)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `e : P ⟶ Q` be étale, `T` a closed set of points of `Q` with inverse image `T'` in `P`, and
`α : e^*M ≅ N`.  Then `e^*` carries the quotient of `M` by its sections supported on `T` to the
quotient of `N` by its sections supported on `T'`, compatibly with `α`. -/
theorem exists_modulePullback_supportedQuotientIso {P Q : AlgebraicSpaces B S hS} (e : P ⟶ Q)
    (he : IsEtale B S hS e.hom) {T : Set (points B S hS Q.1)} (hT : IsClosed T)
    {T' : Set (points B S hS P.1)} (hT' : T' = pointsMap B S hS P.1 e.hom ⁻¹' T)
    {M : Modules.{u, u} B S hS Q.1 Q.2} {N : Modules.{u, u} B S hS P.1 P.2}
    (α : (modulePullback B S hS e).obj M ≅ N) :
    ∃ θ : (modulePullback B S hS e).obj
          (cokernel (supportedSectionsSubmodule B S hS Q.1 Q.2 T M).ι) ≅
        cokernel (supportedSectionsSubmodule B S hS P.1 P.2 T' N).ι,
      (modulePullback B S hS e).map
          (cokernel.π (supportedSectionsSubmodule B S hS Q.1 Q.2 T M).ι) ≫ θ.hom =
        α.hom ≫ cokernel.π (supportedSectionsSubmodule B S hS P.1 P.2 T' N).ι := by
  subst hT'
  have hcl := hT.preimage ((pointTopologyFamily B S hS).continuous P.2 Q.2 e.hom)
  let j := openOffSubspaceι B S hS P _ hcl
  have hj : IsEtale B S hS j.hom := isEtale_openOffSubspaceι B S hS P _ hcl
  set π := cokernel.π (supportedSectionsSubmodule B S hS Q.1 Q.2 T M).ι
  have := (modulePullbackAdjunction B S hS e).leftAdjoint_preservesColimits.{u, u}
  have hiso : IsIso ((modulePullback B S hS (j ≫ e)).map π) :=
    isIso_modulePullback_map_cokernelπ_supportedSectionsSubmodule B S hS (j ≫ e)
      (isEtale_comp B S hS hj he) T (fun v hv ↦ by
        have h := (range_pointsMap_openOffSubspaceι B S hS P _ hcl).le ⟨v, rfl⟩
        exact h ((congrArg (· ∈ T) (pointsMap_comp_apply B S hS j.hom e.hom v)).mp hv)) M
  have : Mono j.hom := mono_openOffSubspaceι B S hS P _ hcl
  have hm : Mono ((modulePullback B S hS (j ≫ e)).map π) := IsIso.mono_of_iso _
  have hmono : Mono ((modulePullback B S hS j).map ((modulePullback B S hS e).map π)) :=
    ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff (Arrow.isoMk
      ((modulePullbackCompIso B S hS j e).app _) ((modulePullbackCompIso B S hS j e).app _)
      ((modulePullbackCompIso B S hS j e).hom.naturality π).symm)).2 hm
  have hker := kernelSectionsSupportedIn_of_mono_modulePullback_map B S hS j hj _ hcl
    (fun a φ hφ ↦ factorsThrough_openOffSubspace B S hS P _ hcl
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS a) φ hφ)
    (α.inv ≫ (modulePullback B S hS e).map π) (by
      rw [Functor.map_comp]
      exact mono_comp' (IsIso.mono_of_iso _) hmono)
  obtain ⟨θ, hθ⟩ := exists_supportedQuotientIso _ _ (epi_comp _ _) hker
    (hasNoSectionsSupportedIn_of_iso B S hS _
      ((modulePullbackIsoEtaleModulePullback B S hS e he).app _)
      (hasNoSectionsSupportedIn_etaleModulePullback B S hS e he T _
        (hasNoSectionsSupportedIn_cokernel_supportedSectionsSubmodule B S hS Q T hT M)))
  refine ⟨θ.symm, ?_⟩
  rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hθ, Iso.hom_inv_id_assoc]

section Flat

variable {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)

/-- **Stacks 0865, part (2).**  Let `b` be the blowup of `A` in `Z`, and `F` a quasi-coherent module
on `X` that is flat over `A` at the geometric points over `Z`.  Then the quotient map from the
pullback of `F` to the strict transform of `F` is an isomorphism. -/
@[stacks 0865 "part (2)"]
theorem isIso_strictTransformSheafQuotient_of_isFlatOverAtGeometricPoint
    (Z : ClosedSubspaces B S hS A.1) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (hb : IsBlowupAlong B S hS Z b)
    (hflat : ∀ xbar : GeometricPoint B S hS X.1,
      pointsMap B S hS X.1 f.hom xbar.image ∈
          Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) →
        IsFlatOverAtGeometricPoint B S hS f F xbar) :
    IsIso (strictTransformSheafQuotient B S hS f b (Z.1.preimage b.hom) F) :=
  cokernel.π_of_zero
    (supportedSections_exceptionalPreimage_ι_eq_zero_of_isFlatOverAtGeometricPoint B S hS f b Z
      hb F hF hflat)

end Flat

section Composition

variable {A X A' A'' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A) (c : A'' ⟶ A')

/-- **Stacks 0868, part (1).**  Let `b : A' ⟶ A` be the blowup of `A` in `Z`, `c : A'' ⟶ A'` the
blowup of `A'` in `Z'`, and `c ≫ b` the blowup of `A` in `Y`, where `|Y| = |Z| ∪ |b|(|Z'|)`.  Then,
for a module `F` on `X`, the strict transform of `F` along `c ≫ b` is the strict transform along `c`
of the strict transform of `F` along `b`, compatibly with the isomorphism
`(X ×_A A') ×_{A'} A'' ≅ X ×_A A''` and with the quotient maps. -/
@[stacks 0868 "part (1)"]
theorem exists_strictTransformSheaf_comp_iso (Z : ClosedSubspaces B S hS A.1)
    (Z' : ClosedSubspaces B S hS A'.1) (Y : ClosedSubspaces B S hS A.1)
    (F : Modules.{u, u} B S hS X.1 X.2)
    (hb : IsBlowupAlong B S hS Z b) (hc : IsBlowupAlong B S hS Z' c)
    (hY : IsCompositeCentre B S hS b Z Z' Y) (_hd : IsBlowupAlong B S hS Y (c ≫ b)) :
    ∃ e : strictTransformPullback B S hS (strictTransformPullbackToBlowUp B S hS f b) c ≅
        strictTransformPullback B S hS f (c ≫ b),
      ∃ hsrc : e.hom ≫ strictTransformPullbackToSource B S hS f (c ≫ b) =
          strictTransformPullbackToSource B S hS
              (strictTransformPullbackToBlowUp B S hS f b) c ≫
            strictTransformPullbackToSource B S hS f b,
      (e.hom ≫ strictTransformPullbackToBlowUp B S hS f (c ≫ b) =
        strictTransformPullbackToBlowUp B S hS
          (strictTransformPullbackToBlowUp B S hS f b) c) ∧
      ∃ cmp : (modulePullback B S hS e.hom).obj
            (strictTransformSheaf B S hS f (c ≫ b) (Y.1.preimage (c ≫ b).hom) F) ≅
          strictTransformSheaf B S hS (strictTransformPullbackToBlowUp B S hS f b) c
            (Z'.1.preimage c.hom) (strictTransformSheaf B S hS f b (Z.1.preimage b.hom) F),
        (modulePullback B S hS e.hom).map
              (strictTransformSheafQuotient B S hS f (c ≫ b)
                (Y.1.preimage (c ≫ b).hom) F) ≫ cmp.hom =
          (strictTransformInnerModulePullbackIso B S hS f (c ≫ b)
              (strictTransformPullbackToSource B S hS f b)
              (strictTransformPullbackToBlowUp B S hS f b) c e.hom hsrc F).hom ≫
            (modulePullback B S hS (strictTransformPullbackToSource B S hS
                  (strictTransformPullbackToBlowUp B S hS f b) c)).map
                (strictTransformSheafQuotient B S hS f b (Z.1.preimage b.hom) F) ≫
              strictTransformSheafQuotient B S hS
                (strictTransformPullbackToBlowUp B S hS f b) c (Z'.1.preimage c.hom)
                (strictTransformSheaf B S hS f b (Z.1.preimage b.hom) F) := by
  refine ⟨iteratedStrictTransformPullbackIso B S hS f b c,
    iteratedStrictTransformPullbackIso_hom_toSource B S hS f b c,
    iteratedStrictTransformPullbackIso_hom_toBlowUp B S hS f b c, ?_⟩
  have hY' : IsClosed (exceptionalPreimageSet B S hS f (c ≫ b) (Y.1.preimage (c ≫ b).hom)) :=
    isClosed_exceptionalPreimageSet B S hS f (c ≫ b) _
      (isClosedSubspace_preimage B S hS (c ≫ b).hom Y.1 A.2 A''.2 Y.2)
  obtain ⟨θ, hθ⟩ := exists_modulePullback_supportedQuotientIso B S hS
    (iteratedStrictTransformPullbackIso B S hS f b c).hom (isEtale_of_isIso B S hS _) hY'
    (exceptionalPreimageSet_eq_preimage_of_comp_eq B S hS f (c ≫ b)
      (Y.1.preimage (c ≫ b).hom) (strictTransformPullbackToBlowUp B S hS f b) c
      (Y.1.preimage (c ≫ b).hom) (𝟙 A'') (iteratedStrictTransformPullbackIso B S hS f b c).hom
      (by rw [iteratedStrictTransformPullbackIso_hom_toBlowUp, Category.comp_id]) (by simp))
    (strictTransformInnerModulePullbackIso B S hS f (c ≫ b)
      (strictTransformPullbackToSource B S hS f b)
      (strictTransformPullbackToBlowUp B S hS f b) c
      (iteratedStrictTransformPullbackIso B S hS f b c).hom
      (iteratedStrictTransformPullbackIso_hom_toSource B S hS f b c) F)
  obtain ⟨cmp, hcmp⟩ := exists_iteratedStrictTransformSheaf_iso B S hS
    (strictTransformPullbackToBlowUp B S hS f b) c Z' hc (Y.1.preimage (c ≫ b).hom)
    (exceptionalPreimageSet B S hS f b (Z.1.preimage b.hom))
    (isClosed_exceptionalPreimageSet B S hS f b _
      (isClosedSubspace_preimage B S hS b.hom Z.1 A.2 A'.2 Z.2))
    ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F)
    (exceptionalPreimageSet_compositeCentre B S hS f c hb Z' Y hY)
  refine ⟨θ ≪≫ cmp, ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cmp.hom) hθ).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg _ hcmp)

/-- **Stacks 0868, part (2).**  In the situation of part (1), the strict transform of `X` along
`c ≫ b` is the strict transform along `c` of the strict transform `X'` of `X` along `b`, over the
morphism `X' ×_{A'} A'' ⟶ X ×_A A''`. -/
@[stacks 0868 "part (2)"]
theorem exists_strictTransformSpace_comp_iso (Z : ClosedSubspaces B S hS A.1)
    (Z' : ClosedSubspaces B S hS A'.1) (Y : ClosedSubspaces B S hS A.1)
    (hb : IsBlowupAlong B S hS Z b) (hc : IsBlowupAlong B S hS Z' c)
    (hY : IsCompositeCentre B S hS b Z Z' Y) (hd : IsBlowupAlong B S hS Y (c ≫ b)) :
    ∃ (k : strictTransformPullback B S hS
          (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)) c ⟶
        strictTransformPullback B S hS f (c ≫ b))
      (j : strictTransformSpace B S hS
          (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)) c
          (Z'.1.preimage c.hom) ≅
        strictTransformSpace B S hS f (c ≫ b) (Y.1.preimage (c ≫ b).hom)),
      (k ≫ strictTransformPullbackToSource B S hS f (c ≫ b) =
        strictTransformPullbackToSource B S hS
            (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)) c ≫
          strictTransformSpaceι B S hS f b (Z.1.preimage b.hom) ≫
            strictTransformPullbackToSource B S hS f b) ∧
      (k ≫ strictTransformPullbackToBlowUp B S hS f (c ≫ b) =
        strictTransformPullbackToBlowUp B S hS
          (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)) c) ∧
      j.hom ≫ strictTransformSpaceι B S hS f (c ≫ b) (Y.1.preimage (c ≫ b).hom) =
        strictTransformSpaceι B S hS
            (strictTransformSpaceToBlowUp B S hS f b (Z.1.preimage b.hom)) c
            (Z'.1.preimage c.hom) ≫ k :=
  let ⟨j, hj⟩ := exists_iteratedStrictTransformSpace_iso B S hS f b c Z Z' Y hb hc hY hd
  ⟨iteratedStrictTransformSpaceMap B S hS f b c (Z.1.preimage b.hom), j,
    iteratedStrictTransformSpaceMap_toSource B S hS f b c (Z.1.preimage b.hom),
    iteratedStrictTransformSpaceMap_toBlowUp B S hS f b c (Z.1.preimage b.hom), hj⟩

end Composition

end AlgebraicGeometry.Space

end
