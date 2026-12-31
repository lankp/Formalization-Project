/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjectExtensionOfColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumEffective
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardExactSequence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSubmoduleGluing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeFilteredColimit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionModulePushforward
public import Preliminaries.Categories.Abelian.GraphKernelAdjunction
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# Extension of submodules of finite type from an open subspace

The case of an algebraic space on which quasi-coherent modules are the colimits of their
quasi-coherent submodules of finite type.

## Main results

* `AlgebraicGeometry.Space.exists_finiteTypeQuasicoherentSubobject_extension_of_isColimit`: a
  quasi-coherent submodule of finite type of `F|_U` is the restriction of one of `F`.
* `AlgebraicGeometry.Space.exists_etaleSubmodule_extension_of_isColimit`: the same for subsheaves.

## References

* [Stacks Project, Tag 0853](https://stacks.math.columbia.edu/tag/0853)
* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {U X : AlgebraicSpaces B S hS}

/-- The category of modules on an algebraic space is abelian. -/
local instance (Y : AlgebraicSpaces B S hS) : Abelian (Modules.{u, u} B S hS Y.1 Y.2) :=
  SheafOfModules.instAbelian.{u, u, u, u + 1}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)

/-- The category of modules on an algebraic space is a Grothendieck category. -/
local instance (Y : AlgebraicSpaces B S hS) :
    IsGrothendieckAbelian.{u} (Modules.{u, u} B S hS Y.1 Y.2) :=
  have : EssentiallySmall.{u} (smallEtaleRingedSite B S hS Y.1 Y.2).C :=
    inferInstanceAs (EssentiallySmall.{u} (SmallEtale B S hS Y.1))
  SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _

/-- Étale restriction of modules preserves colimits. -/
theorem preservesColimitsOfSize_etaleModulePullback (h : U ⟶ X)
    (hh : IsEtale B S hS h.hom) :
    PreservesColimitsOfSize.{u, u} (etaleModulePullback.{u, u} B S hS h hh) :=
  DCAG.SheafOfModules.pushforward_preservesColimits.{u + 1, u, u, u + 1, u, u}
    (J := SmallEtale.topology B S hS U.1) (K := SmallEtale.topology B S hS X.1)
    (R := structureRingSheaf B S hS X)
    (smallEtalePostcomp B S hS h hh) (𝟙 (structureRingSheaf B S hS U))

/-- Let `j : U ⟶ X` be an open immersion such that `j_*` preserves quasi-coherence. A
quasi-coherent submodule `G` of `F|_U` is the restriction of a quasi-coherent submodule of `F`. -/
private theorem exists_isQuasicoherentOnSite_mono_pullbackIso (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom)
    (hpush : ∀ M : Modules.{u, u} B S hS U.1 U.2, M.IsQuasicoherentOnSite →
      ((modulePushforward B S hS j).obj M).IsQuasicoherentOnSite)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite]
    {G : Modules.{u, u} B S hS U.1 U.2}
    (g : G ⟶ (etaleModulePullback.{u, u} B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj F)
    [Mono g] (hG : G.IsQuasicoherentOnSite) :
    ∃ (H : Modules.{u, u} B S hS X.1 X.2) (_ : H.IsQuasicoherentOnSite) (p : H ⟶ F) (_ : Mono p)
      (e : (etaleModulePullback.{u, u} B S hS j
        (isEtale_of_isOpenImmersion B S hS hj)).obj H ≅ G),
      e.hom ≫ g = (etaleModulePullback.{u, u} B S hS j
        (isEtale_of_isOpenImmersion B S hS hj)).map p := by
  have hje := isEtale_of_isOpenImmersion B S hS hj
  have : (etaleModulePullback.{u, u} B S hS j hje).Additive :=
    etaleModulePullback_additive B S hS j hje
  have : PreservesFiniteLimits (etaleModulePullback.{u, u} B S hS j hje) :=
    preservesFiniteLimits_etaleModulePullback B S hS j hje
  have hff := fullyFaithfulModulePushforwardOfIsOpenImmersion B S hS j hj
  have := hff.full
  have := hff.faithful
  let adj := etaleModulePullbackAdjunction B S hS j hje
  have := hpush _ hG
  have := hpush _ (isQuasicoherentOnSite_etaleModulePullback B S hS j hje F inferInstance)
  have : (F ⊞ (modulePushforward B S hS j).obj G).IsQuasicoherentOnSite :=
    SheafOfModules.IsQuasicoherentOnSite.biprod
      (fun M _ _ a h ↦ DCAG.SheafOfModules.hasGlobalPresentation_overMap M a h)
      inferInstance inferInstance
  exact ⟨DCAG.GraphKernel.graphKernel adj F g,
    isQuasicoherentOnSite_kernel_of_quasicoherent B S hS X.1 X.2
      (DCAG.GraphKernel.graphKernelMap adj F g),
    DCAG.GraphKernel.graphKernelProjection adj F g,
    DCAG.GraphKernel.graphKernelProjection_mono adj F g,
    DCAG.GraphKernel.graphKernelPullbackIso adj F g,
    DCAG.GraphKernel.graphKernelPullbackIso_hom_comp adj F g⟩

/-- Let `U ⟶ X` be étale with `U` quasi-compact, and `H` the colimit of its quasi-coherent
submodules of finite type. If `H|_U` is of finite type, then it is the restriction of one of them.
-/
private theorem exists_isFiniteType_mono_isIso_map (j : U ⟶ X) (hj : IsEtale B S hS j.hom)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (H : Modules.{u, u} B S hS X.1 X.2)
    [H.IsQuasicoherentOnSite]
    (hcol : IsColimit (finiteTypeQuasicoherentSubobjectCocone B S hS X.1 X.2 H))
    (hft : ((etaleModulePullback.{u, u} B S hS j hj).obj H).IsFiniteType) :
    ∃ (K : Modules.{u, u} B S hS X.1 X.2) (_ : K.IsQuasicoherentOnSite) (_ : K.IsFiniteType)
      (ι : K ⟶ H) (_ : Mono ι), IsIso ((etaleModulePullback.{u, u} B S hS j hj).map ι) := by
  let T := FiniteTypeQuasicoherentSubobject B S hS X.1 X.2 H
  have := isFiltered_finiteTypeQuasicoherentSubobject B S hS X.1 X.2 H
  have : Small.{u} T := small_of_injective (f := fun G ↦ G.obj) fun _ _ h ↦
    ObjectProperty.FullSubcategory.ext h
  let e := (equivSmallModel.{u} T).symm
  have : IsFiltered (SmallModel.{u} T) := IsFiltered.of_equivalence (equivSmallModel.{u} T)
  let D := e.functor ⋙ finiteTypeQuasicoherentSubobjectFunctor B S hS X.1 X.2 H
  let c := (finiteTypeQuasicoherentSubobjectCocone B S hS X.1 X.2 H).whisker e.functor
  have hc (i) : Mono (c.ι.app i) := inferInstanceAs (Mono (e.functor.obj i).obj.arrow)
  have : PreservesFiniteLimits (etaleModulePullback.{u, u} B S hS j hj) :=
    preservesFiniteLimits_etaleModulePullback B S hS j hj
  have := preservesColimitsOfSize_etaleModulePullback B S hS j hj
  obtain ⟨i, hi⟩ := exists_isIso_ι_of_isFiniteType_of_isQuasiCompactSpace B S hS hUqc
    (D ⋙ etaleModulePullback.{u, u} B S hS j hj)
    ((etaleModulePullback.{u, u} B S hS j hj).mapCocone c)
    (isColimitOfPreserves _ (hcol.whiskerEquivalence e))
    (fun {i i'} f ↦
      have := hc i
      have : Mono (D.map f) := mono_of_mono_fac (c.w f)
      preserves_mono_of_preservesLimit (etaleModulePullback.{u, u} B S hS j hj) (D.map f)) hft
  exact ⟨D.obj i, (e.functor.obj i).property.1, (e.functor.obj i).property.2, c.ι.app i, hc i, hi⟩

/-- Let `j : U ⟶ X` be an open immersion with `U` quasi-compact such that `j_*` preserves
quasi-coherence, and suppose that the quasi-coherent modules on `X` are the colimits of their
quasi-coherent submodules of finite type. A quasi-coherent submodule of finite type of `F|_U` is
the restriction of one of `F`. -/
theorem exists_finiteTypeQuasicoherentSubobject_extension_of_isColimit (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom)
    (hpush : ∀ M : Modules.{u, u} B S hS U.1 U.2, M.IsQuasicoherentOnSite →
      ((modulePushforward B S hS j).obj M).IsQuasicoherentOnSite)
    (hcol : ∀ H : Modules.{u, u} B S hS X.1 X.2, H.IsQuasicoherentOnSite →
      Nonempty (IsColimit (finiteTypeQuasicoherentSubobjectCocone B S hS X.1 X.2 H)))
    (hUqc : IsQuasiCompactSpace B S hS U.1)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite]
    (G : Subobject ((etaleModulePullback.{u, u} B S hS j
      (isEtale_of_isOpenImmersion B S hS hj)).obj F))
    [(G : Modules.{u, u} B S hS U.1 U.2).IsQuasicoherentOnSite]
    [(G : Modules.{u, u} B S hS U.1 U.2).IsFiniteType] :
    ∃ G' : Subobject F, (G' : Modules.{u, u} B S hS X.1 X.2).IsQuasicoherentOnSite ∧
      (G' : Modules.{u, u} B S hS X.1 X.2).IsFiniteType ∧
      ∃ e : (etaleModulePullback.{u, u} B S hS j
            (isEtale_of_isOpenImmersion B S hS hj)).obj
          (G' : Modules.{u, u} B S hS X.1 X.2) ≅ (G : Modules.{u, u} B S hS U.1 U.2),
        (etaleModulePullback.{u, u} B S hS j
            (isEtale_of_isOpenImmersion B S hS hj)).map G'.arrow = e.hom ≫ G.arrow := by
  have hje := isEtale_of_isOpenImmersion B S hS hj
  obtain ⟨H, hH, p, hp, e, he⟩ :=
    exists_isQuasicoherentOnSite_mono_pullbackIso B S hS j hj hpush F G.arrow inferInstance
  obtain ⟨K, hK, hKf, ι, hι, hiso⟩ := exists_isFiniteType_mono_isIso_map B S hS j hje hUqc H
    (hcol H hH).some (DCAG.SheafOfModules.isFiniteType_of_epi e.inv inferInstance)
  have := mono_comp ι p
  let i := Subobject.underlyingIso (ι ≫ p)
  refine ⟨Subobject.mk (ι ≫ p), SheafOfModules.IsQuasicoherentOnSite.of_iso i.symm hK,
    DCAG.SheafOfModules.isFiniteType_of_epi i.inv hKf,
    (etaleModulePullback.{u, u} B S hS j hje).mapIso i ≪≫
      asIso ((etaleModulePullback.{u, u} B S hS j hje).map ι) ≪≫ e, ?_⟩
  rw [← Subobject.underlyingIso_hom_comp_eq_mk, Functor.map_comp, Functor.map_comp, ← he]
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc, i]

/-- If the restriction of a monomorphism `m : A ⟶ M` along an étale morphism is isomorphic to the
inclusion of `G`, then the restriction of the image of `m` is `G`. -/
theorem etaleSubmoduleRestrict_monoRange {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom) {M A : Modules.{u, u} B S hS X.1 X.2} (m : A ⟶ M) (hm : Mono m)
    (G : ((etaleModulePullback.{u, u} B S hS g hg).obj M).Submodule)
    (e : (etaleModulePullback.{u, u} B S hS g hg).obj A ≅ G.toSheafOfModules)
    (he : (etaleModulePullback.{u, u} B S hS g hg).map m = e.hom ≫ G.ι) :
    etaleSubmoduleRestrict B S hS g hg (DCAG.SheafOfModules.monoRange m hm) = G := by
  refine SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun V ↦ ?_)
  ext s
  have hval : ∀ a, m.val.app (op ((smallEtalePostcomp B S hS g hg).obj V.unop)) a =
      (G.ι.val.app V) (e.hom.val.app V a) := fun a ↦
    congrArg (fun k ↦ k.val.app V a) he
  constructor
  · rintro ⟨a, rfl⟩
    exact (congrArg (· ∈ G.obj V) (hval a)).mpr (e.hom.val.app V a).2
  · intro hs
    refine ⟨e.inv.val.app V ⟨s, hs⟩, ?_⟩
    have h₁ : e.hom.val.app V (e.inv.val.app V ⟨s, hs⟩) = ⟨s, hs⟩ :=
      congrArg (fun k ↦ k.val.app V ⟨s, hs⟩) e.inv_hom_id
    exact (hval _).trans (congrArg (G.ι.val.app V) h₁)

/-- Under the assumptions of `exists_finiteTypeQuasicoherentSubobject_extension_of_isColimit`, a
quasi-coherent subsheaf of modules of finite type of `F|_U` is the restriction of one of `F`. -/
theorem exists_etaleSubmodule_extension_of_isColimit (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom)
    (hpush : ∀ M : Modules.{u, u} B S hS U.1 U.2, M.IsQuasicoherentOnSite →
      ((modulePushforward B S hS j).obj M).IsQuasicoherentOnSite)
    (hcol : ∀ H : Modules.{u, u} B S hS X.1 X.2, H.IsQuasicoherentOnSite →
      Nonempty (IsColimit (finiteTypeQuasicoherentSubobjectCocone B S hS X.1 X.2 H)))
    (hUqc : IsQuasiCompactSpace B S hS U.1)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (G : ((etaleModulePullback.{u, u} B S hS j (isEtale_of_isOpenImmersion B S hS hj)).obj
      F).Submodule)
    (hGq : G.toSheafOfModules.IsQuasicoherentOnSite) (hGf : G.toSheafOfModules.IsFiniteType) :
    ∃ K : F.Submodule, K.toSheafOfModules.IsQuasicoherentOnSite ∧
      K.toSheafOfModules.IsFiniteType ∧
      etaleSubmoduleRestrict B S hS j (isEtale_of_isOpenImmersion B S hS hj) K = G := by
  let G₀ : Subobject ((etaleModulePullback.{u, u} B S hS j
      (isEtale_of_isOpenImmersion B S hS hj)).obj F) := Subobject.mk G.ι
  let eG := Subobject.underlyingIso G.ι
  have : (G₀ : Modules.{u, u} B S hS U.1 U.2).IsQuasicoherentOnSite :=
    SheafOfModules.IsQuasicoherentOnSite.of_iso eG.symm hGq
  have : (G₀ : Modules.{u, u} B S hS U.1 U.2).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_epi eG.inv hGf
  have : F.IsQuasicoherentOnSite := hF
  obtain ⟨G', hG'q, hG'f, e, he⟩ :=
    exists_finiteTypeQuasicoherentSubobject_extension_of_isColimit B S hS j hj hpush hcol hUqc
      F G₀
  refine ⟨DCAG.SheafOfModules.monoRange G'.arrow inferInstance, ?_, ?_, ?_⟩
  · exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      (DCAG.SheafOfModules.monoRangeIso G'.arrow inferInstance) hG'q
  · exact DCAG.SheafOfModules.isFiniteType_of_epi
      (DCAG.SheafOfModules.monoRangeIso G'.arrow inferInstance).hom hG'f
  · refine etaleSubmoduleRestrict_monoRange B S hS j _ G'.arrow inferInstance G
      (e ≪≫ eG) ?_
    rw [he, Iso.trans_hom, Category.assoc]
    congr 1
    exact (Subobject.underlyingIso_hom_comp_eq_mk G.ι).symm

end AlgebraicGeometry.Space
