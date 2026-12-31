/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualizingComplexEtaleCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexSyntomicDescent
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme

/-!
# Dualizing complexes on algebraic spaces

Let `X` be a locally Noetherian algebraic space and `K` in `D_QCoh(𝒪_X)`. For an étale chart `U ⟶ X`
by a scheme, `D_QCoh` of the small étale site of `U` is `D_QCoh(𝒪_U)`. So one can ask whether the
restriction of `K` to `U` is a dualizing complex. This holds for every étale chart if it holds for
one that is surjective, since dualizing complexes ascend and descend along étale morphisms.

## Main definitions

* `AlgebraicGeometry.Space.IsDualizingOnRepresented`: a complex on the small étale site of a scheme
  `U` is dualizing if it comes from a dualizing complex on `U`.
* `AlgebraicGeometry.Space.IsDualizingRestriction`: the restriction of `K` to an étale chart is
  dualizing.
* `AlgebraicGeometry.Space.IsDualizingComplexOnSpace`: `K` is a dualizing complex on `X`.

## Main results

* `AlgebraicGeometry.Space.isLocallyNoetherian_of_etaleChart`: an étale chart of a locally
  Noetherian algebraic space is locally Noetherian.
* `AlgebraicGeometry.Space.forall_isDualizingOnChart_iff_exists_surjective`: the restriction of `K`
  to every étale chart is dualizing if and only if that to some surjective one is.

## References

* [Stacks Project, Tag 03E8](https://stacks.math.columbia.edu/tag/03E8)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
* [Stacks Project, Tag 0E4N](https://stacks.math.columbia.edu/tag/0E4N)
* [Stacks Project, Tag 0E4X](https://stacks.math.columbia.edu/tag/0E4X)
* [Stacks Project, Tag 0E4Y](https://stacks.math.columbia.edu/tag/0E4Y)
* [Stacks Project, Tag 0E4Z](https://stacks.math.columbia.edu/tag/0E4Z)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat
  AlgebraicGeometry.preservesFiniteColimits_modulesPullback
    AlgebraicGeometry.Scheme.Modules.instAdditivePullback

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- An étale chart of a locally Noetherian algebraic space is locally Noetherian. -/
theorem isLocallyNoetherian_of_etaleChart (hX : IsAlgebraicSpace B S hS X)
    (hN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ) :
    IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
  ((exists_atlas_iff_forall_etale B S hS X
    (fun T : Scheme.{u} => IsLocallyNoetherian T) hX).mp hN) U φ hφ

/-- Let `U` be a locally Noetherian scheme of the site. An object `M` of the derived category of
modules on the small étale site of `U` is a dualizing complex if it is isomorphic to `ε^* ω` for a
dualizing complex `ω` on `U`, where `ε` is the morphism from the small étale site to the Zariski
site. -/
def IsDualizingOnRepresented (U : BigFppfOver B S hS)
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)]
    (M : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))) : Prop :=
  ∃ ω : DerivedCategory ((BigFppfOver.toScheme B S hS).obj U).Modules,
    DCAG.Duality.IsDualizingComplex ω ∧
      Nonempty (M ≅ (representedDerivedAssociatedModule B S hS U).obj ω)

/-- The restriction of a complex `K` on a locally Noetherian algebraic space `X` to an étale chart
`φ : U ⟶ X` is a dualizing complex. -/
def IsDualizingRestriction (hX : IsAlgebraicSpace B S hS X)
    (hN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (K : DerivedCategory (Modules.{u, u} B S hS X hX))
    (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ) : Prop :=
  letI := isLocallyNoetherian_of_etaleChart B S hS X hX hN U φ hφ
  IsDualizingOnRepresented B S hS U
    ((representedChartDerivedRestriction B S hS hX U φ (isEtale_of_presheaf_etale B S hS hφ)).obj K)

/-- Let `φ : U ⟶ X` and `ψ : V ⟶ X` be étale charts of an algebraic space, with `φ` surjective. Then
`U ×_X V` is a scheme `W` with an étale projection to `U` and a surjective étale projection to `V`,
and `W ⟶ X` is an étale chart. -/
private theorem exists_etale_surjective_fibre_product
    (hX : IsAlgebraicSpace B S hS X)
    (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (hφs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (V : BigFppfOver B S hS) (ψ : yoneda.obj V ⟶ X)
    (hψ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) ψ) :
    ∃ (W : BigFppfOver B S hS) (q : W ⟶ U) (r : W ⟶ V),
      yoneda.map r ≫ ψ = yoneda.map q ≫ φ ∧ Etale ((BigFppfOver.toScheme B S hS).map q) ∧
        Etale ((BigFppfOver.toScheme B S hS).map r) ∧
        Surjective ((BigFppfOver.toScheme B S hS).map r) ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) (yoneda.map q ≫ φ) := by
  classical
  let _ : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hψRep : yoneda.relativelyRepresentable ψ :=
    (Functor.relativelyRepresentable.diag_iff (F := yoneda) (X := X)).mp
      hX.diagonal_representable ψ
  let p := hψRep.fst φ
  let q := hψRep.snd φ
  have hpull := hψRep.isPullback φ
  let r : hψRep.pullback φ ⟶ V := yoneda.preimage p
  have hrMap : yoneda.map r = p := yoneda.map_preimage p
  have hqEtale : Etale ((BigFppfOver.toScheme B S hS).map q) := hψ.property φ p q hpull
  exact ⟨_, q, r, by rw [hrMap]; exact hpull.w, hqEtale,
    hφ.property ψ (yoneda.map q) r (by simpa [hrMap] using hpull.flip),
    hφs.property ψ (yoneda.map q) r (by simpa [hrMap] using hpull.flip),
    etale_comp_of_scheme B S hS q φ hqEtale hφ⟩

/-- Let `ψ : V ⟶ X` be an étale chart and `r : W ⟶ V` étale. If the restriction of `K` to `V` is
`ε^* ω`, then the restriction of `K` to `W` is `ε^*` of the derived pullback of `ω`. -/
private theorem nonempty_iso_restriction_comp (hX : IsAlgebraicSpace B S hS X)
    (K : DerivedCategory (Modules.{u, u} B S hS X hX)) {V W : BigFppfOver B S hS}
    (ψ : yoneda.obj V ⟶ X) (hψ : IsEtale B S hS ψ) (r : W ⟶ V)
    (hr : Etale ((BigFppfOver.toScheme B S hS).map r))
    (hχ : IsEtale B S hS (yoneda.map r ≫ ψ))
    {ω : DerivedCategory ((BigFppfOver.toScheme B S hS).obj V).Modules}
    (e : (representedChartDerivedRestriction B S hS hX V ψ hψ).obj K ≅
      (representedDerivedAssociatedModule B S hS V).obj ω) :
    Nonempty ((representedChartDerivedRestriction B S hS hX W (yoneda.map r ≫ ψ) hχ).obj K ≅
      (representedDerivedAssociatedModule B S hS W).obj
        ((derivedPullback ((BigFppfOver.toScheme B S hS).map r).toLRSHom.toShHom).obj ω)) :=
  have hr' := isEtale_schemeSpaceMap B S hS _ r hr
  ⟨(representedChartDerivedRestrictionCompIso B S hS hX ψ hψ r hr' hχ).app K ≪≫
    (representedDerivedPullback B S hS r hr').mapIso e ≪≫
    (representedDerivedAssociatedModulePullbackIso B S hS r hr').app ω⟩

/-- The derived pullback along an étale morphism of schemes preserves quasi-coherent cohomology. -/
private theorem isQuasicoherent_homology_derivedPullback_of_etale {T' T : Scheme.{u}} (r : T' ⟶ T)
    [Etale r] (ω : DerivedCategory T.Modules)
    (hω : ∀ i, ((DerivedCategory.homologyFunctor _ i).obj ω).IsQuasicoherent) (i : ℤ) :
    ((DerivedCategory.homologyFunctor _ i).obj
      ((derivedPullback r.toLRSHom.toShHom).obj ω)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent _).prop_of_iso
    (((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
        (Scheme.Modules.pullback r) i).app ω).symm ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso
        ((Scheme.Modules.derivedPullbackIsoMapDerivedCategory r).app ω).symm)
    (DCAG.Modules.isQuasicoherent_pullback r _ (hω i))

/-- The restriction of `K` in `D_QCoh(𝒪_X)` to an étale chart `ψ : V ⟶ X` is `ε^* ω` for a complex
`ω` on `V` with quasi-coherent cohomology. -/
private theorem exists_iso_restriction_of_quasicoherent (hX : IsAlgebraicSpace B S hS X)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS X hX) {V : BigFppfOver B S hS}
    (ψ : yoneda.obj V ⟶ X) (hψ : IsEtale B S hS ψ) :
    ∃ ω : DerivedCategory ((BigFppfOver.toScheme B S hS).obj V).Modules,
      (∀ i, ((DerivedCategory.homologyFunctor _ i).obj ω).IsQuasicoherent) ∧
        Nonempty ((representedDerivedAssociatedModule B S hS V).obj ω ≅
          (representedChartDerivedRestriction B S hS hX V ψ hψ).obj K.obj) :=
  exists_representedDerivedAssociatedModule_iso B S hS V _
    (derivedQuasicoherent_etaleModulePullback B S hS (ObjectProperty.homMk ψ :
      (⟨yoneda.obj V, AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS V⟩ :
        AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩) hψ K.obj K.property)

/-- If the restriction of `K` in `D_QCoh(𝒪_X)` to a surjective étale chart is dualizing, then so is
the restriction to every étale chart. -/
private theorem isDualizingRestriction_of_surjective
    (hX : IsAlgebraicSpace B S hS X)
    (hN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (K : QuasicoherentDerivedCategory.{u, u} B S hS X hX)
    (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (hφs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (hdual : IsDualizingRestriction B S hS X hX hN K.obj U φ hφ)
    (V : BigFppfOver B S hS) (ψ : yoneda.obj V ⟶ X)
    (hψ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) ψ) :
    IsDualizingRestriction B S hS X hX hN K.obj V ψ hψ := by
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨W, q, r, hw, hq, hr, hrSurj, hχ⟩ :=
    exists_etale_surjective_fibre_product B S hS X hX U φ hφ hφs V ψ hψ
  let _ : IsLocallyNoetherian (T.obj U) := isLocallyNoetherian_of_etaleChart B S hS X hX hN U φ hφ
  let _ : IsLocallyNoetherian (T.obj V) := isLocallyNoetherian_of_etaleChart B S hS X hX hN V ψ hψ
  let _ : IsLocallyNoetherian (T.obj W) := isLocallyNoetherian_of_etaleChart B S hS X hX hN _ _ hχ
  have hψE := isEtale_of_presheaf_etale B S hS hψ
  have hχE := isEtale_of_presheaf_etale B S hS hχ
  obtain ⟨ωU, hωU, ⟨eU⟩⟩ := hdual
  -- the restriction to `U ×_X V` is dualizing
  have hW : DCAG.Duality.IsDualizingComplex
      ((derivedPullback (T.map q).toLRSHom.toShHom).obj ωU) :=
    DCAG.Duality.isDualizingComplex_derivedPullback_of_syntomic (T.map q)
      (@syntomic_of_etale _ _ (T.map q) hq) ωU
      (DCAG.Duality.isQuasicoherent_homology_of_isDualizingComplex hωU) hωU
  obtain ⟨e₁⟩ := nonempty_iso_restriction_comp B S hS X hX K.obj φ _ q hq hχE eU
  -- the restriction to `V` is given by a complex with quasi-coherent cohomology
  obtain ⟨ωV, hωV, ⟨eV⟩⟩ := exists_iso_restriction_of_quasicoherent B S hS X hX K ψ hψE
  obtain ⟨e₂⟩ := nonempty_iso_restriction_comp B S hS X hX K.obj ψ hψE r hr (hw ▸ hχE) eV.symm
  have e₃ : Nonempty ((representedChartDerivedRestriction B S hS hX W _ (hw ▸ hχE)).obj K.obj ≅
      (representedChartDerivedRestriction B S hS hX W _ hχE).obj K.obj) := by
    simp only [hw]
    exact ⟨Iso.refl _⟩
  obtain ⟨e⟩ := nonempty_iso_of_representedDerivedAssociatedModule_iso B S hS _ _ _
    (isQuasicoherent_homology_derivedPullback_of_etale (T.map r) ωV hωV)
    (DCAG.Duality.isQuasicoherent_homology_of_isDualizingComplex hW)
    (e₂.symm ≪≫ e₃.some ≪≫ e₁)
  exact ⟨ωV, DCAG.Duality.isDualizingComplex_of_isDualizingComplex_derivedPullback (T.map r) ωV hωV
    (DCAG.Duality.isDualizingComplex_of_iso e.symm hW), ⟨eV.symm⟩⟩

/-- Let `X` be a locally Noetherian algebraic space and `K` in `D_QCoh(𝒪_X)`. The restriction of `K`
to every étale chart of `X` by a scheme is a dualizing complex if and only if the restriction to
some surjective étale chart is one. -/
@[stacks 0E4Y]
theorem forall_isDualizingOnChart_iff_exists_surjective
    (hX : IsAlgebraicSpace B S hS X)
    (hN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (K : QuasicoherentDerivedCategory.{u, u} B S hS X hX) :
    (∀ (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
        (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) φ),
        IsDualizingRestriction B S hS X hX hN K.obj U φ hφ) ↔
      ∃ (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
        (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) φ),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) φ ∧
          IsDualizingRestriction B S hS X hX hN K.obj U φ hφ := by
  constructor
  · intro h
    obtain ⟨U, φ, hφs, hφe⟩ := hX.exists_atlas
    exact ⟨U, φ, hφe, hφs, h U φ hφe⟩
  · rintro ⟨U, φ, hφ, hφs, hdual⟩ V ψ hψ
    exact isDualizingRestriction_of_surjective B S hS X hX hN K U φ hφ hφs hdual V ψ hψ

/-- An object `K` of `D_QCoh(𝒪_X)`, for a locally Noetherian algebraic space `X`, is a dualizing
complex if its restriction to every étale chart of `X` by a scheme is one. -/
@[stacks 0E4Z]
def IsDualizingComplexOnSpace (hX : IsAlgebraicSpace B S hS X)
    (hN : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} => IsLocallyNoetherian T))
    (K : QuasicoherentDerivedCategory.{u, u} B S hS X hX) : Prop :=
  ∀ (U : BigFppfOver B S hS) (φ : yoneda.obj U ⟶ X)
    (hφ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ),
    IsDualizingRestriction B S hS X hX hN K.obj U φ hφ

end AlgebraicGeometry.Space

end
