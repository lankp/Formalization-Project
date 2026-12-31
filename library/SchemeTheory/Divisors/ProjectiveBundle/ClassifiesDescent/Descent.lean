/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/ClassifiesDescent/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.SheavesOfModules.ProjectiveBundleConormal.CanonicalMap
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.TwistPullback
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjUniversal
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOneRepresents
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.PullbackCover
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionDegreeSection.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.DegreeOneProductsGlue
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.ChartHom
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ProjectiveBundle.GlobalSection
public import SchemeTheory.Divisors.ProjectiveBundle.LocalChartPinning
public import SchemeTheory.Divisors.ProjectiveBundleConormal.PullbackTautologicalSection
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Classification of invertible quotients is local on the base

An isomorphism between two quotients of a module descends from an open cover, so a section of a
projective bundle classifies an invertible quotient if it does so locally on the base. The
tautological quotient map is computed on sections, and so are the comparisons of the pullbacks
involved.

## Main definitions

* `DCAG.RelativeProj.restrictChartFactorisationTwistIso`,
  `DCAG.RelativeProj.restrictChartFactorisationPullbackTwistIso`: the twisting sheaf of the
  projective bundle pulled back along a section and restricted to an affine open.
* `DCAG.RelativeProj.globalSectionPullbackTwistIsoOnCover`: the case of the section given by an
  invertible quotient.

## Main results

* `DCAG.Divisors.exists_iso_of_pullback_cover`: descent of an isomorphism of quotients.
* `DCAG.RelativeProj.TautologicalDatum.exists_classifies_of_pullback_cover`: classification is
  checked on an open cover.
* `DCAG.RelativeProj.TautologicalDatum.pullbackQuotientMap_val_app`: the quotient map given by a
  section of the bundle, on sections.
* `DCAG.RelativeProj.pullback_map_comp_pullbackIsoUnitOfOverIsoUnit_hom_unitSection`: the
  restriction of a quotient map to an open on which its target is trivial.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open DCAG.AlgebraicGeometry.ModuleHomGlue

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} {E M N : X.Modules}

/-- Let `p : E ⟶ M` be an epimorphism and `q : E ⟶ N` a morphism. If `M` and `N` are isomorphic over
each open of a cover, compatibly with `p` and `q`, then they are so over `X`. -/
public theorem exists_iso_of_pullback_cover {ι : Type u} (V : ι → X.Opens)
    (hV : ∀ x : X, ∃ i, x ∈ V i) (p : E ⟶ M) (q : E ⟶ N) [Epi p]
    (h : ∀ i : ι, ∃ α : (Scheme.Modules.pullback (V i).ι).obj M ≅
          (Scheme.Modules.pullback (V i).ι).obj N,
        (Scheme.Modules.pullback (V i).ι).map p ≫ α.hom =
          (Scheme.Modules.pullback (V i).ι).map q) :
    ∃ α : M ≅ N, p ≫ α.hom = q := by
  choose α hα using h
  have key : ∀ (i : ι) (W : X.Opens) (hW : W ≤ V i),
      (Scheme.Modules.pullback W.ι).map p ≫ pullbackRestrictLocal W hW (α i).hom =
        (Scheme.Modules.pullback W.ι).map q :=
    fun i W hW ↦
      ((congrArg (fun z ↦ z ≫ pullbackRestrictLocal W hW (α i).hom)
            (pullbackRestrictLocal_pullback_map p hW).symm).trans
          ((pullbackRestrictLocal_comp hW ((Scheme.Modules.pullback (V i).ι).map p)
              (α i).hom).symm.trans
            (congrArg (pullbackRestrictLocal W hW) (hα i)))).trans
        (pullbackRestrictLocal_pullback_map q hW)
  have hagree : ∀ (i j : ι) (W : X.Opens) (hi : W ≤ V i) (hj : W ≤ V j),
      pullbackRestrictLocal W hi (α i).hom = pullbackRestrictLocal W hj (α j).hom := by
    intro i j W hi hj
    have : (Scheme.Modules.pullback W.ι).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_adjunction
        (Scheme.Modules.pullbackPushforwardAdjunction W.ι)
    have : Epi ((Scheme.Modules.pullback W.ι).map p) := inferInstance
    exact (cancel_epi ((Scheme.Modules.pullback W.ι).map p)).mp
      ((key i W hi).trans (key j W hj).symm)
  refine ⟨glueIsoOfCover V hV (fun i ↦ (α i).hom) hagree,
    hom_ext_of_pullbackCover V hV fun i ↦ ?_⟩
  refine Eq.trans (Functor.map_comp _ p _) ?_
  refine Eq.trans (congrArg (fun z ↦ (Scheme.Modules.pullback (V i).ι).map p ≫ z) ?_) (hα i)
  exact pullback_map_glueOfCover V hV (fun i ↦ (α i).hom) hagree i

end DCAG.Divisors

namespace DCAG.RelativeProj

open DCAG.Divisors

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent]

/-- A section of the projective bundle classifies an invertible quotient if it does so over each
open of a cover. -/
public theorem TautologicalDatum.classifies_of_pullback_cover (D : TautologicalDatum X F)
    (σ : X ⟶ projectiveBundle X F) (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
    (Q : InvertibleQuotient X F) {ι : Type u} (V : ι → X.Opens)
    (hV : ∀ x : X, ∃ i, x ∈ V i)
    (h : ∀ i : ι, ∃ α : (Scheme.Modules.pullback (V i).ι).obj
            ((Scheme.Modules.pullback σ).obj D.twist) ≅
          (Scheme.Modules.pullback (V i).ι).obj Q.L,
        (Scheme.Modules.pullback (V i).ι).map (D.pullbackQuotientMap σ hσ) ≫ α.hom =
          (Scheme.Modules.pullback (V i).ι).map Q.q) :
    D.Classifies σ hσ Q :=
  (D.classifies_iff σ hσ Q).mpr
    (exists_iso_of_pullback_cover V hV (D.pullbackQuotientMap σ hσ) Q.q h)

variable {L : X.Modules}
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- The section `globalSection q` classifies `q` if it does so over each open of a cover. -/
public theorem TautologicalDatum.classifies_globalSection_of_pullback_cover
    (D : TautologicalDatum X F) (q : F ⟶ L) [hq : Epi q]
    {ι : Type u} (V : ι → X.Opens) (hV : ∀ x : X, ∃ i, x ∈ V i)
    (h : ∀ i : ι, ∃ α : (Scheme.Modules.pullback (V i).ι).obj
            ((Scheme.Modules.pullback (globalSection q)).obj D.twist) ≅
          (Scheme.Modules.pullback (V i).ι).obj L,
        (Scheme.Modules.pullback (V i).ι).map
              (D.pullbackQuotientMap (globalSection q)
                (globalSection_comp_projectiveBundleToBase q)) ≫ α.hom =
          (Scheme.Modules.pullback (V i).ι).map q) :
    D.Classifies (globalSection q) (globalSection_comp_projectiveBundleToBase q)
      ⟨L, ‹DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L›,
        q, hq⟩ :=
  D.classifies_of_pullback_cover _ _ _ V hV h

/-- If `globalSection q` classifies `q` over each open of a cover, then some section classifies `q`.
-/
public theorem TautologicalDatum.exists_classifies_of_pullback_cover
    (D : TautologicalDatum X F) (q : F ⟶ L) [hq : Epi q]
    {ι : Type u} (V : ι → X.Opens) (hV : ∀ x : X, ∃ i, x ∈ V i)
    (h : ∀ i : ι, ∃ α : (Scheme.Modules.pullback (V i).ι).obj
            ((Scheme.Modules.pullback (globalSection q)).obj D.twist) ≅
          (Scheme.Modules.pullback (V i).ι).obj L,
        (Scheme.Modules.pullback (V i).ι).map
              (D.pullbackQuotientMap (globalSection q)
                (globalSection_comp_projectiveBundleToBase q)) ≫ α.hom =
          (Scheme.Modules.pullback (V i).ι).map q) :
    ∃ σ : X ⟶ projectiveBundle X F,
      ∃ hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X,
        D.Classifies σ hσ
          ⟨L, ‹DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L›,
            q, hq⟩ :=
  ⟨globalSection q, globalSection_comp_projectiveBundleToBase q,
    D.classifies_globalSection_of_pullback_cover q V hV h⟩

/-! ### The pullback of the twisting sheaf over an affine open -/

section CoverTwist

open Opposite
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjTwistPinnedChart
open DCAG.SymGraded

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

/-- Let the restriction of a section `σ` to an affine open `V` factor through the chart as `h : V ⟶
Proj Γ(V, Sym F)`. The restriction to `V` of the pullback of the twisting sheaf along `σ` is the
pullback of `𝒪(1)` along `h`. -/
public def restrictChartFactorisationTwistIso (V : X.Opens) (hV : IsAffineOpen V)
    (σ : X ⟶ projectiveBundle X F) (τ : V.toScheme ⟶ projectiveBundle X F)
    (hcs : V.ι ≫ σ = τ)
    (h : V.toScheme ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    (hgh : τ ≫ (bundlePresentationIso F).inv = h ≫ (symGradedBundle F).chart V hV) :
    (Scheme.Modules.pullback V.ι).obj
        ((Scheme.Modules.pullback σ).obj (tautologicalDatumTwist F)) ≅
      (Scheme.Modules.pullback h).obj
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
          ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
          1) :=
  (Scheme.Modules.pullbackComp V.ι σ).app _ ≪≫
    (Scheme.Modules.pullbackCongr hcs).app _ ≪≫
    chartFactorisationTwistIso V hV τ h hgh

/-- The isomorphism `restrictChartFactorisationTwistIso` with values in the pullback along the
factorization of `h` through the basic open of `m₀`. -/
public def restrictChartFactorisationPullbackTwistIso (V : X.Opens) (hV : IsAffineOpen V)
    (σ : X ⟶ projectiveBundle X F) (τ : V.toScheme ⟶ projectiveBundle X F)
    (hcs : V.ι ≫ σ = τ)
    (h : V.toScheme ⟶ AlgebraicGeometry.Proj
      ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V))
    (hgh : τ ≫ (bundlePresentationIso F).inv = h ≫ (symGradedBundle F).chart V hV)
    {m₀ : Γ(F, V)}
    (hg : h ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V)
        (localDegreeOne V m₀).1 = ⊤) :
    (Scheme.Modules.pullback V.ι).obj
        ((Scheme.Modules.pullback σ).obj (tautologicalDatumTwist F)) ≅
      pullbackTwist _ (chartFactor _ (localDegreeOne V m₀).2 h hg) 1 :=
  (Scheme.Modules.pullbackComp V.ι σ).app _ ≪≫
    (Scheme.Modules.pullbackCongr hcs).app _ ≪≫
    chartFactorisationPullbackTwistIso V hV τ h hgh hg

/-- The isomorphism `restrictChartFactorisationPullbackTwistIso` for the section `globalSection q`
and an affine open on which `L` is trivial. -/
public def globalSectionPullbackTwistIsoOnCover (q : F ⟶ L) [Epi q] (V : TrivAffineOpens L)
    (e : L.over V.1.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over V.1.1))
    (hq : Function.Surjective (q.val.app (op V.1.1))) {m₀ : Γ(F, V.1.1)}
    (hg : localChartMap V.1.1 q e hq ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen
        ((schemeSheafGradedAlgebra F (isQuasicoherentPieces_of_isQuasicoherent F)).grading V.1.1)
        (localDegreeOne V.1.1 m₀).1 = ⊤) :
    (Scheme.Modules.pullback V.1.1.ι).obj
        ((Scheme.Modules.pullback (globalSection q)).obj (tautologicalDatumTwist F)) ≅
      pullbackTwist _
        (chartFactor _ (localDegreeOne V.1.1 m₀).2 (localChartMap V.1.1 q e hq) hg) 1 :=
  restrictChartFactorisationPullbackTwistIso V.1.1 V.1.2 (globalSection q)
    (localSection V.1.1 q e V.1.2 hq) (ι_comp_globalSection_eq_localSection q V e hq)
    (localChartMap V.1.1 q e hq)
    (localSection_comp_bundlePresentationIso_inv V.1.1 q e V.1.2 hq) hg

end CoverTwist

/-! ### The tautological quotient map on sections -/

section OnSections

open Opposite
open DCAG.SymGraded

/-- If `σ` is a section of `p`, then `W` is the inverse image under `σ` of its inverse image under
`p`. -/
public theorem preimage_preimage_of_comp_eq_id {S P : Scheme.{u}} (p : P ⟶ S) (σ : S ⟶ P)
    (hσ : σ ≫ p = 𝟙 S) (W : S.Opens) : σ ⁻¹ᵁ (p ⁻¹ᵁ W) = W :=
  congrArg (fun k : S ⟶ S ↦ k ⁻¹ᵁ W) hσ

/-- The isomorphism of a module with its pullback along the identity maps a section to its pullback.
-/
public theorem pullbackSection_pullbackId_inv {S : Scheme.{u}} (M : S.Modules) (W : S.Opens)
    (m : Γ(M, W)) :
    ((Scheme.Modules.pullbackId S).inv.app M).val.app (op W) m
      = Scheme.Modules.pullbackSection (𝟙 S) M W W le_rfl m := by
  have hop : (homOfLE (le_rfl : W ≤ (𝟙 S) ⁻¹ᵁ W)).op = 𝟙 (op W) := Subsingleton.elim _ _
  have hsec : Scheme.Modules.pullbackSection (𝟙 S) M W W le_rfl m
      = ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 S)).unit.app M).val.app (op W) m := by
    refine Eq.trans (congrArg (fun k ↦ ((Scheme.Modules.pullback (𝟙 S)).obj M).val.map k
        (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 S)).unit.app M).val.app (op W) m))
      hop) ?_
    exact PresheafOfModules.map_id_apply _ _ _
  have hunit : ((Scheme.Modules.pullbackId S).hom.app M).val.app (op W)
      (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 S)).unit.app M).val.app (op W) m)
        = m := by
    have h := CategoryTheory.unit_conjugateEquiv CategoryTheory.Adjunction.id
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 S))
      (Scheme.Modules.pullbackId S).hom M
    rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
    exact (congrArg (fun t ↦ t.val.app (op W) m) h).symm
  refine Eq.trans (congrArg (fun z ↦ ((Scheme.Modules.pullbackId S).inv.app M).val.app (op W) z)
    ((congrArg (fun z ↦ ((Scheme.Modules.pullbackId S).hom.app M).val.app (op W) z)
      hsec).trans hunit).symm) ?_
  exact congrArg (fun k : (Scheme.Modules.pullback (𝟙 S)).obj M ⟶
        (Scheme.Modules.pullback (𝟙 S)).obj M ↦
      k.val.app (op W) (Scheme.Modules.pullbackSection (𝟙 S) M W W le_rfl m))
    ((Scheme.Modules.pullbackId S).hom_inv_id_app M)

/-- The isomorphism of the pullback along `f ≫ g` with the iterated pullback maps the pullback of a
section to its iterated pullback. -/
public theorem pullbackComp_inv_pullbackSection {Y Z W : Scheme.{u}} (f : Y ⟶ Z) (g : Z ⟶ W)
    (M : W.Modules) (U : W.Opens) (T : Z.Opens) (V : Y.Opens) (hg : T ≤ g ⁻¹ᵁ U)
    (hf : V ≤ f ⁻¹ᵁ T) (h : V ≤ (f ≫ g) ⁻¹ᵁ U) (a : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).val.app (op V)
        (Scheme.Modules.pullbackSection (f ≫ g) M U V h a)
      = Scheme.Modules.pullbackSection f ((Scheme.Modules.pullback g).obj M) T V hf
          (Scheme.Modules.pullbackSection g M U T hg a) :=
  (congrArg
      (fun z : Γ((Scheme.Modules.pullback (f ≫ g)).obj M, V) ↦
        ((Scheme.Modules.pullbackComp f g).inv.app M).val.app (op V) z)
      (Scheme.Modules.pullbackSection_comp f g M U T V hg hf h a)).symm.trans
    (congrArg
      (fun φ : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ⟶
          (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M) ↦
        φ.val.app (op V)
          (Scheme.Modules.pullbackSection f ((Scheme.Modules.pullback g).obj M) T V hf
            (Scheme.Modules.pullbackSection g M U T hg a)))
      ((Scheme.Modules.pullbackComp f g).hom_inv_id_app M))

/-- Let `g ≫ p = q` and `t : p^*M ⟶ N`. The morphism `q^*M ≅ g^*p^*M ⟶ g^*N` maps the pullback of a
section `m` to the pullback along `g` of the image under `t` of the pullback of `m` along `p`. -/
public theorem pullbackSection_pullbackCongrComp_inv_map {S T P : Scheme.{u}} (g : T ⟶ P)
    (p : P ⟶ S) (q : T ⟶ S) (hgp : g ≫ p = q) {M : S.Modules} {N : P.Modules}
    (t : (Scheme.Modules.pullback p).obj M ⟶ N) (U : S.Opens) (V : T.Opens)
    (hq : V ≤ q ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ (p ⁻¹ᵁ U)) (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackCongr hgp).inv.app M ≫
        (Scheme.Modules.pullbackComp g p).inv.app M ≫
          (Scheme.Modules.pullback g).map t).val.app (op V)
        (Scheme.Modules.pullbackSection q M U V hq m)
      = Scheme.Modules.pullbackSection g N (p ⁻¹ᵁ U) V hg
          (t.val.app (op (p ⁻¹ᵁ U))
            (Scheme.Modules.pullbackSection p M U (p ⁻¹ᵁ U) le_rfl m)) := by
  have hcongr : ((Scheme.Modules.pullbackCongr hgp).inv.app M).val.app (op V)
      (Scheme.Modules.pullbackSection q M U V hq m)
        = Scheme.Modules.pullbackSection (g ≫ p) M U V hg m := by
    subst hgp
    rfl
  have hcomp := pullbackComp_inv_pullbackSection g p M U (p ⁻¹ᵁ U) V le_rfl hg hg m
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op V) _) ?_
  refine Eq.trans (congrArg (fun z ↦ ((Scheme.Modules.pullbackComp g p).inv.app M ≫
      (Scheme.Modules.pullback g).map t).val.app (op V) z) hcongr) ?_
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op V) _) ?_
  refine Eq.trans (congrArg
    (fun z ↦ ((Scheme.Modules.pullback g).map t).val.app (op V) z) hcomp) ?_
  exact Scheme.Modules.pullbackSection_naturality g t (p ⁻¹ᵁ U) V hg
    (Scheme.Modules.pullbackSection p M U (p ⁻¹ᵁ U) le_rfl m)

/-- Let `σ` be a section of `p` and `t : p^*M ⟶ N`. The morphism `M ≅ σ^*p^*M ⟶ σ^*N` maps a section
`m` to the pullback along `σ` of the image under `t` of the pullback of `m` along `p`. -/
public theorem pullbackSection_sectionComparisons_map {S P : Scheme.{u}} (p : P ⟶ S) (σ : S ⟶ P)
    (hσ : σ ≫ p = 𝟙 S) {M : S.Modules} {N : P.Modules}
    (t : (Scheme.Modules.pullback p).obj M ⟶ N) (W : S.Opens) (hW : W ≤ σ ⁻¹ᵁ (p ⁻¹ᵁ W))
    (m : Γ(M, W)) :
    ((Scheme.Modules.pullbackId S).inv.app M ≫
        (Scheme.Modules.pullbackCongr hσ).inv.app M ≫
          (Scheme.Modules.pullbackComp σ p).inv.app M ≫
            (Scheme.Modules.pullback σ).map t).val.app (op W) m
      = Scheme.Modules.pullbackSection σ N (p ⁻¹ᵁ W) W hW
          (t.val.app (op (p ⁻¹ᵁ W))
            (Scheme.Modules.pullbackSection p M W (p ⁻¹ᵁ W) le_rfl m)) := by
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op W) m) ?_
  refine Eq.trans (congrArg (fun z ↦ ((Scheme.Modules.pullbackCongr hσ).inv.app M ≫
      (Scheme.Modules.pullbackComp σ p).inv.app M ≫
        (Scheme.Modules.pullback σ).map t).val.app (op W) z)
    (pullbackSection_pullbackId_inv M W m)) ?_
  exact pullbackSection_pullbackCongrComp_inv_map σ p (𝟙 S) hσ t W W le_rfl hW m

/-- Let `c ≫ σ = τ`. The isomorphism `c^*σ^*M ≅ τ^*M` maps the iterated pullback of a section to its
pullback along `τ`. -/
public theorem pullbackSection_compCongr_map {S P T : Scheme.{u}} (c : T ⟶ S) (σ : S ⟶ P)
    (τ : T ⟶ P) (hcs : c ≫ σ = τ) (M : P.Modules) (U : P.Opens) (W : S.Opens) (V : T.Opens)
    (hW : W ≤ σ ⁻¹ᵁ U) (hV : V ≤ c ⁻¹ᵁ W) (hτ : V ≤ τ ⁻¹ᵁ U) (a : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp c σ).hom.app M ≫
          (Scheme.Modules.pullbackCongr hcs).hom.app M).val.app (op V)
        (Scheme.Modules.pullbackSection c ((Scheme.Modules.pullback σ).obj M) W V hV
          (Scheme.Modules.pullbackSection σ M U W hW a))
      = Scheme.Modules.pullbackSection τ M U V hτ a := by
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op V) _) ?_
  refine Eq.trans (congrArg
    (fun z ↦ ((Scheme.Modules.pullbackCongr hcs).hom.app M).val.app (op V) z)
    (Scheme.Modules.pullbackSection_comp c σ M U W V hW hV
      (hV.trans (c.preimage_mono hW)) a)) ?_
  exact Scheme.Modules.pullbackSection_congr hcs M U V (hV.trans (c.preimage_mono hW)) hτ a

/-- The pullback of a global section to an open is the restriction of its pullback. -/
public theorem pullbackSection_top_eq_resT {Y Z : Scheme.{u}} (f : Y ⟶ Z) (M : Z.Modules)
    (U : Y.Opens) (hU : U ≤ f ⁻¹ᵁ (⊤ : Z.Opens)) (ht : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ (⊤ : Z.Opens))
    (a : Γ(M, (⊤ : Z.Opens))) :
    Scheme.Modules.pullbackSection f M ⊤ U hU a =
      DCAG.ProjectiveFromSections.resT U
        (Scheme.Modules.pullbackSection f M ⊤ ⊤ ht a) :=
  (DCAG.Chow.GenuineChern.map_map_homOfLE ((Scheme.Modules.pullback f).obj M)
    (le_top : U ≤ ⊤) ht _).symm

/-- The section `pullbackDegreeSection 𝒜 φ f` is the pullback of the section of the twisting sheaf
given by `f`. -/
public theorem pullbackDegreeSection_eq_pullbackSection {Y : Scheme.{u}} {ι' : Type u}
    {A : Type u} [CommRing A] [SetLike ι' A] [AddSubgroupClass ι' A] (𝒜 : ℕ → ι')
    [GradedRing 𝒜] {d : ℕ} (φ : Y ⟶ (AlgebraicGeometry.Proj.degreeOpen 𝒜 d).toScheme)
    (f : 𝒜 d) (ht : (⊤ : Y.Opens) ≤
      DCAG.AlgebraicGeometry.MorphismsIntoProj.toProj 𝒜 φ ⁻¹ᵁ
        (⊤ : (AlgebraicGeometry.Proj 𝒜).Opens)) :
    DCAG.AlgebraicGeometry.ProjChartAlphaInstance.pullbackDegreeSection 𝒜 φ f =
      Scheme.Modules.pullbackSection
        (DCAG.AlgebraicGeometry.MorphismsIntoProj.toProj 𝒜 φ)
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf 𝒜 (d : ℤ)) ⊤ ⊤ ht
        (AlgebraicGeometry.ProjectiveSpectrum.Proj.degreeSection 𝒜 d f) :=
  rfl

/-- The quotient map given by a section `σ` maps a section `m` of `F` to the pullback along `σ` of
the image under the universal quotient map of the pullback of `m` to `𝐏(F)`. -/
public theorem TautologicalDatum.pullbackQuotientMap_val_app (D : TautologicalDatum X F)
    (σ : X ⟶ projectiveBundle X F) (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
    (W : X.Opens) (hW : W ≤ σ ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ W)) (m : Γ(F, W)) :
    (D.pullbackQuotientMap σ hσ).val.app (op W) m =
      Scheme.Modules.pullbackSection σ D.twist (projectiveBundleToBase X F ⁻¹ᵁ W) W hW
        (D.univ.val.app (op (projectiveBundleToBase X F ⁻¹ᵁ W))
          (Scheme.Modules.pullbackSection (projectiveBundleToBase X F) F W
            (projectiveBundleToBase X F ⁻¹ᵁ W) le_rfl m)) :=
  pullbackSection_sectionComparisons_map (projectiveBundleToBase X F) σ hσ D.univ W hW m

/-- The two presentations of the projective bundle have the same inverse images of an open of `X`.
-/
public theorem preimage_bundlePresentationIso_inv_preimage_toBase (W : X.Opens) :
    (bundlePresentationIso F).inv ⁻¹ᵁ ((symGradedBundle F).toBase ⁻¹ᵁ W)
      = projectiveBundleToBase X F ⁻¹ᵁ W :=
  congrArg (fun k : projectiveBundle X F ⟶ X ↦ k ⁻¹ᵁ W)
    (bundlePresentationIso_inv_comp_toBase F)

/-- The universal quotient map of `tautologicalDatum F` on the pullback of a section of `F`, in
terms of `tautologicalMap`. -/
public theorem tautologicalDatumUniv_val_app (W : X.Opens)
    (hb : projectiveBundleToBase X F ⁻¹ᵁ W ≤
      (bundlePresentationIso F).inv ⁻¹ᵁ ((symGradedBundle F).toBase ⁻¹ᵁ W)) (m : Γ(F, W)) :
    (tautologicalDatumUniv F).val.app (op (projectiveBundleToBase X F ⁻¹ᵁ W))
        (Scheme.Modules.pullbackSection (projectiveBundleToBase X F) F W
          (projectiveBundleToBase X F ⁻¹ᵁ W) le_rfl m)
      = Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
          (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
            (isQuasicoherentPieces_of_isQuasicoherent F))
          ((symGradedBundle F).toBase ⁻¹ᵁ W) (projectiveBundleToBase X F ⁻¹ᵁ W) hb
          ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
              (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
            (op ((symGradedBundle F).toBase ⁻¹ᵁ W))
            (Scheme.Modules.pullbackSection (symGradedBundle F).toBase F W
              ((symGradedBundle F).toBase ⁻¹ᵁ W) le_rfl m)) :=
  pullbackSection_pullbackCongrComp_inv_map (bundlePresentationIso F).inv
    (symGradedBundle F).toBase (projectiveBundleToBase X F)
    (bundlePresentationIso_inv_comp_toBase F)
    (DCAG.ProjectiveBundleSplitting.tautologicalMap F
      (isQuasicoherentPieces_of_isQuasicoherent F))
    W (projectiveBundleToBase X F ⁻¹ᵁ W) le_rfl hb m

/-- The quotient map given by a section `σ` for `tautologicalDatum F`, on a section of `F`, in terms
of `tautologicalMap`. -/
public theorem pullbackQuotientMap_tautologicalDatum_val_app
    (σ : X ⟶ projectiveBundle X F) (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
    (W : X.Opens) (hW : W ≤ σ ⁻¹ᵁ (projectiveBundleToBase X F ⁻¹ᵁ W))
    (hb : projectiveBundleToBase X F ⁻¹ᵁ W ≤
      (bundlePresentationIso F).inv ⁻¹ᵁ ((symGradedBundle F).toBase ⁻¹ᵁ W)) (m : Γ(F, W)) :
    ((tautologicalDatum F).pullbackQuotientMap σ hσ).val.app (op W) m =
      Scheme.Modules.pullbackSection σ (tautologicalDatumTwist F)
        (projectiveBundleToBase X F ⁻¹ᵁ W) W hW
        (Scheme.Modules.pullbackSection (bundlePresentationIso F).inv
          (DCAG.ProjectiveBundleSplitting.tautologicalTwist F
            (isQuasicoherentPieces_of_isQuasicoherent F))
          ((symGradedBundle F).toBase ⁻¹ᵁ W) (projectiveBundleToBase X F ⁻¹ᵁ W) hb
          ((DCAG.ProjectiveBundleSplitting.tautologicalMap F
              (isQuasicoherentPieces_of_isQuasicoherent F)).val.app
            (op ((symGradedBundle F).toBase ⁻¹ᵁ W))
            (Scheme.Modules.pullbackSection (symGradedBundle F).toBase F W
              ((symGradedBundle F).toBase ⁻¹ᵁ W) le_rfl m))) :=
  ((tautologicalDatum F).pullbackQuotientMap_val_app σ hσ W hW m).trans
    (congrArg (fun z ↦ Scheme.Modules.pullbackSection σ (tautologicalDatumTwist F)
        (projectiveBundleToBase X F ⁻¹ᵁ W) W hW z)
      (tautologicalDatumUniv_val_app W hb m))

end OnSections

/-! ### Restriction to an open on which the quotient is trivial -/

section TrivBridge

open Opposite
open DCAG.AlgebraicGeometry.ProjF1Dehomogenization
open DCAG.AlgebraicGeometry.ProjInvertibleLocus
open DCAG.AlgebraicGeometry.RelativeProjDegreeOne (unitSection)

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf

omit [F.IsQuasicoherent]
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- The restriction of `q` to an open `V`, followed by a trivialization of `L`, maps the restriction
of a section `x` to its image under `trivializedQuotientHom V q e`. -/
public theorem pullbackIsoUnitOfOverIsoUnit_hom_pullback_map_unitSection (V : X.Opens)
    (q : F ⟶ L) (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) (x : Γ(F, V)) :
    (pullbackIsoUnitOfOverIsoUnit V L e).hom.val.app (op (V.ι ⁻¹ᵁ V))
        (((Scheme.Modules.pullback V.ι).map q).val.app (op (V.ι ⁻¹ᵁ V))
          (unitSection V.ι F V x))
      = ofPushforwardUnit V.ι ((trivializedQuotientHom V q e).val.app (op V) x) := by
  refine Eq.trans (congrArg
    (fun z ↦ (pullbackIsoUnitOfOverIsoUnit V L e).hom.val.app (op (V.ι ⁻¹ᵁ V)) z)
    (Scheme.Modules.unit_app_val_app_naturality V.ι q V x)) ?_
  refine Eq.trans (SheafOfModules.comp_val_app_apply _ _ (op (V.ι ⁻¹ᵁ V)) _) ?_
  refine Eq.trans (congrArg
    (fun z ↦ (restrictIsoUnitOfOverIsoUnit V L e).hom.val.app (op (V.ι ⁻¹ᵁ V)) z)
    (DCAG.Chow.GenuineChern.restrictFunctorIsoPullback_inv_unitSection V.ι L V
      (q.val.app (op V) x))) ?_
  exact congrArg
    (fun z ↦ (restrictIsoUnitOfOverIsoUnit V L e).hom.val.app (op (V.ι ⁻¹ᵁ V)) z)
    (PresheafOfModules.naturality_apply q.val (homOfLE (V.ι.image_preimage_le V)).op x).symm

omit [F.IsQuasicoherent]
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- The statement of `pullbackIsoUnitOfOverIsoUnit_hom_pullback_map_unitSection` for the composite
morphism. -/
public theorem pullback_map_comp_pullbackIsoUnitOfOverIsoUnit_hom_unitSection (V : X.Opens)
    (q : F ⟶ L) (e : L.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) (x : Γ(F, V)) :
    ((Scheme.Modules.pullback V.ι).map q ≫
          (pullbackIsoUnitOfOverIsoUnit V L e).hom).val.app
        (op (V.ι ⁻¹ᵁ V)) (unitSection V.ι F V x)
      = ofPushforwardUnit V.ι ((trivializedQuotientHom V q e).val.app (op V) x) :=
  (SheafOfModules.comp_val_app_apply _ _ (op (V.ι ⁻¹ᵁ V)) _).trans
    (pullbackIsoUnitOfOverIsoUnit_hom_pullback_map_unitSection V q e x)

end TrivBridge

end DCAG.RelativeProj

end
