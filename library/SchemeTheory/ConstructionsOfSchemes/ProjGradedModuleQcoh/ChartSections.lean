/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjGradedModuleQcoh/ChartSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureSheaf
public import SchemeTheory.ConstructionsOfSchemes.GradedLocalization.ModuleMaps

/-!
# Sections of the associated module sheaf on an affine chart of Proj

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring, `M = ⨁_{i ∈ ℤ} 𝒨 i` a graded `A`-module and `f`
homogeneous of positive degree. For an open `V` of the chart `Spec A₍f₎ ≅ D₊(f)` with image `D₊(g)`,
the sections over `V` of the restriction of `M̃` are `M₍g₎`. This isomorphism is linear over `A₍f₎`
and compatible with restriction.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.imageSectionsIso`: Sections of a restricted module over
  `V` are sections over the image of `V`.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.chartDegreeZeroEquiv`: On a chart open identified with
  a standard open `D₊(g)`, the sections of the associated module sheaf are the degree-zero
  localization `M₍g₎`, linearly over `S₍f₎` acting through the given ring map.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.awayι_appIso_top_inv` and
  `AlgebraicGeometry.ProjectiveSpectrum.Proj.awayι_appIso_inv`: the scalar action of the chart's
  coordinate ring is `AlgebraicGeometry.Proj.awayToSection`, on all of the chart and on a general
  chart open respectively.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.standardOpenEquiv_restrict`: The standard-open
  identification sends sheaf restriction to the degree-zero restriction map.

## References

* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat DirectSum DCAG.GradedLocalization
open AlgebraicGeometry

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local implicit_reducible] PresheafOfModules.presheaf SheafOfModules.toSheaf
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u v w t

section General

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i]

/-- Sections of a restricted module over `V` are sections over the image of `V`. -/
noncomputable def imageSectionsIso (N : Y.Modules) (V : X.Opens) (W : Y.Opens)
    (hW : i ''ᵁ V = W) : Γ(N.restrict i, V) ≅ Γ(N, W) :=
  N.restrictAppIso i V ≪≫ N.presheaf.mapIso (eqToIso hW.symm).op

/-- The identification of restricted sections with sections over the image is semilinear for
the scalar action pulled back along the open immersion. -/
lemma imageSectionsIso_smul (N : Y.Modules) (V : X.Opens) (W : Y.Opens)
    (hW : i ''ᵁ V = W) (s : Γ(X, V)) (x : Γ(N.restrict i, V)) :
    (imageSectionsIso i N V W hW).hom (s • x) =
      (Y.presheaf.map (eqToHom hW.symm).op ((i.appIso V).inv s)) •
        (imageSectionsIso i N V W hW).hom x := by
  simp only [imageSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
    ConcreteCategory.comp_apply, Scheme.Modules.smul_restrictAppIso_hom_apply, N.map_smul]

/-- The identification of restricted sections with sections over the image commutes with
restriction to a smaller open. -/
lemma imageSectionsIso_naturality (N : Y.Modules) (V₁ V₂ : X.Opens) (W₁ W₂ : Y.Opens)
    (h₁ : i ''ᵁ V₁ = W₁) (h₂ : i ''ᵁ V₂ = W₂) (hV : V₂ ≤ V₁) (hW : W₂ ≤ W₁) :
    (N.restrict i).presheaf.map (homOfLE hV).op ≫
        (imageSectionsIso i N V₂ W₂ h₂).hom =
      (imageSectionsIso i N V₁ W₁ h₁).hom ≫ N.presheaf.map (homOfLE hW).op := by
  simp only [imageSectionsIso, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom,
    Category.assoc, Scheme.Modules.map_restrictAppIso_hom_assoc,
    ← Functor.map_comp]
  congr 2

end General

section Chart

variable {S : Type u} {σ : Type w}
  [CommRing S] [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- On the whole chart `Spec S₍f₎`, the comparison of sections along the chart immersion is
`AlgebraicGeometry.Proj.awayToSection`. -/
lemma awayι_appIso_top_inv {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 f))).inv ≫
      ((AlgebraicGeometry.Proj.awayι 𝒜 f hf hd).appIso ⊤).inv ≫
      (AlgebraicGeometry.Proj 𝒜).presheaf.map (eqToHom (show
        AlgebraicGeometry.Proj.basicOpen 𝒜 f =
          (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ''ᵁ ⊤ by
        rw [Scheme.Hom.image_top_eq_opensRange, AlgebraicGeometry.Proj.opensRange_awayι])).op =
      AlgebraicGeometry.Proj.awayToSection 𝒜 f := by
  let i := AlgebraicGeometry.Proj.awayι 𝒜 f hf hd
  let e := AlgebraicGeometry.Proj.basicOpenIsoSpec 𝒜 f hf hd
  let U := AlgebraicGeometry.Proj.basicOpen 𝒜 f
  have hi : ⊤ ≤ i ⁻¹ᵁ U := by
    rw [show U = i.opensRange from (AlgebraicGeometry.Proj.opensRange_awayι 𝒜 f hf hd).symm,
      Scheme.Hom.preimage_opensRange]
  have hU : ⊤ ≤ U.ι ⁻¹ᵁ U := by simp
  have he : e.hom.appTop = (Scheme.ΓSpecIso _).hom ≫ AlgebraicGeometry.Proj.awayToSection 𝒜 f ≫
      U.topIso.inv := AlgebraicGeometry.Proj.basicOpenToSpec_app_top 𝒜 f
  have h : AlgebraicGeometry.Proj.awayToSection 𝒜 f ≫ i.appLE U ⊤ hi =
      (Scheme.ΓSpecIso _).inv := by
    have hcomp : U.topIso.inv ≫ e.inv.appTop = i.appLE U ⊤ hi := by
      have := Scheme.Hom.appLE_comp_appLE e.inv U.ι U ⊤ ⊤ hU le_top
      rwa [Scheme.Opens.ι_appLE] at this
    rw [← hcomp, ← cancel_epi (Scheme.ΓSpecIso _).hom, Iso.hom_inv_id]
    simp only [← Category.assoc] at he ⊢
    rw [← he, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rw [← h, Category.assoc, Scheme.Hom.appLE_appIso_inv_assoc, ← Functor.map_comp]
  exact (congrArg _ ((AlgebraicGeometry.Proj 𝒜).presheaf.map_id _)).trans (Category.comp_id _)

/-- On a chart open `V` with image `W`, the scalar action of the chart's coordinate ring is
the restriction of `awayToSection`. -/
lemma awayι_appIso_inv {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (V : (Spec (.of (HomogeneousLocalization.Away 𝒜 f))).Opens)
    (W : (AlgebraicGeometry.Proj 𝒜).Opens)
    (hW : (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ''ᵁ V = W)
    (hWU : W ≤ AlgebraicGeometry.Proj.basicOpen 𝒜 f) :
    (Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 f))).inv ≫
      (Spec (.of (HomogeneousLocalization.Away 𝒜 f))).presheaf.map V.leTop.op ≫
      ((AlgebraicGeometry.Proj.awayι 𝒜 f hf hd).appIso V).inv ≫
      (AlgebraicGeometry.Proj 𝒜).presheaf.map (eqToHom hW.symm).op =
      AlgebraicGeometry.Proj.awayToSection 𝒜 f ≫
        (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE hWU).op := by
  rw [Scheme.Hom.appIso_inv_naturality_assoc, ← awayι_appIso_top_inv 𝒜 hf hd]
  simp only [Category.assoc, ← Functor.map_comp]
  congr 2

end Chart

section Module

variable {S M : Type u} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒜 𝒨]

/-- On a chart open identified with a standard open `D₊(g)`, the sections of the associated
module sheaf are the degree-zero localization `M₍g₎`, linearly over `S₍f₎` acting through the
given ring map. -/
noncomputable def chartDegreeZeroEquiv
    {f g : S} {d e : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) (hg : g ∈ 𝒜 e) (he : 0 < e)
    (hfg : AlgebraicGeometry.Proj.basicOpen 𝒜 g ≤ AlgebraicGeometry.Proj.basicOpen 𝒜 f)
    (V : (Spec (.of (HomogeneousLocalization.Away 𝒜 f))).Opens)
    (hV : (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ''ᵁ V =
      AlgebraicGeometry.Proj.basicOpen 𝒜 g)
    (α : HomogeneousLocalization.Away 𝒜 f →+* HomogeneousLocalization.Away 𝒜 g)
    (hα : CommRingCat.ofHom α ≫ AlgebraicGeometry.Proj.awayToSection 𝒜 g =
      AlgebraicGeometry.Proj.awayToSection 𝒜 f ≫
        (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE hfg).op) :
    letI := Module.compHom (GradedModuleDegreeZeroLocalization 𝒜 𝒨 g) α
    ((modulesSpecToSheaf.obj ((show (AlgebraicGeometry.Proj 𝒜).Modules from
      associatedModuleSheaf 𝒜 𝒨).restrict
      (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd))).obj.obj (.op V))
      ≃ₗ[HomogeneousLocalization.Away 𝒜 f] GradedModuleDegreeZeroLocalization 𝒜 𝒨 g := by
  letI := Module.compHom (GradedModuleDegreeZeroLocalization 𝒜 𝒨 g) α
  let N : (AlgebraicGeometry.Proj 𝒜).Modules := associatedModuleSheaf 𝒜 𝒨
  let i := AlgebraicGeometry.Proj.awayι 𝒜 f hf hd
  let E := associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hg he
  let I := imageSectionsIso i N V (AlgebraicGeometry.Proj.basicOpen 𝒜 g) hV
  let A := (AddEquiv.ofBijective I.hom.hom (ConcreteCategory.bijective_of_isIso I.hom)).trans
    E.toAddEquiv
  refine { A with map_smul' := ?_ }
  intro r x
  change E (I.hom (r • x)) = α r • E (I.hom x)
  change E (I.hom (((Spec (.of (HomogeneousLocalization.Away 𝒜 f))).presheaf.map
    V.leTop.op ((Scheme.ΓSpecIso _).inv r)) • (show Γ(N.restrict i, V) from x))) = _
  rw [imageSectionsIso_smul]
  have hscalar := congrArg (fun φ ↦ φ.hom r) (awayι_appIso_inv 𝒜 hf hd V _ hV hfg)
  change (AlgebraicGeometry.Proj 𝒜).presheaf.map _
      ((i.appIso V).inv ((Spec _).presheaf.map _ ((Scheme.ΓSpecIso _).inv r))) =
      (AlgebraicGeometry.Proj 𝒜).presheaf.map _
        (AlgebraicGeometry.Proj.awayToSection 𝒜 f r) at hscalar
  rw [hscalar]
  have hscalar' := congrArg (fun φ ↦ φ.hom r) hα
  change AlgebraicGeometry.Proj.awayToSection 𝒜 g (α r) =
    (AlgebraicGeometry.Proj 𝒜).presheaf.map _
      (AlgebraicGeometry.Proj.awayToSection 𝒜 f r) at hscalar'
  rw [← hscalar']
  exact E.map_smul (α r) _

/-- The inverse of the standard-open identification is the canonical comparison map. -/
lemma associatedModuleSheafStandardOpenEquiv_symm_apply {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) (a : GradedModuleDegreeZeroLocalization 𝒜 𝒨 f) :
    (associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hf hd).symm a =
      degreeZeroToSection 𝒜 𝒨 f a := by
  have hsymm : (associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hf hd).symm =
      LinearEquiv.ofBijective (degreeZeroToSection 𝒜 𝒨 f)
        ⟨degreeZeroToSection_injective 𝒜 𝒨 hf hd,
          degreeZeroToSection_surjective 𝒜 𝒨 hf hd⟩ := LinearEquiv.symm_symm _
  rw [hsymm]
  exact LinearEquiv.ofBijective_apply (degreeZeroToSection 𝒜 𝒨 f) a

/-- The standard-open identification inverts the canonical comparison map. -/
lemma associatedModuleSheafStandardOpenEquiv_degreeZeroToSection {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) (a : GradedModuleDegreeZeroLocalization 𝒜 𝒨 f) :
    associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hf hd (degreeZeroToSection 𝒜 𝒨 f a) = a := by
  rw [← associatedModuleSheafStandardOpenEquiv_symm_apply 𝒜 𝒨 hf hd,
    LinearEquiv.apply_symm_apply]

/-- The standard-open identification sends sheaf restriction to the degree-zero restriction map. -/
lemma standardOpenEquiv_restrict
    {f g : S} {d e : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) (hg : g ∈ 𝒜 e) (he : 0 < e)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f)
    (x : (associatedModuleSheaf 𝒜 𝒨).val.obj (.op (ProjectiveSpectrum.basicOpen 𝒜 f))) :
    associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hg he
        ((associatedModuleSheaf 𝒜 𝒨).val.map (homOfLE hfg).op x) =
      (ProjectiveSpectrum.moduleRestrictionMaps 𝒜 𝒨 f g
        ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg).degreeZeroMap
        (associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hf hd x) := by
  obtain ⟨a, rfl⟩ := degreeZeroToSection_surjective 𝒜 𝒨 hf hd x
  rw [degreeZeroToSection_restriction 𝒜 𝒨 f g ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg a,
    associatedModuleSheafStandardOpenEquiv_degreeZeroToSection,
    associatedModuleSheafStandardOpenEquiv_degreeZeroToSection]

/-- On an affine chart, the identification of sections with degree-zero localizations sends
restriction from the whole chart to the degree-zero restriction map. -/
lemma chartDegreeZeroEquiv_restrict
    {f g : S} {d e : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) (hg : g ∈ 𝒜 e) (he : 0 < e)
    (hfg : AlgebraicGeometry.Proj.basicOpen 𝒜 g ≤ AlgebraicGeometry.Proj.basicOpen 𝒜 f)
    (V : (Spec (.of (HomogeneousLocalization.Away 𝒜 f))).Opens)
    (hV : (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ''ᵁ V = AlgebraicGeometry.Proj.basicOpen 𝒜 g)
    (htop : (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ''ᵁ ⊤ = AlgebraicGeometry.Proj.basicOpen 𝒜 f)
    (α : HomogeneousLocalization.Away 𝒜 f →+* HomogeneousLocalization.Away 𝒜 g)
    (hα : CommRingCat.ofHom α ≫ AlgebraicGeometry.Proj.awayToSection 𝒜 g =
      AlgebraicGeometry.Proj.awayToSection 𝒜 f ≫
        (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE hfg).op)
    (x : (modulesSpecToSheaf.obj ((show (AlgebraicGeometry.Proj 𝒜).Modules from
      associatedModuleSheaf 𝒜 𝒨).restrict
      (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd))).obj.obj (.op ⊤)) :
    chartDegreeZeroEquiv 𝒜 𝒨 hf hd hg he hfg V hV α hα
        ((modulesSpecToSheaf.obj ((show (AlgebraicGeometry.Proj 𝒜).Modules from
          associatedModuleSheaf 𝒜 𝒨).restrict
          (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd))).obj.map V.leTop.op x) =
      (ProjectiveSpectrum.moduleRestrictionMaps 𝒜 𝒨 f g ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg).degreeZeroMap
        (chartDegreeZeroEquiv 𝒜 𝒨 hf hd hf hd le_rfl ⊤ htop (RingHom.id _) (by simp) x) :=
  (congrArg (associatedModuleSheafStandardOpenEquiv 𝒜 𝒨 hg he)
    (ConcreteCategory.congr_hom (imageSectionsIso_naturality
      (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) (associatedModuleSheaf 𝒜 𝒨) ⊤ V _ _ htop hV le_top
      hfg) x)).trans (standardOpenEquiv_restrict 𝒜 𝒨 hf hd hg he hfg _)

end Module

end AlgebraicGeometry.ProjectiveSpectrum.Proj
