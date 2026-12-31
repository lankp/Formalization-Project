/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjGradedModuleQcoh/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.ChartLocalization
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.ChartSections
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.StructureRestriction
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal

/-!
# Quasi-coherence of the sheaf associated to a graded module

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring and `M = ⨁_{i ∈ ℤ} 𝒨 i` a graded `A`-module in the
same universe. The sheaf `M̃` of degree-zero local homogeneous fractions on `Proj A` is
quasi-coherent: on the affine chart `Spec A₍f₎ ≅ D₊(f)` its sections over a standard open are the
localization of its global sections.

## Main results

* `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheaf_chart_isLocalized`: On the affine
  chart `Spec S₍f₎`, restriction to any standard open exhibits the sections there as the
  localization at the corresponding degree-zero fraction.
* `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheaf_isQuasicoherent`: The sheaf of
  degree-zero local homogeneous fractions of a graded module on its projective spectrum is
  quasi-coherent.

## References

* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat DirectSum DCAG.GradedLocalization
open AlgebraicGeometry

namespace AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

/-- An isomorphism of schemes over an open subscheme identifies the two restrictions. -/
noncomputable def restrictIsoOfIsoOver {X Y : Scheme.{u}} (N : X.Modules)
    (i : Y ⟶ X) [IsOpenImmersion i] (U : X.Opens) (e : (U : Scheme.{u}) ≅ Y)
    (he : e.hom ≫ i = U.ι) : (N.restrict i).restrict e.hom ≅ N.restrict U.ι :=
  ((Scheme.Modules.restrictFunctorComp e.hom i).app N).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr he).app N

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local implicit_reducible] PresheafOfModules.presheaf SheafOfModules.toSheaf
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

universe v w t r

variable {S M : Type u} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ)
  [SetLike.GradedSMul 𝒜 𝒨]

section

variable [Decomposition 𝒨]

/-- The image in `Proj` of the basic open of `a / f ^ n` in the chart. -/
lemma awayι_image_basicOpen_mk {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (n : ℕ) (a : S) (ha : a ∈ 𝒜 (n • d))
    (hg : a * f ∈ 𝒜 (n * d + d)) (he : 0 < n * d + d)
    (hfg : AlgebraicGeometry.Proj.basicOpen 𝒜 (a * f) ≤
      AlgebraicGeometry.Proj.basicOpen 𝒜 f) :
    (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ''ᵁ
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.mk 𝒜 hf n a ha) =
      AlgebraicGeometry.Proj.basicOpen 𝒜 (a * f) := by
  have hV : PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.mk 𝒜 hf n a ha) =
      (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen 𝒜 (a * f) := by
    rw [AlgebraicGeometry.Proj.awayι_preimage_basicOpen 𝒜 hf hd hg he,
      ProjectiveSpectrum.isLocalizationElem_eq_pow 𝒜 hf n a ha hg,
      PrimeSpectrum.basicOpen_pow _ d hd]
  calc
    _ = (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ''ᵁ
        (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ⁻¹ᵁ
          AlgebraicGeometry.Proj.basicOpen 𝒜 (a * f) := by rw [hV]
    _ = (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd).opensRange ⊓
          AlgebraicGeometry.Proj.basicOpen 𝒜 (a * f) :=
          Scheme.Hom.image_preimage_eq_opensRange_inf _ _
    _ = AlgebraicGeometry.Proj.basicOpen 𝒜 (a * f) := by
          rw [AlgebraicGeometry.Proj.opensRange_awayι]
          exact inf_eq_right.mpr hfg

/-- On the affine chart `Spec S₍f₎`, restriction to the standard open of `a / f ^ n` exhibits
the sections there as the localization at `a / f ^ n`. -/
lemma associatedModuleSheaf_chart_isLocalized_mk {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) (n : ℕ) (a : S) (ha : a ∈ 𝒜 (n • d)) :
    IsLocalizedModule.Away (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)
      ((modulesSpecToSheaf.obj ((show (AlgebraicGeometry.Proj 𝒜).Modules from
        associatedModuleSheaf 𝒜 𝒨).restrict
        (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd))).obj.map
        (PrimeSpectrum.basicOpen
          (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)).leTop.op).hom := by
  have hg : a * f ∈ 𝒜 (n * d + d) := by
    simpa [smul_eq_mul] using SetLike.mul_mem_graded ha hf
  have he : 0 < n * d + d := Nat.lt_of_lt_of_le hd (Nat.le_add_left d _)
  have hfg : AlgebraicGeometry.Proj.basicOpen 𝒜 (a * f) ≤
      AlgebraicGeometry.Proj.basicOpen 𝒜 f :=
    AlgebraicGeometry.Proj.basicOpen_mono 𝒜 f (a * f) ⟨a, mul_comm a f⟩
  have himage := awayι_image_basicOpen_mk 𝒜 hf hd n a ha hg he hfg
  let φ₀ := ProjectiveSpectrum.degreeZeroRingMap 𝒜 f (a * f)
    ⟨d, hd, hf⟩ ⟨n * d + d, he, hg⟩ hfg
  let : Algebra (HomogeneousLocalization.Away 𝒜 f)
      (HomogeneousLocalization.Away 𝒜 (a * f)) := φ₀.toRingHom.toAlgebra
  let := Module.compHom (R := HomogeneousLocalization.Away 𝒜 (a * f))
    (GradedModuleDegreeZeroLocalization 𝒜 𝒨 (a * f)) φ₀.toRingHom
  let maps := ProjectiveSpectrum.moduleRestrictionMaps 𝒜 𝒨 f (a * f)
    ⟨d, hd, hf⟩ ⟨n * d + d, he, hg⟩ hfg
  have hloc : IsLocalizedModule.Away (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)
      maps.degreeZeroMap :=
    ProjectiveSpectrum.isLocalizedModule_degreeZeroMap_of_pow 𝒜 𝒨 f (a * f) d (n * d + d)
      hd he hf hg hfg _ (ProjectiveSpectrum.isLocalizationElem_eq_pow 𝒜 hf n a ha hg)
  have htop : (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd) ''ᵁ ⊤ =
      AlgebraicGeometry.Proj.basicOpen 𝒜 f := by
    rw [Scheme.Hom.image_top_eq_opensRange, AlgebraicGeometry.Proj.opensRange_awayι]
  let Etop := chartDegreeZeroEquiv 𝒜 𝒨 hf hd hf hd le_rfl ⊤ htop (RingHom.id _) (by simp)
  let EV := chartDegreeZeroEquiv 𝒜 𝒨 hf hd hg he hfg _ himage φ₀.toRingHom
    (ProjectiveSpectrum.awayToSection_degreeZeroRingMap 𝒜 f (a * f)
      ⟨d, hd, hf⟩ ⟨n * d + d, he, hg⟩ hfg)
  convert (inferInstance : IsLocalizedModule.Away (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)
    (EV.symm.toLinearMap ∘ₗ maps.degreeZeroMap ∘ₗ Etop.toLinearMap)) using 1
  exact LinearMap.ext fun x ↦ EV.eq_symm_apply.2
    (chartDegreeZeroEquiv_restrict 𝒜 𝒨 hf hd hg he hfg _ himage htop _ _ x)

/-- On the affine chart `Spec S₍f₎`, restriction to any standard open exhibits the sections
there as the localization at the corresponding degree-zero fraction. -/
lemma associatedModuleSheaf_chart_isLocalized {f : S} {d : ℕ}
    (hf : f ∈ 𝒜 d) (hd : 0 < d) (q : HomogeneousLocalization.Away 𝒜 f) :
    IsLocalizedModule.Away q
      ((modulesSpecToSheaf.obj ((show (AlgebraicGeometry.Proj 𝒜).Modules from
        associatedModuleSheaf 𝒜 𝒨).restrict
        (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd))).obj.map
        (PrimeSpectrum.basicOpen q).leTop.op).hom := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hf q
  exact associatedModuleSheaf_chart_isLocalized_mk 𝒜 𝒨 hf hd n a ha

/-- The restriction of the associated module sheaf to a standard open of an element of positive
degree is quasi-coherent. -/
lemma isQuasicoherent_restrict_basicOpen {f : S} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    ((show (AlgebraicGeometry.Proj 𝒜).Modules from associatedModuleSheaf 𝒜 𝒨).restrict
      (AlgebraicGeometry.Proj.basicOpen 𝒜 f).ι).IsQuasicoherent := by
  let N : (AlgebraicGeometry.Proj 𝒜).Modules := associatedModuleSheaf 𝒜 𝒨
  have : (N.restrict (AlgebraicGeometry.Proj.awayι 𝒜 f hf hd)).IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ _).2 ((isIso_fromTildeΓ_iff_isLocalizing _).2
      (associatedModuleSheaf_chart_isLocalized 𝒜 𝒨 hf hd))
  have he : (AlgebraicGeometry.Proj.basicOpenIsoSpec 𝒜 f hf hd).hom ≫
      AlgebraicGeometry.Proj.awayι 𝒜 f hf hd = (AlgebraicGeometry.Proj.basicOpen 𝒜 f).ι := by
    simp [AlgebraicGeometry.Proj.awayι]
  exact (SheafOfModules.isQuasicoherent
    (AlgebraicGeometry.Proj.basicOpen 𝒜 f).toScheme.ringCatSheaf).prop_of_iso
      (restrictIsoOfIsoOver N _ _ _ he) inferInstance

/-- The sheaf of degree-zero local homogeneous fractions of a graded module on its projective
spectrum is quasi-coherent. -/
@[stacks 01MB "associated graded-module sheaves are quasi-coherent",
  ega "II 3.2.1" "affine base",
  ega "II 3.2.2" "affine base Y"]
instance associatedModuleSheaf_isQuasicoherent :
    SheafOfModules.IsQuasicoherent.{u, u, u} (associatedModuleSheaf 𝒜 𝒨) := by
  let N : (AlgebraicGeometry.Proj 𝒜).Modules := associatedModuleSheaf 𝒜 𝒨
  refine DCAG.Modules.isQuasicoherent_of_restrict N
    (fun j : Σ n : PNat, 𝒜 n ↦ AlgebraicGeometry.Proj.basicOpen 𝒜 (j.2 : S)) ?_
    fun j ↦ isQuasicoherent_restrict_basicOpen 𝒜 𝒨 j.2.2 j.1.2
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨n, f, hn, hf, hxf, -⟩ :=
    ProjectiveSpectrum.exists_homogeneous_basicOpen_le 𝒜 (U := ⊤) (x := x) trivial
  exact Opens.mem_iSup.2 ⟨⟨⟨n, hn⟩, ⟨f, hf⟩⟩, hxf⟩

end

end AlgebraicGeometry.ProjectiveSpectrum.Proj
