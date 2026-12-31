/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldExtension
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Noetherian
public import SchemeTheory.MorphismsOfSchemes.EtaleOverFieldLocalRings
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.GermwiseCriterion
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Transport

/-!
# Kernels over a field and finite separable extensions

Let `k` be a field, `f_i : Y_i ⟶ Spec k` proper morphisms, and let `E ∈ D^b_coh(Y₁ ×_k Y₂)` and the
kernel `E_R = 𝐑𝓗om(E, p₂^!𝒪_{Y₂})` of the right adjoint of `Φ_E` be relatively perfect over each
`Y_i`.  This is the *adjoint situation* over `Spec k` ([Lan26g, Setup 4.2]).  The étale germs of
`Spec k` are, up to isomorphism, the finite separable extensions of `k`.  So the functor `Φ_E^sg` on
singularity categories is fully faithful, respectively an equivalence, if and only if `Φ_{E_L}^sg`
is for all finite separable extensions `L/k`, and if and only if it is for one of them.

## Main results

* `DCAG.SingularityCategory.exists_localSpace_iso_extensionSpace`: the local ring of an
  étale germ of `Spec k` is a finite separable extension of `k`.
* `DCAG.SingularityCategory.tfae_full_and_faithful_transformSg_extension`,
  `…tfae_isEquivalence_transformSg_extension`: the criteria over finite separable extensions
  (Corollary 6.3).

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Corollary 6.3.
* [Stacks] The Stacks Project, Tag 02GL.

## Tags

singularity category, field extension, étale germ, fully faithful, equivalence
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open AlgebraicSpace DCAG.RelativelyPerfect
open DCAG.BaseChange (properRightAdjointKernel)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {k : Type u} [Field k] (hk : B.Contains (Spec (.of k)))
  (σ : Spec (.of k) ⟶ S)

section Germs

/-- **The étale germs of the spectrum of a field.**  Let `(U, u)` be an étale germ of `Spec k` at
its point.  The local ring `𝒪_{U,u}` is a finite separable extension `L` of `k` (Stacks, Tag 02GL):
the morphism `Spec 𝒪_{U,u} ⟶ Spec k` is isomorphic to `Spec L ⟶ Spec k`. -/
theorem exists_localSpace_iso_extensionSpace {p : Pts (AlgebraicSpace.fieldSpace hS hk σ)}
    (s : EtaleGerm (AlgebraicSpace.fieldSpace hS hk σ) p) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L)
      (_ : Algebra.IsSeparable k L) (e : s.localSpace ≅ extensionSpace hk σ L),
      s.localHom = e.hom ≫ AlgebraicSpace.extensionHom hk σ L := by
  obtain ⟨g, hg⟩ := yoneda.map_surjective s.hom.hom
  have hs : s.hom = representedSpaceMap B S hS g := ObjectProperty.hom_ext _ hg.symm
  let f : (BigFppfOver.toScheme B S hS).obj s.U ⟶ Spec (.of k) :=
    (BigFppfOver.toScheme B S hS).map g
  have : Etale f := (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ g).1
    (hg ▸ presheaf_etale_of_isEtale B S hS s.isEtale_hom)
  obtain ⟨L, _, _, _, _, e, he⟩ := exists_specStalk_iso_of_etale_over_field k f s.point
  have hgσ : f ≫ σ = s.U.hom.hom := congrArg InducedCategory.Hom.hom (Over.w g)
  let a : stalkObject s.U s.point ⟶ extensionObject hk σ L :=
    Over.homMk ⟨e.hom⟩ (InducedCategory.hom_ext ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ σ) he).trans ((Category.assoc _ _ _).trans (congrArg _ hgσ)))))
  have : IsIso ((BigFppfOver.toScheme B S hS).map a) := inferInstanceAs (IsIso e.hom)
  have : IsIso a := isIso_of_reflects_iso a (BigFppfOver.toScheme B S hS)
  have ha : a ≫ extensionObjectHom hk σ L = stalkObjectHom s.U s.point ≫ g :=
    Over.OverMorphism.ext (InducedCategory.hom_ext he)
  refine ⟨L, _, _, inferInstance, inferInstance,
    ObjectProperty.isoMk _ (yoneda.mapIso (asIso a)), ?_⟩
  rw [EtaleGerm.localHom, hs]
  exact ObjectProperty.hom_ext _ ((yoneda.map_comp _ _).symm.trans
    ((congrArg yoneda.map ha).symm.trans (yoneda.map_comp _ _)))

variable (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L]

/-- For a finite separable extension `L` of `k`, the morphism `Spec L ⟶ Spec k` with the point of
`Spec L` is an étale germ of `Spec k` at its point. -/
def extensionGerm (p : Pts (AlgebraicSpace.fieldSpace hS hk σ)) : EtaleGerm
    (AlgebraicSpace.fieldSpace hS hk σ) p where
  U := extensionObject hk σ L
  hom := AlgebraicSpace.extensionHom hk σ L
  isEtale_hom := isEtale_extensionHom hk σ L
  point := (IsLocalRing.closedPoint L : Spec (.of L))
  ptsMap_point := (subsingleton_points_yoneda_fieldSpec B S hS k hk σ).elim _ _

/-- The local scheme of the étale germ of `Spec k` given by a finite separable extension `L` is
`Spec L`. -/
theorem exists_localHom_extensionGerm_eq (p : Pts (AlgebraicSpace.fieldSpace hS hk σ)) :
    ∃ e : (extensionGerm hk σ L p).localSpace ≅ extensionSpace hk σ L,
      (extensionGerm hk σ L p).localHom = e.hom ≫ AlgebraicSpace.extensionHom hk σ L := by
  let s := extensionGerm hk σ L p
  have : IsIso ((BigFppfOver.toScheme B S hS).map (stalkObjectHom s.U s.point)) :=
    show IsIso ((Spec (.of L)).fromSpecStalk (IsLocalRing.closedPoint L)) from
      Spec_stalkClosedPointIso (.of L) ▸ inferInstance
  have : IsIso (stalkObjectHom s.U s.point) :=
    isIso_of_reflects_iso _ (BigFppfOver.toScheme B S hS)
  let i : stalkObject s.U s.point ≅ s.U := asIso (stalkObjectHom s.U s.point)
  exact ⟨ObjectProperty.isoMk _ (yoneda.mapIso i), rfl⟩

end Germs

section Criterion

variable {Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ AlgebraicSpace.fieldSpace hS hk σ)
  (f₂ : Y₂ ⟶ AlgebraicSpace.fieldSpace hS hk σ) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
  (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)

section Kernel

variable {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
  (h₂ : IsRelPerfOverSnd f₁ f₂ K)

/-- For a finite extension `L` of `k`, the morphism `Spec L ⟶ Spec k` is quasi-affine. -/
theorem isQuasiAffineHom_extensionHom (L : Type u) [Field L]
    [Algebra k L] [Module.Finite k L] : AlgebraicSpace.IsQuasiAffineHom
      (AlgebraicSpace.extensionHom (hS := hS) hk σ L) :=
  AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine isNoetherianSpace_fieldSpace.2.1 _
    (inferInstanceAs (Scheme.IsQuasiAffine (Spec (.of L)))) _

/-- The functor `Φ_{K_L}^sg` on singularity categories of the base change `K_L` of a kernel `K` over
`Spec k` to a finite extension `L` of `k`. -/
def extensionTransformSg (L : Type u) [Field L] [Algebra k L]
    [Module.Finite k L] :
    Dsg (pullback f₁ (AlgebraicSpace.extensionHom hk σ L)) ⥤
      Dsg (pullback f₂ (AlgebraicSpace.extensionHom hk σ L)) :=
  fibreTransformSg f₁ f₂ (AlgebraicSpace.extensionHom hk σ L) isNoetherianSpace_fieldSpace
    isNoetherianSpace_fieldSpace (isQuasiAffineHom_extensionHom hk σ L) hf₁ hfl₁ hf₂ hfl₂
    hK h₁ h₂

/-- Let `s` be an étale germ of `Spec k` with `Spec 𝒪_{U,u} ⟶ Spec k` isomorphic to
`Spec L ⟶ Spec k`.  The functors on singularity categories of the base changes of a kernel to
`Spec 𝒪_{U,u}` and to `Spec L` are fully faithful at the same time, and equivalences at the same
time. -/
theorem germTransformSg_iff_extensionTransformSg {p : Pts (AlgebraicSpace.fieldSpace hS hk σ)}
    (s : EtaleGerm (AlgebraicSpace.fieldSpace hS hk σ) p) (L : Type u) [Field L] [Algebra k L]
    [Module.Finite k L]
    (e : s.localSpace ≅ extensionSpace hk σ L)
    (he : s.localHom = e.hom ≫ AlgebraicSpace.extensionHom hk σ L) :
    ((germTransformSg f₁ f₂ isNoetherianSpace_fieldSpace hf₁ hfl₁ hf₂ hfl₂ hK h₁
            h₂ s).Full ∧
          (germTransformSg f₁ f₂ isNoetherianSpace_fieldSpace hf₁ hfl₁ hf₂ hfl₂ hK
            h₁ h₂ s).Faithful ↔
        (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ L).Full ∧
          (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ L).Faithful) ∧
      ((germTransformSg f₁ f₂ isNoetherianSpace_fieldSpace hf₁ hfl₁ hf₂ hfl₂ hK h₁
            h₂ s).IsEquivalence ↔
        (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ L).IsEquivalence) := by
  have hS' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  have hT := s.isNoetherianSpace_localSpace hS'
  have hq := s.isQuasiAffineHom_localHom hS'.2.1
  have hq' : AlgebraicSpace.IsQuasiAffineHom (e.hom ≫ AlgebraicSpace.extensionHom hk σ L) := he ▸ hq
  have a := fibreTransformSg_congr f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ he hT hq hq'
  have b := fibreTransformSg_iso_comp_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ e
    (AlgebraicSpace.extensionHom hk σ L) isNoetherianSpace_fieldSpace hT
    (isQuasiAffineHom_extensionHom hk σ L) hq'
  simp only [germTransformSg_eq]
  exact ⟨a.1.trans b.1, a.2.trans b.2⟩

end Kernel

variable (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (hE₁ : IsRelPerfOverFst f₁ f₂ E.obj) (hE₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂
    isNoetherianSpace_fieldSpace hf₁ hf₂ adjZ E).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂
    isNoetherianSpace_fieldSpace hf₁ hf₂ adjZ E).obj)

include hR₁ hR₂ in
/-- **Corollary 6.3** (`cor:criteria`), full faithfulness: in the adjoint situation over
`S' = Spec k`, for a field `k`, the following are equivalent: (1) `Φ_E^sg` is fully faithful; (2)
`Φ_{E_L}^sg` is fully faithful for all finite separable field extensions `L/k`; (3) `Φ_{E_L}^sg` is
fully faithful for some finite separable field extension `L/k`.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair} with
$S=\operatorname{Spec}(k)$ for a field $k$. The following are equivalent: (1)
$\Phi_E^{\operatorname{sg}}$ is fully faithful (resp.\ an equivalence) (2)
$\Phi_{E_L}^{\operatorname{sg}}$ is fully faithful (resp.\ an equivalence) for all finite separable
field extensions $L/k$ (3) $\Phi_{E_L}^{\operatorname{sg}}$ is fully faithful (resp.\ an
equivalence) for some finite separable field extension $L/k$."  The fields `L` are in the universe
of `k`, and `adjZ` is a choice of the coherator.  Corollary 1.7 (`introcor:criteria`) of the
introduction is the same statement. -/
@[paper Lan26g "cor:criteria" "(fully faithful)",
  paper Lan26g "introcor:criteria" "(fully faithful)"]
theorem tfae_full_and_faithful_transformSg_extension :
    [(transformSg f₁ f₂ isNoetherianSpace_fieldSpace hf₁ hf₂ hE hE₁ hE₂).Full ∧
        (transformSg f₁ f₂ isNoetherianSpace_fieldSpace hf₁ hf₂ hE hE₁
          hE₂).Faithful,
      ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L],
        (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ L).Full ∧
          (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ L).Faithful,
      ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L)
        (_ : Algebra.IsSeparable k L),
        (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ L).Full ∧
          (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ L).Faithful].TFAE := by
  have hS' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  have hqe := isQuasiExcellentSpace_fieldSpace (hS := hS) hk σ
  have hp := subsingleton_points_yoneda_fieldSpec B S hS k hk σ
  have h62 := (tfae_full_and_faithful_transformSg_of_isQuasiExcellentSpace f₁ f₂ hS' hf₁ hfl₁ hf₂
    hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ hqe).out 1 2
  have h56 := forall_germ_full_and_faithful_iff_mem_fullyFaithfulLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E
    hE hE₁ hE₂ adjZ hR₁ hR₂ hqe
  -- "for every étale germ" is "for every finite separable extension"
  have key (p : Pts (AlgebraicSpace.fieldSpace hS hk σ)) (L : Type u) [Field L] [Algebra k L]
    [Module.Finite k L]
      [Algebra.IsSeparable k L] :
      (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ (extensionGerm hk σ L p)).Full ∧
          (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂
            (extensionGerm hk σ L p)).Faithful ↔
        (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ L).Full ∧
          (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ L).Faithful :=
    have ⟨e, he⟩ := exists_localHom_extensionGerm_eq hk σ L p
    (germTransformSg_iff_extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ _ L e he).1
  let p₀ : Pts (AlgebraicSpace.fieldSpace hS hk σ) :=
    (pointsEquivScheme B S hS _).symm (IsLocalRing.closedPoint k : Spec (.of k))
  tfae_have 1 → 2 := fun h L _ _ _ _ ↦ (key p₀ L).1 ((h56 p₀).2 (h62.1 h p₀) _)
  tfae_have 2 → 1 := fun h ↦ h62.2 fun p ↦ (h56 p).1 fun s ↦ by
    obtain ⟨L, _, _, _, _, e, he⟩ := exists_localSpace_iso_extensionSpace hk σ s
    exact (germTransformSg_iff_extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s L e
      he).1.2 (h L)
  tfae_have 2 → 3 := fun h ↦ ⟨k, _, _, inferInstance, inferInstance, h k⟩
  tfae_have 3 → 1 := fun ⟨L, _, _, _, _, h⟩ ↦
    h62.2 fun p ↦ (mem_fullyFaithfulLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).2
      ⟨extensionGerm hk σ L p, (key p L).2 h⟩
  tfae_finish

include hR₁ hR₂ in
/-- **Corollary 6.3** (`cor:criteria`), equivalences: in the adjoint situation over `S' = Spec k`,
for a field `k`, the following are equivalent: (1) `Φ_E^sg` is an equivalence; (2) `Φ_{E_L}^sg` is
an equivalence for all finite separable field extensions `L/k`; (3) `Φ_{E_L}^sg` is an equivalence
for some finite separable field extension `L/k`.  The source statement is quoted at
`tfae_full_and_faithful_transformSg_extension`. -/
@[paper Lan26g "cor:criteria" "(equivalence)",
  paper Lan26g "introcor:criteria" "(equivalence)"]
theorem tfae_isEquivalence_transformSg_extension :
    [(transformSg f₁ f₂ isNoetherianSpace_fieldSpace hf₁ hf₂ hE hE₁
        hE₂).IsEquivalence,
      ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L],
        (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ L).IsEquivalence,
      ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L)
        (_ : Algebra.IsSeparable k L),
        (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ L).IsEquivalence
    ].TFAE := by
  have hS' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  have hqe := isQuasiExcellentSpace_fieldSpace (hS := hS) hk σ
  have h62 := (tfae_isEquivalence_transformSg_of_isQuasiExcellentSpace f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E
    hE hE₁ hE₂ adjZ hR₁ hR₂ hqe).out 1 2
  have h56 := forall_germ_isEquivalence_iff_mem_equivalenceLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E hE
    hE₁ hE₂ adjZ hR₁ hR₂ hqe
  have key (p : Pts (AlgebraicSpace.fieldSpace hS hk σ)) (L : Type u) [Field L] [Algebra k L]
    [Module.Finite k L]
      [Algebra.IsSeparable k L] :
      (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂
          (extensionGerm hk σ L p)).IsEquivalence ↔
        (extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ L).IsEquivalence :=
    have ⟨e, he⟩ := exists_localHom_extensionGerm_eq hk σ L p
    (germTransformSg_iff_extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ _ L e he).2
  let p₀ : Pts (AlgebraicSpace.fieldSpace hS hk σ) :=
    (pointsEquivScheme B S hS _).symm (IsLocalRing.closedPoint k : Spec (.of k))
  tfae_have 1 → 2 := fun h L _ _ _ _ ↦ (key p₀ L).1 ((h56 p₀).2 (h62.1 h p₀) _)
  tfae_have 2 → 1 := fun h ↦ h62.2 fun p ↦ (h56 p).1 fun s ↦ by
    obtain ⟨L, _, _, _, _, e, he⟩ := exists_localSpace_iso_extensionSpace hk σ s
    exact (germTransformSg_iff_extensionTransformSg hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s L e
      he).2.2 (h L)
  tfae_have 2 → 3 := fun h ↦ ⟨k, _, _, inferInstance, inferInstance, h k⟩
  tfae_have 3 → 1 := fun ⟨L, _, _, _, _, h⟩ ↦
    h62.2 fun p ↦ (mem_equivalenceLocus_iff f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).2
      ⟨extensionGerm hk σ L p, (key p L).2 h⟩
  tfae_finish

end Criterion

end DCAG.SingularityCategory
