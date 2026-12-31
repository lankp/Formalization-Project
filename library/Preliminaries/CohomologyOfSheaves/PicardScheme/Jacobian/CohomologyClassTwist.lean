/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/Jacobian/CohomologyClassTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatDegreeZeroDirectImage
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormulaInvertible.Basic
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.CohomologyOpenSubfunctor
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.FibreSectionsBaseChange

/-!
# Twisting a Picard class to trivialize its direct image

Let `π : Y ⟶ T` be proper, flat and of finite presentation, and `c` a Picard class of `Y` with
representative `ℳ` such that `Rπ_* ℳ` is an invertible module `𝒩` in degree zero. Let `n = -[𝒩]`.
The representative `ℒ` of `c + π^* n` has `π_* ℒ ≅ 𝒪_T` by the projection formula
([Stacks, Tag 01E8]), and no higher cohomology over every affine open on which `n` is trivial. So
the section of `ℒ` that corresponds to `1` is not zero on any fibre, and `H⁰` of every fibre has
dimension one. This is the first step of the proof of [Stacks, Tag 0B9X].

## Main results

* `AlgebraicGeometry.exists_iso_unit_pushforward_picardRepresentative`: the class `n` exists.
* `AlgebraicGeometry.subsingleton_rightDerived_pullback_ι`: the vanishing over affine opens on which
  `n` is trivial.
* `AlgebraicGeometry.pullbackGlobalSections_fiberι_ne_zero_of_iso`,
  `AlgebraicGeometry.cohomologyOverField_fiber_of_iso`: the section and the cohomology of the
  fibres.

## References

* [Stacks Project, Tag 0B9X](https://stacks.math.columbia.edu/tag/0B9X)
* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {Y T : Scheme.{u}} (π : Y ⟶ T)

/-- If the derived direct image of a module is a finite locally free module of rank one in degree
zero, then its direct image is invertible. -/
theorem exists_pushforward_iso_of_hasDerivedPushforwardRank {M : Y.Modules}
    (h : HasDerivedPushforwardRank π M 0 1) :
    ∃ (N : T.Modules) (_hN : DCAG.SheafOfModules.IsInvertible T.presheaf
      (DCAG.RingedSpace.structureIsSheaf T.toRingedSpace) N),
      Nonempty ((Scheme.Modules.pushforward π).obj M ≅ N) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := h
  exact ⟨N, DCAG.RingedSpace.isInvertible_of_isFiniteLocallyFreeOfRank_one T.toRingedSpace N,
    ⟨pushforwardIsoOfIsoSingle e⟩⟩

/-- An invertible module `𝒩` tensored with the representative of `-[𝒩]` is `𝒪_T`. -/
private theorem nonempty_tensor_picardRepresentative_neg_iso (N : T.Modules)
    (hN : DCAG.SheafOfModules.IsInvertible T.presheaf
      (DCAG.RingedSpace.structureIsSheaf T.toRingedSpace) N) :
    Nonempty (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩).obj N).obj
        (DCAG.Picard.picardRepresentative T.toRingedSpace
          (-DCAG.SheafOfModules.picardClass T.presheaf
            (DCAG.RingedSpace.structureIsSheaf T.toRingedSpace) N hN)).obj ≅
      SheafOfModules.unit T.ringCatSheaf) := by
  set n := -DCAG.SheafOfModules.picardClass T.presheaf
    (DCAG.RingedSpace.structureIsSheaf T.toRingedSpace) N hN
  set N' := (DCAG.Picard.picardRepresentative T.toRingedSpace n).obj
  have hN' : DCAG.SheafOfModules.IsInvertible T.presheaf
      (DCAG.RingedSpace.structureIsSheaf T.toRingedSpace) N' :=
    (DCAG.Picard.picardRepresentative T.toRingedSpace n).property
  have hNN' := DCAG.SheafOfModules.tensorProduct_isInvertible T.presheaf
    (DCAG.RingedSpace.structureIsSheaf T.toRingedSpace) N N'
  refine (DCAG.SheafOfModules.picardClass_eq_zero_iff _ _ _ hNN').1 ?_
  refine (DCAG.SheafOfModules.picardClass_tensorSheaf T.presheaf
    (DCAG.RingedSpace.structureIsSheaf T.toRingedSpace) N N' hN hN' hNN').symm.trans ?_
  change _ + DCAG.SheafOfModules.picardClass _ _ N' hN' = 0
  rw [DCAG.Picard.classOf_picardRepresentative T.toRingedSpace n]
  exact add_neg_cancel _

open DCAG.Picard in
/-- The representative of `c + π^* n` is the tensor product of the representative of `c` and the
inverse image of the representative of `n`. -/
private theorem nonempty_picardRepresentative_add_iso (c : ofScheme Y) (n : ofScheme T) :
    Nonempty ((DCAG.Picard.picardRepresentative Y.toRingedSpace (c + schemePullbackClass π n)).obj ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).obj
          (DCAG.Picard.picardRepresentative Y.toRingedSpace c).obj).obj
        ((DCAG.RingedSpace.pullbackFunctor π.toLRSHom.toShHom).obj
          (DCAG.Picard.picardRepresentative T.toRingedSpace n).obj)) := by
  set M := (DCAG.Picard.picardRepresentative Y.toRingedSpace c).obj
  set N' := (DCAG.Picard.picardRepresentative T.toRingedSpace n).obj
  have hN' := (DCAG.Picard.picardRepresentative T.toRingedSpace n).property
  have hM : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (DCAG.RingedSpace.structureIsSheaf Y.toRingedSpace) M :=
    (DCAG.Picard.picardRepresentative Y.toRingedSpace c).property
  have hpN' : DCAG.SheafOfModules.IsInvertible Y.presheaf
      (DCAG.RingedSpace.structureIsSheaf Y.toRingedSpace)
      ((DCAG.RingedSpace.pullbackFunctor π.toLRSHom.toShHom).obj N') :=
    DCAG.RingedSpace.modulePullback_isInvertible_of π.toLRSHom.toShHom N' hN'
  have hMN' := DCAG.SheafOfModules.tensorProduct_isInvertible Y.presheaf
    (DCAG.RingedSpace.structureIsSheaf Y.toRingedSpace) M
    ((DCAG.RingedSpace.pullbackFunctor π.toLRSHom.toShHom).obj N')
  refine (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ (DCAG.Picard.picardRepresentative
    Y.toRingedSpace (c + schemePullbackClass π n)).property hMN').1 ?_
  refine (classOf_picardRepresentative Y.toRingedSpace _).trans (Eq.trans ?_
    (DCAG.SheafOfModules.picardClass_tensorSheaf Y.presheaf
      (DCAG.RingedSpace.structureIsSheaf Y.toRingedSpace) M _ hM hpN' hMN'))
  rw [← pullbackClass_classOf π.toLRSHom.toShHom N' hN']
  change c + schemePullbackClass π n = _ + pullbackClass π.toLRSHom.toShHom
    (DCAG.SheafOfModules.picardClass _ _ _
      (DCAG.Picard.picardRepresentative T.toRingedSpace n).property)
  rw [classOf_picardRepresentative, classOf_picardRepresentative]

open DCAG.Picard in
/-- If `Rπ_* ℳ` is an invertible module in degree zero for the representative `ℳ` of a class `c`,
then there is a class `n` of `T` such that the direct image of the representative of `c + π^* n` is
`𝒪_T`. -/
theorem exists_iso_unit_pushforward_picardRepresentative (c : ofScheme Y)
    (hc : HasDerivedPushforwardRank π (DCAG.Picard.picardRepresentative _ c).obj 0 1) :
    ∃ n : ofScheme T, Nonempty ((SheafOfModules.unit T.ringCatSheaf : T.Modules) ≅
      (Scheme.Modules.pushforward π).obj
        (DCAG.Picard.picardRepresentative _ (c + schemePullbackClass π n)).obj) := by
  obtain ⟨N, hN, ⟨eπ⟩⟩ := exists_pushforward_iso_of_hasDerivedPushforwardRank π hc
  set n : ofScheme T := -DCAG.SheafOfModules.picardClass T.presheaf
    (DCAG.RingedSpace.structureIsSheaf T.toRingedSpace) N hN
  obtain ⟨i4⟩ := nonempty_tensor_picardRepresentative_neg_iso N hN
  obtain ⟨i1⟩ := nonempty_picardRepresentative_add_iso π c n
  let N' := (DCAG.Picard.picardRepresentative T.toRingedSpace n).obj
  have : DCAG.SheafOfModules.IsInvertible T.toRingedSpace.sheaf.obj
      (DCAG.RingedSpace.structureRingSheaf T.toRingedSpace).property N' :=
    (DCAG.Picard.picardRepresentative T.toRingedSpace n).property
  have i2 := DCAG.ProjectionFormula.projectionFormulaIso π.toLRSHom.toShHom
    (DCAG.Picard.picardRepresentative Y.toRingedSpace c).obj N'
  have i3 := ((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩).mapIso eπ).app N'
  exact ⟨n, ⟨i4.symm ≪≫ i3.symm ≪≫ i2 ≪≫ (Scheme.Modules.pushforward π).mapIso i1.symm⟩⟩

open DCAG.Picard in
/-- Every point of `T` has an affine open neighbourhood on which a given Picard class of `T` is
trivial. -/
theorem exists_isAffineOpen_schemePullbackClass_eq_zero (n : ofScheme T) (t : T) :
    ∃ V : T.Opens, IsAffineOpen V ∧ t ∈ V ∧ schemePullbackClass V.ι n = 0 := by
  obtain ⟨U, htU, hU⟩ := exists_mem_schemePullbackClass_eq_zero n t
  obtain ⟨V, hV, htV, hVU⟩ := Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens T) htU
  refine ⟨V, hV, htV, ?_⟩
  rw [← Scheme.homOfLE_ι T hVU, ← schemePullbackClass_comp, hU]
  exact map_zero (schemePullbackClassHom (T.homOfLE hVU))

open DCAG.Picard in
/-- Let `π` be proper, let `Rπ_* ℳ` be a module in degree zero for the representative `ℳ` of `c`,
and let `V` be an affine open of `T` on which `n` is trivial. Then
the representative of `c + π^* n` has no higher cohomology on `π⁻¹(V)`. -/
theorem subsingleton_rightDerived_pullback_ι [IsProper π] (c : ofScheme Y)
    (hc : HasDerivedPushforwardRank π (DCAG.Picard.picardRepresentative _ c).obj 0 1)
    (n : ofScheme T) {V : T.Opens} (hV : IsAffineOpen V) (hn : schemePullbackClass V.ι n = 0)
    (p : ℕ) (hp : 0 < p) :
    Subsingleton (((AlgebraicGeometry.moduleGlobalSections (π ⁻¹ᵁ V)).rightDerived p).obj
      ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj
        (DCAG.Picard.picardRepresentative _ (c + schemePullbackClass π n)).obj)) := by
  obtain ⟨N₀, -, ⟨eN⟩⟩ := hc
  set M : Y.Modules := (DCAG.Picard.picardRepresentative Y.toRingedSpace c).obj
  have hM : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M :=
    (DCAG.Picard.picardRepresentative Y.toRingedSpace c).property
  obtain ⟨e'⟩ := nonempty_iso_single_of_isOpenImmersion π V.ι (π ∣_ V) (π ⁻¹ᵁ V).ι
    (isPullback_morphismRestrict π V).flip M eN
  have : IsAffine V.toScheme := hV
  have : SheafOfModules.IsQuasicoherent M := DCAG.Picard.isQuasicoherent_of_isInvertible M hM
  have : ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj M).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback _ M
  have hvanM := subsingleton_rightDerived_of_iso_single e' p hp
  have hcl : schemePullbackClass (π ⁻¹ᵁ V).ι (c + schemePullbackClass π n) =
      schemePullbackClass (π ⁻¹ᵁ V).ι c := by
    rw [schemePullbackClass_add, schemePullbackClass_comp, ← morphismRestrict_ι,
      ← schemePullbackClass_comp, hn]
    exact add_eq_left.2 (map_zero (schemePullbackClassHom (π ∣_ V)))
  obtain ⟨e1⟩ := DCAG.RigidifiedPicard.nonempty_iso_pullback_picardRepresentative
    (π ⁻¹ᵁ V).ι (c + schemePullbackClass π n)
  obtain ⟨e2⟩ := DCAG.RigidifiedPicard.nonempty_iso_pullback_picardRepresentative
    (π ⁻¹ᵁ V).ι c
  rw [hcl] at e1
  exact ModuleCat.subsingleton_of_isZero ((@ModuleCat.isZero_of_subsingleton _ _ _ hvanM).of_iso
    (((AlgebraicGeometry.moduleGlobalSections (π ⁻¹ᵁ V)).rightDerived p).mapIso (e1 ≪≫ e2.symm)))

/-- The inverse of an isomorphism `𝒪_T ≅ π_* ℒ` sends the restriction to `V` of the image of `1` to
`1`. -/
private theorem unit_inv_app_pushforward_hom_app_one (L : Y.Modules)
    (e : (SheafOfModules.unit T.ringCatSheaf : T.Modules) ≅ (Scheme.Modules.pushforward π).obj L)
    (V : T.Opens) :
    Scheme.Modules.Hom.app e.inv V
      (((Scheme.Modules.pushforward π).obj L).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
        (Scheme.Modules.Hom.app e.hom ⊤ (1 : Γ(T, ⊤)))) = (1 : Γ(T, V)) := by
  have hnat := PresheafOfModules.naturality_apply e.hom.val (homOfLE (le_top : V ≤ ⊤)).op
    (1 : Γ(T, ⊤))
  have h1 : ((Scheme.Modules.pushforward π).obj L).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op
      (Scheme.Modules.Hom.app e.hom ⊤ (1 : Γ(T, ⊤))) =
      Scheme.Modules.Hom.app e.hom V (T.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op 1) :=
    hnat.symm
  rw [h1, map_one]
  exact congr(Scheme.Modules.Hom.app $(Iso.hom_inv_id e) V (1 : Γ(T, V)))

/-- Let `e : 𝒪_T ≅ π_* ℒ`, and let every point of `T` have an affine neighbourhood over which `ℒ`
has no higher cohomology. Then the section `e(1)` of `ℒ` is not zero on any fibre. -/
theorem pullbackGlobalSections_fiberι_ne_zero_of_iso [IsProper π] [Flat π] (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
    (e : (SheafOfModules.unit T.ringCatSheaf : T.Modules) ≅ (Scheme.Modules.pushforward π).obj L)
    (hvan : ∀ t : T, ∃ V : T.Opens, IsAffineOpen V ∧ t ∈ V ∧ ∀ p : ℕ, 0 < p → Subsingleton
      (((AlgebraicGeometry.moduleGlobalSections (π ⁻¹ᵁ V)).rightDerived p).obj
        ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L)))
    (t : T) :
    pullbackGlobalSections (π.fiberι t) L
      (Scheme.Modules.Hom.app e.hom ⊤ (1 : Γ(T, ⊤))) ≠ 0 := by
  obtain ⟨V, hV, htV, hv⟩ := hvan t
  refine pullbackGlobalSections_fiberι_ne_zero π hV L hL hv _
    (Scheme.Modules.Hom.app e.inv V).hom (fun a z ↦ Scheme.Modules.Hom.app_smul e.inv a z) ?_ t htV
  exact unit_inv_app_pushforward_hom_app_one π L e V

/-- Under the assumptions of `pullbackGlobalSections_fiberι_ne_zero_of_iso`, `ℒ` has no higher
cohomology on the fibres, and its global sections on every fibre have dimension one. -/
theorem cohomologyOverField_fiber_of_iso [IsProper π] [Flat π] (L : Y.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
    (e : (SheafOfModules.unit T.ringCatSheaf : T.Modules) ≅ (Scheme.Modules.pushforward π).obj L)
    (hvan : ∀ t : T, ∃ V : T.Opens, IsAffineOpen V ∧ t ∈ V ∧ ∀ p : ℕ, 0 < p → Subsingleton
      (((AlgebraicGeometry.moduleGlobalSections (π ⁻¹ᵁ V)).rightDerived p).obj
        ((Scheme.Modules.pullback (π ⁻¹ᵁ V).ι).obj L)))
    (t : T) :
    (∀ p : ℕ, 0 < p → Subsingleton (cohomologyOverField (T.residueField t)
      (π.fiberToSpecResidueField t) ((Scheme.Modules.pullback (π.fiberι t)).obj L) p)) ∧
    Module.finrank (T.residueField t) (cohomologyOverField (T.residueField t)
      (π.fiberToSpecResidueField t) ((Scheme.Modules.pullback (π.fiberι t)).obj L) 0) = 1 := by
  obtain ⟨V, hV, htV, hv⟩ := hvan t
  refine cohomologyOverField_fiber_of_bijective π hV L hL hv
    (Scheme.Modules.Hom.app e.hom ⊤ (1 : Γ(T, ⊤)))
    (Scheme.Modules.Hom.app e.inv V).hom (fun a z ↦ Scheme.Modules.Hom.app_smul e.inv a z) ?_
    (Function.bijective_iff_has_inverse.2 ⟨Scheme.Modules.Hom.app e.hom V,
      fun y ↦ congr(Scheme.Modules.Hom.app $(Iso.inv_hom_id e) V y),
      fun x ↦ congr(Scheme.Modules.Hom.app $(Iso.hom_inv_id e) V x)⟩) t htV
  exact unit_inv_app_pushforward_hom_app_one π L e V

end AlgebraicGeometry

end
