/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/RestrictTarget.lean,
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/VanishingLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.TopDegreeBaseChange.Basic
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension

/-!
# Vanishing of sheaves of modules on open covers and on affine schemes

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_restrict_cover`: a sheaf of modules
  that vanishes on an open cover is zero.
* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.isZero_of_isZero_sections_of_isAffine`: a
  quasi-coherent module on an affine scheme with no global sections is zero.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.SchemeHigherDirectImage

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

/-- The inclusion of the preimage of a quasi-compact open of the target is quasi-compact. -/
theorem quasiCompact_preimage_ι (S : TopDegreeBaseChangeSituation.{u}) (V : S.Y.Opens)
    (hV : IsCompact (V : Set S.Y)) : QuasiCompact (S.f ⁻¹ᵁ V).ι := by
  have := S.isCompact_X
  have := S.isQuasiSeparated_X
  have := S.isQuasiSeparated_Y
  have hretro : IsRetrocompact ((S.f ⁻¹ᵁ V : S.X.Opens) : Set S.X) :=
    (QuasiSeparatedSpace.isRetrocompact_iff_isCompact (S.f ⁻¹ᵁ V).isOpen).mpr
      (S.f.isCompact_preimage hV)
  exact quasiCompact_iff_isSpectralMap.mpr
    (IsRetrocompact_iff_isSpectralMap_subtypeVal.mp hretro)

/-- Above the degree `d` of a top-degree base-change situation, the higher direct images along
`f ∣_ V` of every quasi-coherent module vanish, for every quasi-compact open `V` of the target. -/
theorem vanishes_above_morphismRestrict (S : TopDegreeBaseChangeSituation.{u}) (V : S.Y.Opens)
    (hV : IsCompact (V : Set S.Y)) (i : ℤ) (hi : (S.d : ℤ) < i)
    (F : (S.f ⁻¹ᵁ V).toScheme.Modules) (hF : F.IsQuasicoherent) :
    IsZero (((Scheme.Modules.pushforward (S.f ∣_ V)).rightDerivedPlus i).obj F) := by
  have := hF
  have hj : QuasiCompact (S.f ⁻¹ᵁ V).ι := quasiCompact_preimage_ι S V hV
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) :=
    ⟨i.toNat, (Int.toNat_of_nonneg ((Int.natCast_nonneg S.d).trans hi.le)).symm⟩
  obtain ⟨H, hH, -, e, -⟩ := AlgebraicGeometry.exists_quasicoherent_extension
    (S.f ⁻¹ᵁ V).ι ((Scheme.Modules.pushforward (S.f ⁻¹ᵁ V).ι).obj F) F 0
  have h1 : IsZero (((Scheme.Modules.pushforward (S.f ∣_ V)).rightDerivedPlus (n : ℤ)).obj
      ((Scheme.Modules.restrictFunctor (S.f ⁻¹ᵁ V).ι).obj H)) :=
    IsZero.of_iso
      (Functor.map_isZero (Scheme.Modules.restrictFunctor V.ι)
        (S.vanishes_above (n : ℤ) hi H hH))
      (rightDerivedPlusRestrictObjIso S.f V n H)
  exact h1.of_iso
    (((Scheme.Modules.pushforward (S.f ∣_ V)).rightDerivedPlus (n : ℤ)).mapIso e).symm

/-- A sheaf of modules whose restriction to each member of an open cover is zero is zero. -/
theorem isZero_of_isZero_restrict_cover {S : Scheme.{u}} {ι : Type*} (V : ι → S.Opens)
    (hV : ⨆ i, V i = ⊤) (M : S.Modules)
    (h : ∀ i, IsZero ((Scheme.Modules.restrictFunctor (V i).ι).obj M)) :
    IsZero M := by
  refine AlgebraicGeometry.isZero_of_forall_isZero_stalk M fun x ↦ ?_
  have hx : x ∈ (⨆ i, V i : S.Opens) := by rw [hV]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact SchemeHigherDirectImage.isZero_stalk_of_isZero_restrict (V i) M x hi (h i)

/-- A quasi-coherent module on an affine scheme with no global sections is zero. -/
theorem isZero_of_isZero_sections_of_isAffine {T : Scheme.{u}} [IsAffine T] (M : T.Modules)
    [M.IsQuasicoherent]
    (hΓ : IsZero ((SheafOfModules.evaluation T.ringCatSheaf (op (⊤ : T.Opens))).obj M)) :
    IsZero M := by
  let e := T.isoSpec
  let M' := (Scheme.Modules.restrictFunctor e.inv).obj M
  have hΓ'carrier : Subsingleton (M'.val.obj (op (⊤ : (Spec Γ(T, ⊤)).Opens))) := by
    dsimp [M', Scheme.Modules.restrictFunctor, SheafOfModules.pushforward,
      PresheafOfModules.pushforward, PresheafOfModules.pushforward₀,
      PresheafOfModules.pushforward₀Obj]
    change Subsingleton (M.val.obj (op (e.inv ''ᵁ (⊤ : (Spec Γ(T, ⊤)).Opens))))
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_of_isIso]
    exact ModuleCat.isZero_iff_subsingleton.mp hΓ
  have hΓmodule : IsZero
      ((modulesSpecToSheaf.obj M').presheaf.obj (op (⊤ : (Spec Γ(T, ⊤)).Opens))) :=
    ModuleCat.isZero_iff_subsingleton.mpr hΓ'carrier
  have hM' : IsZero M' := IsZero.of_iso
    (Functor.map_isZero (tilde.functor (CommRingCat.of Γ(T, ⊤))) hΓmodule)
    (asIso M'.fromTildeΓ).symm
  exact IsZero.of_iso (Functor.map_isZero (Scheme.Modules.restrictFunctor e.hom) hM')
    (((Scheme.Modules.restrictFunctorCongr e.hom_inv_id).app M ≪≫
      Scheme.Modules.restrictFunctorId.app M).symm ≪≫
      (Scheme.Modules.restrictFunctorComp e.hom e.inv).app M)

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
