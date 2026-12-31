/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineExtend/Pair.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AffineExtend.Basic

/-!
# Extension of a submodule of finite type to the union with an affine open

Let `F` be a quasi-coherent module on a scheme `X`.

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeSubsheafExtension.isQuasicoherent_restrictTo_of_le`,
  `DCAG.AlgebraicGeometry.FiniteTypeSubsheafExtension.isFiniteType_restrictTo_of_le`: a submodule
  that is quasi-coherent or of finite type over an open is so over every smaller open.
* `DCAG.AlgebraicGeometry.FiniteTypeSubsheafExtension.exists_submodule_obj_eq_sup`: a submodule that
  is quasi-coherent and of finite type over `U` extends to one that is so over `U ⊔ V`, for `V`
  affine and `U ⊓ V` quasi-compact.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubsheafExtension

open DCAG.AlgebraicGeometry.SubmodulePrimitives DCAG.AlgebraicGeometry.SubmoduleRestrict
open DCAG.AlgebraicGeometry.SubmoduleGlueOpens DCAG.AlgebraicGeometry.SubmoduleAgree
open DCAG.AlgebraicGeometry.SubmoduleRelativeLocality

variable {X : Scheme.{u}} {F : X.Modules}

/-- A module that is quasi-coherent over an open is quasi-coherent over every smaller open. -/
theorem isQuasicoherent_restrict_of_le (M : X.Modules) {Z W : X.Opens} (h : Z ≤ W)
    (hqc : (Scheme.Modules.restrict M W.ι).IsQuasicoherent) :
    (Scheme.Modules.restrict M Z.ι).IsQuasicoherent :=
  have := hqc
  isQuasicoherent_of_iso (CoherentFinite.restrictLEIso M h).symm inferInstance

/-- A module that is of finite type over an open is of finite type over every smaller open. -/
theorem isFiniteType_restrict_of_le (M : X.Modules) {Z W : X.Opens} (h : Z ≤ W)
    (hft : (Scheme.Modules.restrict M W.ι).IsFiniteType) :
    (Scheme.Modules.restrict M Z.ι).IsFiniteType :=
  have := hft
  AlgebraicGeometry.Modules.isFiniteType_of_iso (CoherentFinite.restrictLEIso M h).symm
    (DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict (X.homOfLE h) _)

/-- A submodule that is quasi-coherent over an open is quasi-coherent over every smaller open. -/
theorem isQuasicoherent_restrictTo_of_le (N : F.Submodule) {Z W : X.Opens} (h : Z ≤ W)
    (hqc : ((restrictTo W.ι N).toSheafOfModules : W.toScheme.Modules).IsQuasicoherent) :
    ((restrictTo Z.ι N).toSheafOfModules : Z.toScheme.Modules).IsQuasicoherent := by
  rw [restrictTo_toSheafOfModules] at hqc ⊢
  exact isQuasicoherent_restrict_of_le _ h hqc

/-- A submodule that is of finite type over an open is of finite type over every smaller open. -/
theorem isFiniteType_restrictTo_of_le (N : F.Submodule) {Z W : X.Opens} (h : Z ≤ W)
    (hft : ((restrictTo W.ι N).toSheafOfModules : W.toScheme.Modules).IsFiniteType) :
    ((restrictTo Z.ι N).toSheafOfModules : Z.toScheme.Modules).IsFiniteType := by
  rw [restrictTo_toSheafOfModules] at hft ⊢
  exact isFiniteType_restrict_of_le _ h hft

/-- The module of the restriction of a submodule to `V` and then to `W` is the restriction of its
module to `V` and then to `W`. -/
theorem toSheafOfModules_restrictTo_restrictTo (N : F.Submodule) (V : X.Opens)
    (W : V.toScheme.Opens) :
    ((restrictTo W.ι (restrictTo V.ι N)).toSheafOfModules : W.toScheme.Modules) =
      Scheme.Modules.restrict
        (Scheme.Modules.restrict (N.toSheafOfModules : X.Modules) V.ι) W.ι :=
  (restrictTo_toSheafOfModules W.ι (restrictTo V.ι N)).trans
    (congrArg (fun M : V.toScheme.Modules ↦ Scheme.Modules.restrict M W.ι)
      (restrictTo_toSheafOfModules V.ι N))

/-- Let `W` be an open of the open subscheme `V`. If `M` is quasi-coherent over the image of `W`,
then the restriction of `M` to `V` is quasi-coherent over `W`. -/
theorem isQuasicoherent_restrict_restrict (M : X.Modules) (V : X.Opens)
    (W : V.toScheme.Opens)
    (hqc : (Scheme.Modules.restrict M (V.ι ''ᵁ W).ι).IsQuasicoherent) :
    (Scheme.Modules.restrict (Scheme.Modules.restrict M V.ι) W.ι).IsQuasicoherent :=
  have := hqc
  isQuasicoherent_of_iso
    (AlgebraicGeometry.Modules.restrictCompIso M V.ι W.ι (V.ι ''ᵁ W).ι
      (V.ι.isoImage W).hom (Scheme.Hom.isoImage_hom_ι V.ι W).symm).symm inferInstance

/-- Let `W` be an open of the open subscheme `V`. If `M` is of finite type over the image of `W`,
then the restriction of `M` to `V` is of finite type over `W`. -/
theorem isFiniteType_restrict_restrict (M : X.Modules) (V : X.Opens)
    (W : V.toScheme.Opens)
    (hft : (Scheme.Modules.restrict M (V.ι ''ᵁ W).ι).IsFiniteType) :
    (Scheme.Modules.restrict (Scheme.Modules.restrict M V.ι) W.ι).IsFiniteType :=
  have := hft
  AlgebraicGeometry.Modules.isFiniteType_of_iso
    (AlgebraicGeometry.Modules.restrictCompIso M V.ι W.ι (V.ι ''ᵁ W).ι
      (V.ι.isoImage W).hom (Scheme.Hom.isoImage_hom_ι V.ι W).symm).symm
    (DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict (V.ι.isoImage W).hom _)

/-- Let `W` be an open of the open subscheme `V`. If a submodule is quasi-coherent over the image of
`W`, then its restriction to `V` is quasi-coherent over `W`. -/
theorem isQuasicoherent_restrictTo_restrictTo (N : F.Submodule) (V : X.Opens)
    (W : V.toScheme.Opens)
    (hqc : ((restrictTo (V.ι ''ᵁ W).ι N).toSheafOfModules :
      (V.ι ''ᵁ W).toScheme.Modules).IsQuasicoherent) :
    ((restrictTo W.ι (restrictTo V.ι N)).toSheafOfModules :
      W.toScheme.Modules).IsQuasicoherent := by
  rw [toSheafOfModules_restrictTo_restrictTo]
  rw [restrictTo_toSheafOfModules] at hqc
  exact isQuasicoherent_restrict_restrict _ V W hqc

/-- Let `W` be an open of the open subscheme `V`. If a submodule is of finite type over the image of
`W`, then its restriction to `V` is of finite type over `W`. -/
theorem isFiniteType_restrictTo_restrictTo (N : F.Submodule) (V : X.Opens)
    (W : V.toScheme.Opens)
    (hft : ((restrictTo (V.ι ''ᵁ W).ι N).toSheafOfModules :
      (V.ι ''ᵁ W).toScheme.Modules).IsFiniteType) :
    ((restrictTo W.ι (restrictTo V.ι N)).toSheafOfModules : W.toScheme.Modules).IsFiniteType := by
  rw [toSheafOfModules_restrictTo_restrictTo]
  rw [restrictTo_toSheafOfModules] at hft
  exact isFiniteType_restrict_restrict _ V W hft

/-- If `P` and `Q` have the same sections over the opens inside `W`, then `coRestrict f P` and
`coRestrict f Q` have the same sections over the opens inside the image of `W`. -/
theorem coRestrict_obj_eq_of_obj_eq {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {P Q : (F.restrict f).Submodule} {W : Y.Opens}
    (h : ∀ V : Y.Opens, V ≤ W → P.obj (op V) = Q.obj (op V))
    {Z : X.Opens} (hZ : Z ≤ f ''ᵁ W) :
    (coRestrict f P).obj (op Z) = (coRestrict f Q).obj (op Z) := by
  refine SetLike.ext fun s ↦
    (mem_coRestrict_iff f P s).trans (Iff.trans ?_ (mem_coRestrict_iff f Q s).symm)
  refine forall₂_congr fun V hV ↦ ?_
  rw [h V ((f.image_le_image_iff V W).1 (hV.trans hZ))]

/-- If `P` has the same restriction to the open `W` of `V` as `N₀`, then `coRestrict V.ι P` has the
sections of `N₀` over every open inside `V` and the image of `W`. -/
theorem coRestrict_obj_eq_of_restrictTo_eq (V : X.Opens) (N₀ : F.Submodule)
    {P : (F.restrict V.ι).Submodule} {W : V.toScheme.Opens}
    (hP : restrictTo W.ι P = restrictTo W.ι (restrictTo V.ι N₀))
    {Z : X.Opens} (hZV : Z ≤ V) (hZW : Z ≤ V.ι ''ᵁ W) :
    (coRestrict V.ι P).obj (op Z) = N₀.obj (op Z) :=
  (coRestrict_obj_eq_of_obj_eq V.ι
    (fun _ hV ↦ obj_eq_of_restrictTo_eq hP hV) hZW).trans
    (coRestrict_restrictTo_obj_of_le_opens V N₀ hZV)

/-- Let `F` be quasi-coherent, `U` an open and `V` an affine open such that `U ⊓ V` is
quasi-compact. A submodule `N₀` of `F` that is quasi-coherent and of finite type over `U` extends:
some submodule of `F` is quasi-coherent and of finite type over `U ⊔ V` and has the sections of `N₀`
over every open inside `U`. -/
theorem exists_submodule_obj_eq_sup [F.IsQuasicoherent] (U V : X.Opens) (hV : IsAffineOpen V)
    (hcpt : IsCompact (((V.ι ⁻¹ᵁ U) : V.toScheme.Opens) : Set V.toScheme))
    (hqcm : QuasiCompact ((V.ι ⁻¹ᵁ U) : V.toScheme.Opens).ι)
    (N₀ : F.Submodule)
    (hqc : ((restrictTo U.ι N₀).toSheafOfModules : U.toScheme.Modules).IsQuasicoherent)
    (hft : ((restrictTo U.ι N₀).toSheafOfModules : U.toScheme.Modules).IsFiniteType) :
    ∃ N : F.Submodule,
      ((restrictTo (U ⊔ V).ι N).toSheafOfModules :
        (U ⊔ V).toScheme.Modules).IsQuasicoherent ∧
      ((restrictTo (U ⊔ V).ι N).toSheafOfModules : (U ⊔ V).toScheme.Modules).IsFiniteType ∧
      ∀ Z : X.Opens, Z ≤ U → N.obj (op Z) = N₀.obj (op Z) := by
  have : IsAffine V.toScheme := hV
  have himg : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = V ⊓ U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, V.opensRange_ι]
  have hqc' : ((restrictTo ((V.ι ⁻¹ᵁ U) : V.toScheme.Opens).ι
      (restrictTo V.ι N₀)).toSheafOfModules : _).IsQuasicoherent := by
    refine isQuasicoherent_restrictTo_restrictTo N₀ V (V.ι ⁻¹ᵁ U) ?_
    rw [himg]
    exact isQuasicoherent_restrictTo_of_le N₀ inf_le_right hqc
  have hft' : ((restrictTo ((V.ι ⁻¹ᵁ U) : V.toScheme.Opens).ι
      (restrictTo V.ι N₀)).toSheafOfModules : _).IsFiniteType := by
    refine isFiniteType_restrictTo_restrictTo N₀ V (V.ι ⁻¹ᵁ U) ?_
    rw [himg]
    exact isFiniteType_restrictTo_of_le N₀ inf_le_right hft
  obtain ⟨P, hPqc, hPft, hPres⟩ :=
    exists_isFiniteType_submodule_restrictTo_eq (F := F.restrict V.ι) hcpt hqcm
      (restrictTo V.ι N₀) hqc' hft'
  have hagree : ∀ Z : X.Opens, Z ≤ U → Z ≤ V →
      N₀.obj (op Z) = (coRestrict V.ι P).obj (op Z) := by
    intro Z hZU hZV
    refine (coRestrict_obj_eq_of_restrictTo_eq V N₀ hPres hZV ?_).symm
    rw [himg]
    exact le_inf hZV hZU
  exact ⟨glue (pairOpens.{u} U V) (pairPieces.{u} N₀ (coRestrict V.ι P)),
    isQuasicoherent_glue_pair hagree hqc (by rwa [restrictTo_coRestrict]),
    isFiniteType_glue_pair hagree hft (by rwa [restrictTo_coRestrict]),
    fun _ hZ ↦ obj_glue_pair_of_le_left hagree hZ⟩

end DCAG.AlgebraicGeometry.FiniteTypeSubsheafExtension
