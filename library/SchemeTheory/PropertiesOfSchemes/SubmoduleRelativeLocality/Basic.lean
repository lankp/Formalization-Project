/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SubmoduleRelativeLocality/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.PropertiesOfSchemes.SubmoduleAgree.Basic
public import SchemeTheory.PropertiesOfSchemes.SubmoduleGlueLocality.Basic

/-!
# Quasi-coherence and finite type over an open are local on this open

Let `F` be a module on a scheme `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.SubmoduleRelativeLocality.restrictPreimageIso`: restriction to `W` and
  then to the inverse image of `U` is restriction to `U` and then to that of `W`.

## Main results

* `DCAG.AlgebraicGeometry.SubmoduleRelativeLocality.isQuasicoherent_restrict_of_cover`,
  `DCAG.AlgebraicGeometry.SubmoduleRelativeLocality.isFiniteType_restrict_of_cover`: a module is
  quasi-coherent or of finite type over `W` if it is over the members of an open cover of `W`.
* `DCAG.AlgebraicGeometry.SubmoduleRelativeLocality.isQuasicoherent_glue_pair`,
  `DCAG.AlgebraicGeometry.SubmoduleRelativeLocality.isFiniteType_glue_pair`: a submodule glued from
  quasi-coherent submodules, or submodules of finite type, over `U` and `V` is so over `U ⊔ V`.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe w u

namespace DCAG.AlgebraicGeometry.SubmoduleRelativeLocality

open DCAG.AlgebraicGeometry.SubmoduleGlueOpens DCAG.AlgebraicGeometry.SubmoduleRestrict
open DCAG.AlgebraicGeometry.SubmoduleGlueLocality DCAG.AlgebraicGeometry.SubmoduleAgree

variable {X : Scheme.{u}} {F : X.Modules}

/-- The inverse images in `W` of the members of an open cover of `W` cover `W`. -/
theorem iSup_preimage_eq_top {W : X.Opens} {I : Type*} (U : I → X.Opens)
    (hcov : ⨆ i, U i = W) : ⨆ i, W.ι ⁻¹ᵁ U i = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, hcov, W.ι_preimage_self]

/-- The restriction of a module to `W` and then to the inverse image of `U` is isomorphic to its
restriction to `U` and then to the inverse image of `W`. -/
def restrictPreimageIso (M : X.Modules) (W U : X.Opens) :
    Scheme.Modules.restrict (Scheme.Modules.restrict M W.ι) (W.ι ⁻¹ᵁ U).ι ≅
      Scheme.Modules.restrict (Scheme.Modules.restrict M U.ι)
        (AlgebraicGeometry.Modules.resOpen W.ι U) :=
  AlgebraicGeometry.Modules.restrictCompIso M W.ι (W.ι ⁻¹ᵁ U).ι U.ι
    (AlgebraicGeometry.Modules.resOpen W.ι U)
    (AlgebraicGeometry.Modules.resOpen_comp_ι W.ι U).symm

/-- Quasi-coherence is invariant under isomorphisms. -/
theorem isQuasicoherent_of_iso {Z : Scheme.{u}} {M N : SheafOfModules.{u} Z.ringCatSheaf}
    (e : M ≅ N) (h : M.IsQuasicoherent) : N.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Z.ringCatSheaf).prop_of_iso e h

/-- A module is quasi-coherent over `W` if it is over the members of an open cover of `W`. -/
theorem isQuasicoherent_restrict_of_cover (M : X.Modules) (W : X.Opens) {I : Type w}
    (U : I → X.Opens) (hcov : ⨆ i, U i = W)
    (h : ∀ i, (Scheme.Modules.restrict M (U i).ι).IsQuasicoherent) :
    (Scheme.Modules.restrict M W.ι).IsQuasicoherent := by
  refine DCAG.Modules.isQuasicoherent_of_restrict (Scheme.Modules.restrict M W.ι)
    (fun i ↦ W.ι ⁻¹ᵁ U i) (iSup_preimage_eq_top U hcov) fun i ↦ ?_
  have hi : (Scheme.Modules.restrict (Scheme.Modules.restrict M (U i).ι)
      (AlgebraicGeometry.Modules.resOpen W.ι (U i))).IsQuasicoherent :=
    have := h i
    inferInstance
  exact isQuasicoherent_of_iso (restrictPreimageIso M W (U i)).symm hi

/-- A module is of finite type over `W` if it is over the members of an open cover of `W`. -/
theorem isFiniteType_restrict_of_cover (M : X.Modules) (W : X.Opens) {I : Type u}
    (U : I → X.Opens) (hcov : ⨆ i, U i = W)
    (h : ∀ i, (Scheme.Modules.restrict M (U i).ι).IsFiniteType) :
    (Scheme.Modules.restrict M W.ι).IsFiniteType := by
  refine AlgebraicGeometry.Modules.isFiniteType_of_restrict (Scheme.Modules.restrict M W.ι)
    (fun i ↦ W.ι ⁻¹ᵁ U i) (IsOpenCover.mk (iSup_preimage_eq_top U hcov)) fun i ↦ ?_
  exact AlgebraicGeometry.Modules.isFiniteType_of_iso (restrictPreimageIso M W (U i)).symm
    (DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict
      (AlgebraicGeometry.Modules.resOpen W.ι (U i)) _)

/-- A submodule is quasi-coherent over `W` if it is over the members of an open cover of `W`. -/
theorem isQuasicoherent_restrictTo_of_cover (N : F.Submodule) (W : X.Opens) {I : Type w}
    (U : I → X.Opens) (hcov : ⨆ i, U i = W)
    (h : ∀ i, (restrictTo (U i).ι N).toSheafOfModules.IsQuasicoherent) :
    (restrictTo W.ι N).toSheafOfModules.IsQuasicoherent :=
  (restrictTo_toSheafOfModules W.ι N).symm ▸
    isQuasicoherent_restrict_of_cover (N.toSheafOfModules : X.Modules) W U hcov
      fun i ↦ restrictTo_toSheafOfModules (U i).ι N ▸ h i

/-- A submodule is of finite type over `W` if it is over the members of an open cover of `W`. -/
theorem isFiniteType_restrictTo_of_cover (N : F.Submodule) (W : X.Opens) {I : Type u}
    (U : I → X.Opens) (hcov : ⨆ i, U i = W)
    (h : ∀ i, (restrictTo (U i).ι N).toSheafOfModules.IsFiniteType) :
    (restrictTo W.ι N).toSheafOfModules.IsFiniteType :=
  (restrictTo_toSheafOfModules W.ι N).symm ▸
    isFiniteType_restrict_of_cover (N.toSheafOfModules : X.Modules) W U hcov
      fun i ↦ restrictTo_toSheafOfModules (U i).ι N ▸ h i

section Pair

variable {U V : X.Opens} {N₀ N₁ : F.Submodule}
  (h : ∀ Z : X.Opens, Z ≤ U → Z ≤ V → N₀.obj (op Z) = N₁.obj (op Z))

include h

/-- The submodule glued from `N₀` over `U` and `N₁` over `V` has the same restriction to `U` as
`N₀`. -/
theorem restrictTo_glue_pair_left :
    restrictTo U.ι (glue (pairOpens.{u} U V) (pairPieces.{u} N₀ N₁)) = restrictTo U.ι N₀ :=
  restrictTo_glue_of_le _ _ (agree_pair h) (ULift.up false)

/-- The submodule glued from `N₀` over `U` and `N₁` over `V` has the same restriction to `V` as
`N₁`. -/
theorem restrictTo_glue_pair_right :
    restrictTo V.ι (glue (pairOpens.{u} U V) (pairPieces.{u} N₀ N₁)) = restrictTo V.ι N₁ :=
  restrictTo_glue_of_le _ _ (agree_pair h) (ULift.up true)

/-- Over an open inside `U`, the submodule glued from `N₀` over `U` and `N₁` over `V` has the
sections of `N₀`. -/
theorem obj_glue_pair_of_le_left {Z : X.Opens} (hZ : Z ≤ U) :
    (glue (pairOpens.{u} U V) (pairPieces.{u} N₀ N₁)).obj (op Z) = N₀.obj (op Z) :=
  glue_obj_of_le _ _ (agree_pair h) (j := ULift.up false) hZ

/-- A property of the restrictions of `N₀` to `U` and of `N₁` to `V` holds for the restrictions of
the glued submodule. -/
private theorem restrictTo_glue_pair_prop
    {P : ∀ W : X.Opens, (Scheme.Modules.restrict F W.ι).Submodule → Prop}
    (h₀ : P U (restrictTo U.ι N₀)) (h₁ : P V (restrictTo V.ι N₁)) (i : ULift Bool) :
    P (pairOpens.{u} U V i)
      (restrictTo (pairOpens.{u} U V i).ι (glue (pairOpens.{u} U V) (pairPieces.{u} N₀ N₁))) := by
  rcases i with ⟨_ | _⟩
  · rw [show pairOpens.{u} U V (ULift.up false) = U from rfl, restrictTo_glue_pair_left h]
    exact h₀
  · rw [show pairOpens.{u} U V (ULift.up true) = V from rfl, restrictTo_glue_pair_right h]
    exact h₁

/-- A submodule glued from submodules that are quasi-coherent over `U` and `V` is quasi-coherent
over `U ⊔ V`. -/
theorem isQuasicoherent_glue_pair
    (h₀ : (restrictTo U.ι N₀).toSheafOfModules.IsQuasicoherent)
    (h₁ : (restrictTo V.ι N₁).toSheafOfModules.IsQuasicoherent) :
    (restrictTo (U ⊔ V).ι
      (glue (pairOpens.{u} U V) (pairPieces.{u} N₀ N₁))).toSheafOfModules.IsQuasicoherent := by
  refine isQuasicoherent_restrictTo_of_cover _ (U ⊔ V) (pairOpens.{u} U V)
    (iSup_pairOpens U V)
    (restrictTo_glue_pair_prop h (P := fun _ G ↦ G.toSheafOfModules.IsQuasicoherent) h₀ h₁)

/-- A submodule glued from submodules that are of finite type over `U` and `V` is of finite type
over `U ⊔ V`. -/
theorem isFiniteType_glue_pair
    (h₀ : (restrictTo U.ι N₀).toSheafOfModules.IsFiniteType)
    (h₁ : (restrictTo V.ι N₁).toSheafOfModules.IsFiniteType) :
    (restrictTo (U ⊔ V).ι
      (glue (pairOpens.{u} U V) (pairPieces.{u} N₀ N₁))).toSheafOfModules.IsFiniteType := by
  refine isFiniteType_restrictTo_of_cover _ (U ⊔ V) (pairOpens.{u} U V)
    (iSup_pairOpens U V)
    (restrictTo_glue_pair_prop h (P := fun _ G ↦ G.toSheafOfModules.IsFiniteType) h₀ h₁)

end Pair

end DCAG.AlgebraicGeometry.SubmoduleRelativeLocality
