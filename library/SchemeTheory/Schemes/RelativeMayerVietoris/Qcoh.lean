/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeMayerVietoris/Qcoh.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.Schemes.RelativeMayerVietoris.Basic

/-!
# The direct image of a quasi-coherent module is quasi-coherent

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes. Then `f_*` carries
quasi-coherent modules to quasi-coherent modules. One may assume `S` affine. The property that `f_*
j_{W,*} j_W^* F` is quasi-coherent holds for affine opens `W` and passes from `U`, `V` and `U ⊓ V`
to `U ⊔ V` by Mayer–Vietoris, so it holds for all quasi-compact opens.

## Main results

* `AlgebraicGeometry.pushforward_isQuasicoherent`: the theorem.
* `DCAG.AlgebraicGeometry.RelativeMayerVietoris.isQuasicoherent_pushforward_sup`: the step from `U`,
  `V` and `U ⊓ V` to `U ⊔ V`.

## References

* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.RelativeMayerVietoris

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

/-! ### Closure properties with the hypotheses as plain proofs -/

/-- A biproduct of two quasi-coherent modules is quasi-coherent: the biproduct is the coproduct,
and quasi-coherence is stable under colimits. -/
theorem isQuasicoherent_biprod {Y : Scheme.{u}} (M N : Y.Modules) (hM : M.IsQuasicoherent)
    (hN : N.IsQuasicoherent) : (M ⊞ N).IsQuasicoherent := by
  have h : ∀ k : Discrete WalkingPair, ((pair M N).obj k).IsQuasicoherent := by
    rintro ⟨_ | _⟩
    · exact hM
    · exact hN
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso (biprod.isoCoprod M N).symm
    (QuasicoherentColimits.isQuasicoherent_colimit (pair M N) h)

/-! ### The whole space -/

variable {X S : Scheme.{u}}

/-- The unit of the restriction–pushforward adjunction at the open `⊤` is an isomorphism: on
sections over `T` it is the restriction map of `F` along `T = ⊤ ⊓ T`. -/
instance isIso_unit_top (F : X.Modules) :
    IsIso ((Scheme.Modules.restrictAdjunction (⊤ : X.Opens).ι).unit.app F) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro T
  have he : T ≤ (⊤ : X.Opens).ι ''ᵁ ((⊤ : X.Opens).ι ⁻¹ᵁ T) := by
    rw [ι_image_preimage]
    exact le_of_eq (top_inf_eq T).symm
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  dsimp only [Scheme.Modules.pushforward_obj_obj, Scheme.Modules.restrict_obj, Functor.comp_obj,
    Functor.id_obj]
  exact ⟨F.presheaf.map (homOfLE he).op, by rw [← Functor.map_comp]; exact F.presheaf.map_id _,
    by rw [← Functor.map_comp]; exact F.presheaf.map_id _⟩

/-- `F ≅ j_{⊤,*} j_⊤^* F`: restricting to the whole space and pushing back changes nothing. -/
noncomputable def topPushRestrictIso (F : X.Modules) : F ≅ pushRestrict F ⊤ :=
  asIso ((Scheme.Modules.restrictAdjunction (⊤ : X.Opens).ι).unit.app F)

/-! ### The Mayer–Vietoris step -/

/-- If `f_* j_{W,*} j_W^* F` is quasi-coherent for `W = U`, `W = V` and `W = U ⊓ V`, then it is
quasi-coherent for `W = U ⊔ V`. -/
theorem isQuasicoherent_pushforward_sup (f : X ⟶ S) (F : X.Modules) (U V : X.Opens)
    (hU : ((Scheme.Modules.pushforward f).obj (pushRestrict F U)).IsQuasicoherent)
    (hV : ((Scheme.Modules.pushforward f).obj (pushRestrict F V)).IsQuasicoherent)
    (hI : ((Scheme.Modules.pushforward f).obj (pushRestrict F (U ⊓ V))).IsQuasicoherent) :
    ((Scheme.Modules.pushforward f).obj (pushRestrict F (U ⊔ V))).IsQuasicoherent := by
  have hsrc : ((Scheme.Modules.pushforward f).obj
      (pushRestrict F U ⊞ pushRestrict F V)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
      (Functor.mapBiprod (Scheme.Modules.pushforward f) _ _).symm
      (isQuasicoherent_biprod _ _ hU hV)
  have hker : (kernel ((Scheme.Modules.pushforward f).map (mvDiff F U V))).IsQuasicoherent :=
    QcohLimits.isQuasicoherent_kernel _
  refine (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
    (((Scheme.Modules.pushforward f).mapIso (mayerVietorisIso F U V) ≪≫
      PreservesKernel.iso (Scheme.Modules.pushforward f) (mvDiff F U V)).symm) hker

/-! ### The theorem -/

/-- The direct image of a quasi-coherent module along a quasi-compact and quasi-separated morphism
to an affine scheme is quasi-coherent. -/
theorem isQuasicoherent_pushforward_of_isAffine (f : X ⟶ S) [IsAffine S] [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] :
    ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent := by
  have h₁ : ∀ W : X.Opens, IsAffineOpen W →
      ((Scheme.Modules.pushforward f).obj (pushRestrict F W)).IsQuasicoherent := by
    intro W hW
    have : IsAffine W.toScheme := hW
    have : (F.restrict W.ι).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_restrictFunctor W.ι F
    exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.pushforwardComp W.ι f).app (F.restrict W.ι)).symm
      (AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom (W.ι ≫ f) (F.restrict W.ι))
  have htop := CompactOpenInduction.top_of_qcqs_over_affine
    (P := fun W ↦ ((Scheme.Modules.pushforward f).obj (pushRestrict F W)).IsQuasicoherent) h₁
    (fun U V _ _ hU hV hI ↦ isQuasicoherent_pushforward_sup f F U V hU hV hI) f
  exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.pushforward f).mapIso (topPushRestrictIso F)).symm htop

end DCAG.AlgebraicGeometry.RelativeMayerVietoris

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry DCAG.AlgebraicGeometry.RelativeMayerVietoris

/-- **Direct images of quasi-coherent modules.**  The direct image of a quasi-coherent module along
a quasi-compact and quasi-separated morphism of schemes is quasi-coherent. -/
@[stacks 01LC, ega "III 1.4.10" "q = 0"]
instance pushforward_isQuasicoherent {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] :
    ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent := by
  refine QuasicoherentColimits.isQuasicoherent_of_restrict_affineOpens _ fun V ↦ ?_
  obtain ⟨V, hV⟩ := V
  have : IsAffine V.toScheme := hV
  have : (F.restrict (f ⁻¹ᵁ V).ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor (f ⁻¹ᵁ V).ι F
  exact (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso
    ((AffinePushforward.restrictPushforwardIso f V).app F).symm
    (isQuasicoherent_pushforward_of_isAffine (f ∣_ V) (F.restrict (f ⁻¹ᵁ V).ι))

end AlgebraicGeometry

end
