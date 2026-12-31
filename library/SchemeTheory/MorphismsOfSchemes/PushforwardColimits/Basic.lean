/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PushforwardColimits/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.PushforwardColimits.Affine

/-!
# Colimits of quasi-coherent modules and direct images along affine morphisms

The direct image along an affine morphism of schemes commutes with colimits of quasi-coherent
modules. This is local on the target.

## Main results

* `DCAG.AlgebraicGeometry.PushforwardColimits.preservesColimit_pushforward_of_isAffineHom`: the
  direct image along an affine morphism preserves colimits of quasi-coherent modules.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe v₂ u₂ u

noncomputable section

namespace DCAG.AlgebraicGeometry.PushforwardColimits

variable {K : Type u₂} [Category.{v₂} K] [HasColimitsOfShape K AddCommGrpCat.{u}]
  [∀ R : CommRingCat.{u}, HasColimitsOfShape K (ModuleCat.{u} R)]
  [∀ W : Scheme.{u}, HasColimitsOfShape K W.Modules]

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### The statement over an affine open of the target -/

/-- The direct image along an affine morphism, followed by restriction to an affine open of the
target, preserves colimits of quasi-coherent modules. -/
theorem preservesColimit_pushforward_comp_restrictFunctor [IsAffineHom f] (V : S.affineOpens)
    {D : K ⥤ X.Modules} (hD : ∀ k, (D.obj k).IsQuasicoherent) :
    PreservesColimit D
      (Scheme.Modules.pushforward f ⋙ Scheme.Modules.restrictFunctor (V : S.Opens).ι) := by
  have _hV : IsAffine (V : S.Opens).toScheme := V.2
  have _hU : IsAffine (f ⁻¹ᵁ (V : S.Opens)).toScheme := V.2.preimage f
  have hD' : ∀ k,
      ((D ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι).obj k).IsQuasicoherent :=
    fun k ↦
      have := hD k
      Scheme.Modules.isQuasicoherent_restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι (D.obj k)
  have _h1 : PreservesColimit (D ⋙ Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι)
      (Scheme.Modules.pushforward (f ∣_ (V : S.Opens))) :=
    preservesColimit_pushforward_of_isAffine (f ∣_ (V : S.Opens)) hD'
  have _h2 : PreservesColimit D
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι ⋙
        Scheme.Modules.pushforward (f ∣_ (V : S.Opens))) :=
    inferInstance
  exact preservesColimit_of_natIso D
    (AffinePushforward.restrictPushforwardIso f (V : S.Opens)).symm

/-! ### The statement on `S` -/

/-- The direct image along an affine morphism of schemes preserves colimits of quasi-coherent
modules. -/
theorem preservesColimit_pushforward_of_isAffineHom [IsAffineHom f] {D : K ⥤ X.Modules}
    (hD : ∀ k, (D.obj k).IsQuasicoherent) :
    PreservesColimit D (Scheme.Modules.pushforward f) := by
  have hres : ∀ V : S.affineOpens,
      IsIso ((Scheme.Modules.restrictFunctor (V : S.Opens).ι).map
        (colimit.post D (Scheme.Modules.pushforward f))) := fun V ↦
    have := preservesColimit_pushforward_comp_restrictFunctor f V hD
    isIso_map_colimit_post D (Scheme.Modules.pushforward f)
      (Scheme.Modules.restrictFunctor (V : S.Opens).ι)
  have _hiso : IsIso (colimit.post D (Scheme.Modules.pushforward f)) :=
    AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict _
      (fun V : S.affineOpens ↦ (V : S.Opens))
      (IsOpenCover.mk (iSup_affineOpens_eq_top S)) hres
  exact preservesColimit_of_isIso_post (Scheme.Modules.pushforward f) D

end DCAG.AlgebraicGeometry.PushforwardColimits

end
