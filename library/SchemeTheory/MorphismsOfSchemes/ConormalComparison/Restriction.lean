/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.BaseChange
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison

/-!
# The ideal sheaf of a morphism over an open of the target

For a morphism of schemes `f : X ⟶ S` and an open `V` of `S`, the restriction of the ideal sheaf of
`f` to `V` is the ideal sheaf of `f ∣_ V`.

## Main definitions

* `DCAG.Conormal.Restriction.restrictIdealSheafIso`: the isomorphism.

## Main results

* `DCAG.Conormal.Restriction.restrictIdealSheafIso_hom_comp_ι`: it commutes with the inclusions in
  the structure sheaves.
* `DCAG.Conormal.Restriction.unit_comp_map_pullbackRestrictIso_hom_app`: the isomorphism between the
  restriction of a pullback and the pullback of the restriction commutes with the units of the
  adjunctions.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.IdealSheafRestrict

universe u

namespace DCAG.Conormal.Restriction

/-! ### Section formulas -/

/-- On sections, the isomorphism between the restriction of a direct image to `V` and the direct
image along `f ∣_ V` is a restriction of `ℳ`. -/
theorem restrictPushforwardIso_hom_app {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (M : X.Modules) (W : V.toScheme.Opens)
    (x : Γ((Scheme.Modules.pushforward f ⋙ Scheme.Modules.restrictFunctor V.ι).obj M, W)) :
    ((DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso f V).app M).hom.app W
        x =
      M.presheaf.map (eqToHom (image_morphismRestrict_preimage f V W)).op x :=
  rfl

/-- The isomorphism `𝒪_S|_V ≅ 𝒪_V` is the identity on sections. -/
theorem restrictUnitModuleIso_ι_hom_app {S : Scheme.{u}} (V : S.Opens) (W : V.toScheme.Opens)
    (x : Γ((Scheme.Modules.restrictFunctor V.ι).obj (unitModule S), W)) :
    (restrictUnitModuleIso V.ι).hom.app W x = x :=
  (restrictUnitModuleIso_hom_app V.ι W x).trans (by simp only [Scheme.Opens.ι_appIso]; rfl)

/-! ### The square -/

/-- The restriction to `V` of `𝒪_S ⟶ f_* 𝒪_X` is `𝒪_V ⟶ (f ∣_ V)_* 𝒪_{f⁻¹V}`. -/
theorem restrictStructureMapRestrictSquare {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) :
    (Scheme.Modules.restrictFunctor V.ι).map (structureMap f) ≫
        ((DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso f V).app
          (unitModule X)).hom ≫
        (Scheme.Modules.pushforward (f ∣_ V)).map
          (restrictUnitModuleIso (f ⁻¹ᵁ V).ι).hom =
      (restrictUnitModuleIso V.ι).hom ≫ structureMap (f ∣_ V) := by
  ext W x
  refine (restrictUnitModuleIso_ι_hom_app (f ⁻¹ᵁ V) ((f ∣_ V) ⁻¹ᵁ W) _).trans ?_
  refine Eq.trans ?_ (congrArg ((structureMap (f ∣_ V)).app W)
    (restrictUnitModuleIso_ι_hom_app V W x)).symm
  have h := morphismRestrict_app f V W
  exact congr($h.symm x)

/-! ### The ideal sheaf -/

/-- The restriction to `V` of the kernel of `𝒪_S ⟶ f_* 𝒪_X` is the kernel of the map of `f ∣_ V`. -/
noncomputable def restrictIdealSheafIso {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) :
    (Scheme.Modules.restrictFunctor V.ι).obj (kernel (structureMap f)) ≅
      kernel (structureMap (f ∣_ V)) :=
  (PreservesKernel.iso (Scheme.Modules.restrictFunctor V.ι) (structureMap f)).trans
    (kernel.mapIso ((Scheme.Modules.restrictFunctor V.ι).map (structureMap f))
      (structureMap (f ∣_ V)) (restrictUnitModuleIso V.ι)
      ((DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso f V).app
          (unitModule X) ≪≫
        (Scheme.Modules.pushforward (f ∣_ V)).mapIso (restrictUnitModuleIso (f ⁻¹ᵁ V).ι))
      (restrictStructureMapRestrictSquare f V))

/-- The isomorphism `restrictIdealSheafIso f V` commutes with the inclusions in the structure
sheaves. -/
theorem restrictIdealSheafIso_hom_comp_ι {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) :
    (restrictIdealSheafIso f V).hom ≫ kernel.ι (structureMap (f ∣_ V)) =
      (Scheme.Modules.restrictFunctor V.ι).map (kernel.ι (structureMap f)) ≫
        (restrictUnitModuleIso V.ι).hom := by
  rw [restrictIdealSheafIso, Iso.trans_hom, Category.assoc, kernel.mapIso_hom, kernel.lift_ι,
    ← Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι]

/-- The restriction to `V` of the ideal sheaf of `f` is the ideal sheaf of `f ∣_ V`. -/
noncomputable def restrictIdealSheafIso' {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) :
    (Scheme.Modules.restrictFunctor V.ι).obj
        (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom) ≅
      DCAG.ClosedImmersion.idealSheaf (f ∣_ V).toLRSHom.toShHom :=
  restrictIdealSheafIso f V

/-! ### The adjoint characterization of `pullbackRestrictIso` -/

/-- The isomorphism between the restriction of `f^* ℳ` to `f⁻¹V` and the pullback of `ℳ|_V` commutes
with the units of the adjunctions. -/
theorem unit_comp_map_pullbackRestrictIso_hom_app {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)
    (M : S.Modules) :
    (DCAG.AlgebraicGeometry.AffinePushforward.pullbackRestrictAdjunction f V).unit.app M ≫
        (Scheme.Modules.pushforward ((f ⁻¹ᵁ V).ι ≫ f)).map
          ((DCAG.AlgebraicGeometry.AffinePushforward.pullbackRestrictIso f V).hom.app M) =
      ((DCAG.AlgebraicGeometry.AffinePushforward.restrictPullbackAdjunction f V).ofNatIsoRight
        (Scheme.Modules.pushforwardCongr (morphismRestrict_ι f V))).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ M

end DCAG.Conormal.Restriction
