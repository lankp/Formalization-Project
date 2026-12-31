/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LeibnizDerivation/Universal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Vanishing
public import SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Basic

/-!
# The canonical morphism `Ω_{X/S} ⟶ 𝒞_Δ`

For a morphism of schemes `f : X ⟶ S` with diagonal `Δ`, the class of `p₂^♯ b - p₁^♯ b` in the
conormal sheaf of `Δ` is an `S`-derivation in `b`. It defines a morphism from the sheaf of relative
differentials to the conormal sheaf.

## Main definitions

* `DCAG.LeibnizDerivation.structuralDerivation`: the derivation.
* `DCAG.LeibnizDerivation.toConormal`: the morphism `Ω_{X/S} ⟶ 𝒞_Δ`.

## Main results

* `DCAG.LeibnizDerivation.toConormal_d`: `toConormal` takes `d b` to the class of `p₂^♯ b - p₁^♯ b`.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
* [Stacks Project, Tag 08RM](https://stacks.math.columbia.edu/tag/08RM)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.LeibnizDerivation

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- If `b = f^♯ a` for a function `a` on `V`, then the class of `p₂^♯ b - p₁^♯ b` is zero. -/
theorem cls_app_eq_zero (V : S.Opens) (a : Γ(S, V)) :
    cls f (f ⁻¹ᵁ V) ((f.app V).hom a) = 0 := by
  refine Eq.trans (congrArg (cls f (f ⁻¹ᵁ V)) (congr($(Scheme.Hom.app_eq_appLE f) a))) ?_
  exact cls_appLE_eq_zero f V (f ⁻¹ᵁ V) le_rfl a

/-- The derivation `b ↦ [p₂^♯ b - p₁^♯ b]` with values in the conormal sheaf of the diagonal,
relative to `𝒪_S ⟶ f_* 𝒪_X`. -/
noncomputable def comorphismDerivation :
    PresheafOfModulesOfCommRing.Derivation
      (DCAG.Conormal.conormalSheaf (pullback.diagonal f)).val f.c where
  d {W} := AddMonoidHom.mk' (cls f W.unop) (cls_add f W.unop)
  d_mul {_} a b := cls_mul f _ a b
  d_map {_ _} g x := (cls_restrict f g.unop.le x).symm
  d_app {W} a := cls_app_eq_zero f W.unop a

/-- The derivation `b ↦ [p₂^♯ b - p₁^♯ b]` with values in the conormal sheaf of the diagonal,
relative to `f⁻¹𝒪_S ⟶ 𝒪_X`. -/
noncomputable def structuralDerivation :
    SheafOfModules.SheafDerivation (inverseImageStructureMap f)
      (DCAG.Conormal.conormalSheaf (pullback.diagonal f)) :=
  DCAG.AlgebraicGeometry.AffineDifferentialsIso.toStructuralDerivation f
    (DCAG.Conormal.conormalSheaf (pullback.diagonal f)) (comorphismDerivation f)

/-- There is a unique morphism `Ω_{X/S} ⟶ 𝒞_Δ` whose composite with `d` is `b ↦ [p₂^♯ b - p₁^♯ b]`.
-/
theorem existsUnique_toConormal :
    ∃! g : Scheme.Hom.relativeDifferentials f ⟶
        DCAG.Conormal.conormalSheaf (pullback.diagonal f),
      ((Scheme.Hom.universalRelativeDerivation f).postcomp g.val :
          SheafOfModules.SheafDerivation (inverseImageStructureMap f)
            (DCAG.Conormal.conormalSheaf (pullback.diagonal f))) =
        structuralDerivation f :=
  SheafOfModules.universalDerivation_isUniversal (inverseImageStructureMap f)
    (DCAG.Conormal.conormalSheaf (pullback.diagonal f)) (structuralDerivation f)

/-- The canonical morphism `Ω_{X/S} ⟶ 𝒞_Δ` ([Stacks, Tag 08S2]). -/
noncomputable def toConormal :
    Scheme.Hom.relativeDifferentials f ⟶
      DCAG.Conormal.conormalSheaf (pullback.diagonal f) :=
  (existsUnique_toConormal f).choose

/-- The morphism `toConormal f` takes `d b` to the class of `p₂^♯ b - p₁^♯ b`. -/
theorem toConormal_d (U : X.Opens) (b : Γ(X, U)) :
    ((toConormal f).val.app (.op U)).hom
        ((Scheme.Hom.universalRelativeDerivation f).d b) = cls f U b :=
  PresheafOfModulesOfCommRing.Derivation.congr_d (existsUnique_toConormal f).choose_spec.1 b

end DCAG.LeibnizDerivation
