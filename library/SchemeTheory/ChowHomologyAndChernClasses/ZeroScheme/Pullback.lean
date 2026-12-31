/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ZeroSchemePullback/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.Factorization

/-!
# The pullback of a zero scheme

Let `L` be an invertible module on a scheme `X`, `s` a global section and `f : X' ⟶ X`. Then
`Z(f^* s) = f⁻¹(Z(s))`.

## Main results

* `DCAG.Divisors.pullback_isInvertible`: for schemes.
* `DCAG.Divisors.zeroScheme_pullback`: the zero scheme of the pulled-back section is the
  scheme-theoretic inverse image of the zero scheme: `Z(f^* s) = f⁻¹(Z(s))` as quasi-coherent ideal
  sheaves on `X'`.

## References

* [Stacks Project, Tag 02OR](https://stacks.math.columbia.edu/tag/02OR)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Divisors

/-- For schemes. -/
instance pullback_isInvertible {X X' : Scheme.{u}} (f : X' ⟶ X) (L : X.Modules)
    [h : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] :
    DCAG.SheafOfModules.IsInvertible X'.sheaf.obj X'.ringCatSheaf.property
      ((Scheme.Modules.pullback f).obj L) :=
  DCAG.RingedSpace.modulePullback_isInvertible_algebraicGeometry f.toLRSHom.toShHom L h

/-- The pulled-back section vanishes on the zero scheme of a section: the closed immersion of the
zero scheme factors through itself by the identity. -/
private theorem pullbackGlobalSections_subschemeι_eq_zero (X : Scheme.{u}) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) :
    pullbackGlobalSections (zeroScheme X L s).subschemeι L s = 0 :=
  (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X L s
    (zeroScheme X L s).subschemeι).2 ⟨𝟙 _, by simp⟩

/-- Vanishing of a pulled-back section along a composite is vanishing of the twice-pulled-back
section. -/
private theorem pullbackGlobalSections_comp_eq_zero_iff {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (L : Z.Modules) (s : Γ(L, ⊤)) :
    pullbackGlobalSections (f ≫ g) L s = 0 ↔
      pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L)
        (pullbackGlobalSections g L s) = 0 := by
  rw [← AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_comp]
  refine ⟨fun h ↦ pullbackGlobalSections_injective_pullbackComp f g L ?_, fun h ↦ ?_⟩
  · simpa using h
  · simp [h]

/-- The zero scheme of the pulled-back section is the fibre product with the zero scheme. -/
private theorem exists_isPullback_zeroScheme {X X' : Scheme.{u}} (f : X' ⟶ X) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) :
    ∃ g, IsPullback (zeroScheme X' ((Scheme.Modules.pullback f).obj L)
      (pullbackGlobalSections f L s)).subschemeι g f (zeroScheme X L s).subschemeι := by
  let D' := zeroScheme X' ((Scheme.Modules.pullback f).obj L) (pullbackGlobalSections f L s)
  let D := zeroScheme X L s
  let i' := D'.subschemeι
  let i := D.subschemeι
  have hi' : pullbackGlobalSections i' ((Scheme.Modules.pullback f).obj L)
      (pullbackGlobalSections f L s) = 0 :=
    pullbackGlobalSections_subschemeι_eq_zero X' ((Scheme.Modules.pullback f).obj L)
      (pullbackGlobalSections f L s)
  have hcompzero : pullbackGlobalSections (i' ≫ f) L s = 0 :=
    (pullbackGlobalSections_comp_eq_zero_iff i' f L s).2 hi'
  obtain ⟨g, hg⟩ :=
    (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X L s (i' ≫ f)).mp hcompzero
  refine ⟨g, IsPullback.of_isLimit (c := PullbackCone.mk i' g hg.symm) ?_⟩
  have hsection (c : PullbackCone f i) :
      pullbackGlobalSections c.fst ((Scheme.Modules.pullback f).obj L)
        (pullbackGlobalSections f L s) = 0 := by
    refine (pullbackGlobalSections_comp_eq_zero_iff c.fst f L s).1 ?_
    rw [c.condition, pullbackGlobalSections_comp_eq_zero_iff,
      pullbackGlobalSections_subschemeι_eq_zero X L s]
    simp
  choose lift lift_fst using fun c : PullbackCone f i ↦
    (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X'
      ((Scheme.Modules.pullback f).obj L) (pullbackGlobalSections f L s) c.fst).mp (hsection c)
  have lift_snd (c : PullbackCone f i) : lift c ≫ g = c.snd :=
    (cancel_mono i).1 <| by rw [Category.assoc, hg, ← Category.assoc, lift_fst, c.condition]
  exact PullbackCone.IsLimit.mk hg.symm lift lift_fst lift_snd
    fun c m hleft _ ↦ (cancel_mono i').1 (hleft.trans (lift_fst c).symm)

/-- The zero scheme of the pulled-back section is the scheme-theoretic inverse image of the zero
scheme: `Z(f^* s) = f⁻¹(Z(s))` as quasi-coherent ideal sheaves on `X'`. -/
@[stacks 0B6Y "the pulled-back zero scheme"]
theorem zeroScheme_pullback {X X' : Scheme.{u}} (f : X' ⟶ X) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (s : Γ(L, ⊤)) :
    zeroScheme X' ((Scheme.Modules.pullback f).obj L) (pullbackGlobalSections f L s) =
      (zeroScheme X L s).comap f := by
  let D' := zeroScheme X' ((Scheme.Modules.pullback f).obj L) (pullbackGlobalSections f L s)
  let i := (zeroScheme X L s).subschemeι
  obtain ⟨g, hpb⟩ := exists_isPullback_zeroScheme f L s
  calc
    D' = Scheme.Hom.ker D'.subschemeι := (Scheme.IdealSheafData.ker_subschemeι D').symm
    _ = Scheme.Hom.ker (pullback.fst f i) :=
        (congrArg Scheme.Hom.ker hpb.isoPullback_hom_fst).symm.trans
          (Scheme.Hom.ker_comp_of_isIso _ _)
    _ = (zeroScheme X L s).comap f := rfl

end DCAG.Divisors

/-! ### The cartesian square

The remaining three clauses of Tag 0B6Y are Mathlib's: `Scheme.IdealSheafData.comapIso` identifies
the inverse-image closed subscheme with the fibre product, and `comapIso_hom_fst`,
`comapIso_hom_snd` identify its two projections with the closed immersion of `Z(f^* s)` and with
the induced map to `Z(s)`. Together with `DCAG.Divisors.zeroScheme_pullback` above they give the
cartesian square of the tag. -/

add_to_stacks 0B6Y "the cartesian square" AlgebraicGeometry.Scheme.IdealSheafData.comapIso
add_to_ega "IV 19.4.1" "more general" AlgebraicGeometry.Scheme.IdealSheafData.comapIso
add_to_stacks 0B6Y "the pulled-back inclusion"
  AlgebraicGeometry.Scheme.IdealSheafData.comapIso_hom_fst
add_to_ega "I 4.4.1" "closed case" AlgebraicGeometry.Scheme.IdealSheafData.comapIso_hom_fst
add_to_stacks 0B6Y "the map to the original zero scheme"
  AlgebraicGeometry.Scheme.IdealSheafData.comapIso_hom_snd
