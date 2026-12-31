/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PushforwardRegularity/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.QuotSMulTop

/-!
# Germs of sections of a direct image

Let `f : X ⟶ S` be a morphism of schemes, let `F` be an `𝒪_X`-module and `s : S`. An element of the
stalk `(f_* F)_s` is the germ of a section of `F` over `f⁻¹V` for an open `V ∋ s`. This file has the
rules for such germs and for the germs of `F` at the points of `f⁻¹V`, with the actions of the
sections of `𝒪_S`.

## Main definitions

* `pushforwardGerm`: the germ at `s` of a section of `F` over `f⁻¹V`, viewed in the stalk of the
  direct image.
* `stalkPullback`: the image in `𝒪_{X,y}` of a section of `𝒪_S` over an open containing `f y`.
* `resF`, `abSheaf`: restriction of sections of `F`, and the underlying sheaf of abelian groups.

## Main results

* `exists_pushforwardGerm_eq`: every element of the stalk of the direct image is such a germ.

## References

* [Stacks Project, Tag 0EY0](https://stacks.math.columbia.edu/tag/0EY0)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Pointwise

universe u

namespace DCAG.AlgebraicGeometry.PushforwardRegularity

variable {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)

/-- The sheaf of abelian groups underlying an `𝒪_X`-module. -/
public noncomputable def abSheaf : TopCat.Sheaf Ab.{u} X :=
  ⟨F.val.presheaf, Scheme.Modules.isSheaf F⟩

/-- The image in the stalk `𝒪_{X,y}` of a section of `𝒪_S` over an open `V` containing `f y`. -/
public noncomputable abbrev stalkPullback (V : S.Opens) (y : X) (hy : f.base y ∈ V)
    (r : Γ(S, V)) : X.presheaf.stalk y :=
  X.presheaf.germ (f ⁻¹ᵁ V) y hy (f.app V r)

/-- The germ at `s` of a section of `F` over `f⁻¹V`, as an element of the stalk at `s` of the
pushforward of `F`. -/
public noncomputable def pushforwardGerm (s : S) (V : S.Opens) (hs : s ∈ V)
    (ξ : Γ(F, f ⁻¹ᵁ V)) :
    TopCat.Presheaf.stalk (C := Ab.{u}) ((Scheme.Modules.pushforward f).obj F).val.presheaf s :=
  TopCat.Presheaf.germ ((Scheme.Modules.pushforward f).obj F).val.presheaf V s hs ξ

/-- Germs of the pushforward are compatible with the action of sections of `𝒪_S`. -/
public lemma pushforwardGerm_smul (s : S) (V : S.Opens) (hs : s ∈ V) (r : Γ(S, V))
    (ξ : Γ(F, f ⁻¹ᵁ V)) :
    pushforwardGerm f F s V hs ((f.app V r) • ξ) =
      (S.presheaf.germ V s hs r) • pushforwardGerm f F s V hs ξ :=
  PresheafOfModules.germ_smul ((Scheme.Modules.pushforward f).obj F).val s V hs r ξ

/-- Germs of the pushforward are compatible with restriction. -/
public lemma pushforwardGerm_res (s : S) {V V' : S.Opens} (hVV' : V' ≤ V) (hs : s ∈ V')
    (hpre : f ⁻¹ᵁ V' ≤ f ⁻¹ᵁ V) (ξ : Γ(F, f ⁻¹ᵁ V)) :
    pushforwardGerm f F s V' hs (F.val.map (homOfLE hpre).op ξ) =
      pushforwardGerm f F s V (hVV' hs) ξ :=
  TopCat.Presheaf.germ_res_apply
    ((Scheme.Modules.pushforward f).obj F).val.presheaf (homOfLE hVV') s hs ξ

/-- The germ of the zero section of the pushforward is zero. -/
public lemma pushforwardGerm_zero (s : S) (V : S.Opens) (hs : s ∈ V) :
    pushforwardGerm f F s V hs 0 = 0 :=
  map_zero (TopCat.Presheaf.germ
    ((Scheme.Modules.pushforward f).obj F).val.presheaf V s hs).hom

/-- Every element of the stalk of the pushforward at `s` is the germ of a section over the
preimage of an affine open neighbourhood of `s`. -/
public lemma exists_pushforwardGerm_eq (s : S)
    (x : TopCat.Presheaf.stalk (C := Ab.{u})
      ((Scheme.Modules.pushforward f).obj F).val.presheaf s) :
    ∃ (V : S.Opens) (_ : IsAffineOpen V) (hs : s ∈ V) (ξ : Γ(F, f ⁻¹ᵁ V)),
      pushforwardGerm f F s V hs ξ = x := by
  obtain ⟨V, hs, hV, ξ, hξ⟩ := TopCat.Presheaf.exists_mem_germ_eq_of_isBasis
    S.isBasis_affineOpens ((Scheme.Modules.pushforward f).obj F).val.presheaf s x
  exact ⟨V, hV, hs, ξ, hξ⟩

/-- Restriction of a section of `F` to a smaller open. -/
public noncomputable abbrev resF {U U' : X.Opens} (h : U' ≤ U) (ξ : Γ(F, U)) : Γ(F, U') :=
  F.val.map (homOfLE h).op ξ

/-- Germs are unchanged by restriction. -/
public lemma germ_resF {U U' : X.Opens} (h : U' ≤ U) (ξ : Γ(F, U)) (y : X) (hy : y ∈ U') :
    TopCat.Presheaf.germ F.val.presheaf U' y hy (resF F h ξ) =
      TopCat.Presheaf.germ F.val.presheaf U y (h hy) ξ :=
  TopCat.Presheaf.germ_res_apply F.val.presheaf (homOfLE h) y hy ξ

/-- Restriction of the zero section is zero. -/
public lemma resF_zero {U U' : X.Opens} (h : U' ≤ U) : resF F h (0 : Γ(F, U)) = 0 :=
  map_zero (F.val.map (homOfLE h).op).hom

/-- The germ of the zero section is zero. -/
public lemma germF_zero {U : X.Opens} (y : X) (hy : y ∈ U) :
    TopCat.Presheaf.germ F.val.presheaf U y hy (0 : Γ(F, U)) = 0 :=
  map_zero (TopCat.Presheaf.germ F.val.presheaf U y hy).hom

/-- Two sections of `F` with the same germs everywhere are equal. -/
public lemma section_ext_F {U : X.Opens} (ξ₁ ξ₂ : Γ(F, U))
    (h : ∀ (y : X) (hy : y ∈ U),
      TopCat.Presheaf.germ F.val.presheaf U y hy ξ₁ =
        TopCat.Presheaf.germ F.val.presheaf U y hy ξ₂) : ξ₁ = ξ₂ :=
  TopCat.Presheaf.section_ext (abSheaf F) U ξ₁ ξ₂ h

/-- The germ at `y` of a section of `𝒪_S` pulled back to `W ≤ f⁻¹V`. -/
public lemma germ_appLE {V : S.Opens} {W : X.Opens} (hW : W ≤ f ⁻¹ᵁ V) (r : Γ(S, V)) (y : X)
    (hy : y ∈ W) :
    X.presheaf.germ W y hy (f.appLE V W hW r) = stalkPullback f V y (hW hy) r := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    X.presheaf.germ_res (homOfLE hW) y hy]

/-- Germs of `F` are compatible with the action of sections of `𝒪_S` pulled back along `f`. -/
public lemma germ_smul_appLE {V : S.Opens} {W : X.Opens} (hW : W ≤ f ⁻¹ᵁ V) (r : Γ(S, V))
    (ξ : Γ(F, W)) (y : X) (hy : y ∈ W) :
    TopCat.Presheaf.germ F.val.presheaf W y hy ((f.appLE V W hW r) • ξ) =
      stalkPullback f V y (hW hy) r • TopCat.Presheaf.germ F.val.presheaf W y hy ξ := by
  refine Eq.trans (PresheafOfModules.germ_smul F.val y W hy (f.appLE V W hW r) ξ) ?_
  congr 1
  exact germ_appLE f hW r y hy

end DCAG.AlgebraicGeometry.PushforwardRegularity
