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
# Regular sequences on the stalk of a flat pushforward

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes and let `F` be an
`𝒪_X`-module which is flat over `S`. Let `s : S`. This file proves [Stacks, Tag 0EY0] parts (4)
and (5): a nonzerodivisor on `𝒪_{S,s}` remains a nonzerodivisor on `(f_* F)_s`, and a weakly
regular pair on `𝒪_{S,s}` remains weakly regular on `(f_* F)_s`.

The source deduces both from flat base change, replacing `S` by `Spec 𝒪_{S,s}`. Here the
argument is carried out directly on germs, which needs no base change machinery.

Fix an affine open `V ∋ s` and a point `y ∈ f⁻¹V`. The stalk `F_y` is flat over `𝒪_{S, f y}`,
which is a localization of `Γ(S, V)`, so `F_y` is a flat `Γ(S, V)`-module. The equational
criterion for flatness, [Stacks, Tag 00HK], therefore turns any relation
`t • germ ξ = r • germ η` in `F_y`, for `r t : Γ(S, V)`, into a finite expression
`germ ξ = ∑ c j • m j` whose coefficients satisfy `t * c j ∈ (r)` in `Γ(S, V)`; this is
`exists_stalk_smul_repr`.

* For part (4) one takes `r = 0`. Each coefficient is then annihilated by `t`, so -- `germ t`
  being a nonzerodivisor at `s` -- has vanishing germ at `s`, hence vanishes on a neighbourhood
  of `s`. Lifting the expression to a neighbourhood `U` of `y` shows that `ξ` has vanishing
  germs on `U` over that neighbourhood of `s`. Quasi-compactness of `f⁻¹V` assembles these into
  a single neighbourhood `V'` of `s` with `ξ|_{f⁻¹V'} = 0`, which says that the germ of `ξ` in
  `(f_* F)_s` is zero.
* For part (5) one divides each coefficient by `r` near `s`, using that `germ t` is a
  nonzerodivisor on `𝒪_{S,s} ⧸ (germ r)`, and obtains local solutions of `ξ = r • ζ`. Their
  pairwise differences are annihilated by `r`, so part (4)'s assembly step kills them after a
  further shrinking of the neighbourhood of `s`; the pairwise intersections involved are
  quasi-compact precisely because `f⁻¹V` is a quasi-separated space. The local solutions then
  glue.

## Main definitions

* `pushforwardGerm`: the germ at `s` of a section of `F` over `f⁻¹V`, viewed in the stalk of the
  pushforward.
* `stalkPullback`: the image in `𝒪_{X,y}` of a section of `𝒪_S` over an open containing `f y`.
* `resF`, `abSheaf`: restriction of sections of `F`, and the underlying sheaf of abelian groups.

## Implementation notes

Flatness over the base is `AlgebraicGeometry.IsFlatOver`, the ringed-space notion, applied to the
underlying morphism of sheafed spaces. The module structure on the stalk of a sheaf of modules on
a scheme is Mathlib's, re-exposed as `AlgebraicGeometry.Scheme.Modules.moduleStalk` because the
shape of the structure sheaf of a scheme hides it from instance search.

The two statements drop the source's hypothesis that the elements lie in the maximal ideal of
`𝒪_{S,s}`, which the source uses only for the depth statements of parts (3) and (6), and part
(5) concludes weak regularity because the pushforward stalk may be zero. Quasi-coherence of `F`
is not used; `isWeaklyRegular_stalk_pushforward'` is the statement without it.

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
