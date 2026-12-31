/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierEtaleCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceIdeals
public import SchemeTheory.Divisors.EffectiveCartier

/-!
# Effective Cartier divisors on algebraic spaces, on étale scheme charts

Let `D` be a closed subspace of an algebraic space `X`. Stacks 083C gives four equivalent
conditions: (1) `D` is an effective Cartier divisor; (2) `D ×_X U` is one for a surjective étale
scheme chart `U`; (3) it is one for every étale scheme chart; (4) every point of `D` has an affine
étale neighbourhood on which `D` is given by a nonzerodivisor. This file states (2), (3) and (4).

## Main definitions

* `AlgebraicGeometry.Space.IsSchemeEffectiveCartierPullback`: `D ×_X U` is an effective Cartier
  divisor on the scheme `U`.
* `AlgebraicGeometry.Space.HasEffectiveCartierEtaleCover`: condition (2).
* `AlgebraicGeometry.Space.HasEffectiveCartierEtalePullbacks`: condition (3).
* `AlgebraicGeometry.Space.HasAffinePrincipalEtaleNeighborhoods`: condition (4).

## Main results

* `AlgebraicGeometry.Space.isSchemeEffectiveCartierPullback_iff`: `D ×_X U` is an effective Cartier
  divisor on `U` if and only if the kernel of `𝒪_U ⟶ 𝒪_{D ×_X U}` is an effective Cartier ideal
  sheaf.
* `AlgebraicGeometry.Space.ker_rep_snd_eq_ofIdealTop_definingIdealAt`: on an affine chart this
  kernel is the ideal sheaf of the defining ideal of `D`.

## Implementation notes

`IsSchemeEffectiveCartierPullback` asks for an object of the site that represents `D ×_X U` and for
an isomorphism with the closed subscheme, since the site need not contain that subscheme.

## References

* [Stacks Project, Tag 083C](https://stacks.math.columbia.edu/tag/083C)
* [Stacks Project, Tag 083B](https://stacks.math.columbia.edu/tag/083B)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Conditions on étale charts for an effective Cartier divisor -/

/-- The inverse image of a closed subspace `D ⊆ X` on a scheme chart `g : h_U ⟶ X` is an effective
Cartier divisor on the scheme `U`. -/
def IsSchemeEffectiveCartierPullback (X : AlgebraicSpaces B S hS)
    (D : ClosedSubspaces B S hS X.1) (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ X.1) : Prop :=
  ∃ (I : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData)
      (R : BigFppfOver B S hS) (j : R ⟶ U)
      (e : (BigFppfOver.toScheme B S hS).obj R ≅ I.subscheme),
    DCAG.Divisors.IsEffectiveCartierDivisor I ∧
      (BigFppfOver.toScheme B S hS).map j = e.hom ≫ I.subschemeι ∧
      D.1.preimage g = Subfunctor.range (yoneda.map j)

/-- The inverse image of the closed subspace is an effective Cartier divisor on one surjective étale
scheme chart (Stacks 083C (2)). -/
def HasEffectiveCartierEtaleCover (X : AlgebraicSpaces B S hS)
    (D : ClosedSubspaces B S hS X.1) : Prop :=
  ∃ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ X.1),
    IsEtale B S hS g ∧ IsSurjective B S hS g ∧
      IsSchemeEffectiveCartierPullback B S hS X D U g

/-- The inverse image of the closed subspace is an effective Cartier divisor on every étale scheme
chart (Stacks 083C (3)). -/
def HasEffectiveCartierEtalePullbacks (X : AlgebraicSpaces B S hS)
    (D : ClosedSubspaces B S hS X.1) : Prop :=
  ∀ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ X.1),
    IsEtale B S hS g → IsSchemeEffectiveCartierPullback B S hS X D U g

/-- Every point of the closed subspace has an affine étale neighbourhood of the ambient space on
which the subspace is given by a nonzerodivisor among the global functions (Stacks 083C (4)). -/
def HasAffinePrincipalEtaleNeighborhoods (X : AlgebraicSpaces B S hS)
    (D : ClosedSubspaces B S hS X.1) : Prop :=
  ∀ x : points B S hS D.1.toFunctor,
    ∃ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ X.1)
      (v : points B S hS (yoneda.obj U)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧
      IsEtale B S hS g ∧
      pointsMap B S hS (yoneda.obj U) g v =
        pointsMap B S hS D.1.toFunctor D.1.ι x ∧
      ∃ (f : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))
          (R : BigFppfOver B S hS) (j : R ⟶ U)
          (e : (BigFppfOver.toScheme B S hS).obj R ≅
            (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).subscheme),
        IsRegular f ∧
          (BigFppfOver.toScheme B S hS).map j =
            e.hom ≫ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})).subschemeι ∧
          D.1.preimage g = Subfunctor.range (yoneda.map j)

/-! ### The ideal sheaf of the inverse image on a chart -/

/-- An ideal sheaf `I` of a scheme chart `U` is the kernel of `𝒪_U ⟶ 𝒪_{D ×_X U}` if and only if the
subfunctor `D ×_X U` of `h_U` is the closed subscheme of `U` given by `I`. -/
theorem ker_eq_iff_exists_closedSubschemePresentation (X : AlgebraicSpaces B S hS)
    (D : ClosedSubspaces B S hS X.1) (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ X.1)
    (I : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData) :
    ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd g)).ker = I ↔
      ∃ (R : BigFppfOver B S hS) (j : R ⟶ U)
        (e : (BigFppfOver.toScheme B S hS).obj R ≅ I.subscheme),
        (BigFppfOver.toScheme B S hS).map j = e.hom ≫ I.subschemeι ∧
          D.1.preimage g = Subfunctor.range (yoneda.map j) := by
  let j₀ := D.2.2.rep.snd g
  have : _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j₀) :=
    D.2.2.property_snd g
  have hpre : D.1.preimage g = Subfunctor.range (yoneda.map j₀) :=
    (range_yoneda_snd_eq_preimage B S hS g D.2.2.rep).symm
  constructor
  · rintro rfl
    exact ⟨_, j₀, asIso ((BigFppfOver.toScheme B S hS).map j₀).toImage,
      (Scheme.Hom.toImage_imageι _).symm, hpre⟩
  · rintro ⟨R, j, e, hmap, hran⟩
    have key : ∀ {R₁ R₂ : BigFppfOver B S hS} (k₁ : R₁ ⟶ U) (k₂ : R₂ ⟶ U),
        Subfunctor.range (yoneda.map k₁) = Subfunctor.range (yoneda.map k₂) →
          ((BigFppfOver.toScheme B S hS).map k₂).ker ≤
            ((BigFppfOver.toScheme B S hS).map k₁).ker := by
      intro R₁ R₂ k₁ k₂ h
      obtain ⟨a, rfl⟩ : ∃ a : R₁ ⟶ R₂, a ≫ k₂ = k₁ :=
        show k₁ ∈ (Subfunctor.range (yoneda.map k₂)).obj (op R₁) from
          h ▸ ⟨𝟙 R₁, by simp⟩
      rw [Functor.map_comp]
      exact Scheme.Hom.le_ker_comp _ _
    have hrr := hran.symm.trans hpre
    rw [le_antisymm (key j j₀ hrr) (key j₀ j hrr.symm), hmap, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_subschemeι]

/-- The inverse image of a closed subspace on a scheme chart `U` is an effective Cartier divisor if
and only if the kernel of `𝒪_U ⟶ 𝒪_{D ×_X U}` is an effective Cartier ideal sheaf. -/
theorem isSchemeEffectiveCartierPullback_iff (X : AlgebraicSpaces B S hS)
    (D : ClosedSubspaces B S hS X.1) (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ X.1) :
    IsSchemeEffectiveCartierPullback B S hS X D U g ↔
      DCAG.Divisors.IsEffectiveCartierDivisor
        ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd g)).ker := by
  constructor
  · rintro ⟨I, R, j, e, hI, hmap, hran⟩
    rwa [(ker_eq_iff_exists_closedSubschemePresentation B S hS X D U g I).2
      ⟨R, j, e, hmap, hran⟩]
  · intro h
    obtain ⟨R, j, e, hmap, hran⟩ :=
      (ker_eq_iff_exists_closedSubschemePresentation B S hS X D U g _).1 rfl
    exact ⟨_, R, j, e, h, hmap, hran⟩

/-- On an affine étale chart `U` the kernel of `𝒪_U ⟶ 𝒪_{Z ×_X U}` is the ideal sheaf of the
defining ideal of `Z` at `U`. -/
theorem ker_rep_snd_eq_ofIdealTop_definingIdealAt (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) (U : SmallEtale B S hS X.1)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left)] :
    ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd U.1.hom)).ker =
      Scheme.IdealSheafData.ofIdealTop (definingIdealAt B S hS X Z (op U)) :=
  (Scheme.ker_of_isAffine _).trans
    (congrArg _ (definingIdealAt_eq_ker B S hS X Z U).symm)

/-! ### Condition (3) implies condition (2) -/

/-- If the inverse image of a closed subspace is an effective Cartier divisor on every étale scheme
chart, it is one on a surjective étale scheme chart. -/
theorem hasEffectiveCartierEtaleCover_of_hasEffectiveCartierEtalePullbacks
    (X : AlgebraicSpaces B S hS) (D : ClosedSubspaces B S hS X.1)
    (h : HasEffectiveCartierEtalePullbacks B S hS X D) :
    HasEffectiveCartierEtaleCover B S hS X D := by
  obtain ⟨U, f, hfS, hfE⟩ := X.2.exists_atlas
  have hE := isEtale_of_presheaf_etale B S hS hfE
  exact ⟨U, f, hE, isSurjective_of_presheafSurjective B S hS f hfS, h U f hE⟩

end AlgebraicGeometry.Space

end
