/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiAffineHullDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Categories.TwoFibreProductOver
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineSourceEtaleDescent
public import SchemeTheory.Descent.AffineHomDescentCocycle

/-!
# Descent of the affine hull of a quasi-affine scheme

Let $S_c \to S_a$ be a surjective flat morphism of affine schemes and $S_v \to S_c$ a quasi-affine
morphism with a descent datum. There is a ring $C$ over $\Gamma(S_a)$, contained in $\Gamma(S_v)$
and invariant under the datum, with $\Gamma(S_v) = \Gamma(S_c) \otimes_{\Gamma(S_a)} C$.

## Main results

* `AlgebraicGeometry.Space.exists_descentHullPushout_of_isPullback`: this statement for a morphism
  of presheaves whose base change to a flat affine covering of an affine scheme is quasi-affine.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 0247](https://stacks.math.columbia.edu/tag/0247)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 01SM](https://stacks.math.columbia.edu/tag/01SM)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CommRingCat

namespace AlgebraicGeometry

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A₀ ⟶ X} {r : A₀ ⟶ yoneda.obj c}

/-- Let `f : X ⟶ Y` be a morphism of presheaves on the big fppf site of `S`, let `a` be affine with
a morphism `h` to `Y`, and let `q : c ⟶ a` be a surjective flat morphism with `c` affine. Assume
that the base change `A₀` of `f` along `yoneda.map q ≫ h` is representable by a quasi-affine
morphism `v ⟶ c`. Then there are an action `s : c ×[a] v ⟶ v` that agrees with the second projection
after composition with `v ⟶ X`, and a ring `C` over `Γ(a)`, contained in `Γ(v)`, such that `Γ(v)` is
the pushout of `Γ(c) ← Γ(a) → C` and `s` and the second projection agree on `C`. -/
theorem exists_descentHullPushout_of_isPullback
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r)
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hc : IsAffine ((BigFppfOver.toScheme B S hS).obj c))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q)) :
    ∃ (v : BigFppfOver B S hS) (w : v ⟶ c) (e : A₀ ≅ yoneda.obj v),
      _root_.AlgebraicGeometry.IsQuasiAffineHom ((BigFppfOver.toScheme B S hS).map w) ∧
      e.hom ≫ yoneda.map w = r ∧
      ∃ (P : BigFppfOver B S hS) (ρ₁ : P ⟶ c) (ρ₂ s : P ⟶ v),
        IsPullback ρ₁ ρ₂ q (w ≫ q) ∧ s ≫ w = ρ₁ ∧
        yoneda.map s ≫ e.inv ≫ m = yoneda.map ρ₂ ≫ e.inv ≫ m ∧
        ∃ (C : CommRingCat.{u}) (k : Γ((BigFppfOver.toScheme B S hS).obj a, ⊤) ⟶ C)
          (p : C ⟶ Γ((BigFppfOver.toScheme B S hS).obj v, ⊤)),
          Function.Injective p.hom ∧
          IsPushout ((BigFppfOver.toScheme B S hS).map q).appTop k
            ((BigFppfOver.toScheme B S hS).map w).appTop p ∧
          p ≫ ((BigFppfOver.toScheme B S hS).map s).appTop
            = p ≫ ((BigFppfOver.toScheme B S hS).map ρ₂).appTop := by
  have hqc : (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u}) ≤
      (@_root_.AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u}) :=
    fun _ _ _ _ ↦ inferInstance
  have hqs' : (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u}) ≤
      (@_root_.AlgebraicGeometry.QuasiSeparated.{u} : MorphismProperty Scheme.{u}) :=
    fun _ _ _ _ ↦ inferInstance
  obtain ⟨v, w, e, hw, hew, P, ρ₁, ρ₂, s, sq', hs₁, hs₂, C, k, p, hp, hps, po⟩ :=
    exists_descentPushout_appTop_of_isPullback hqc hqs' sq hr ha hc hqs hqf
  exact ⟨v, w, e, hw, hew, P, ρ₁, ρ₂, s, sq', hs₁, hs₂, C, k, p, hp, po, hps⟩

end Space

end AlgebraicGeometry
