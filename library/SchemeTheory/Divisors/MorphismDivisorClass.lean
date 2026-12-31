/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackAlgebraIso
public import SchemeTheory.Divisors.CanonicalSectionZeroScheme
public import SchemeTheory.Divisors.InvertibleMorphismDivisor

/-!
# The class of the divisor of a morphism of invertible modules

Let $\tau \colon N \to L$ be a morphism of invertible modules on a scheme $X$, and let $V$ be the
closed subscheme of its zeros. If $V$ is an effective Cartier divisor, its class is
$N^{-1} \otimes L$.

## Main definitions

* `AlgebraicGeometry.IsZeroLocus`: $i$ is the scheme of zeros of $\tau$.

## Main results

* `AlgebraicGeometry.nonempty_divisorSheaf_iso_of_isZeroLocus`: $\mathcal{O}_X(V) \cong
  N^{-1} \otimes L$.
* `AlgebraicGeometry.isEffectiveCartierDivisor_ker_of_isZeroLocus`: on an integral scheme the zeros
  of a nonzero morphism are an effective Cartier divisor.
* `AlgebraicGeometry.exists_shortExact_ker_of_isEffectiveCartierDivisor`: the exact sequence
  $0 \to \mathcal{O}_X(-V) \to \mathcal{O}_X \to i_*\mathcal{O}_V \to 0$.

## References

* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite DCAG.Divisors

universe u

namespace AlgebraicGeometry

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable {X V : Scheme.{u}} {N L : X.Modules} (h : HasInverse N) (τ : N ⟶ L)
  [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  (i : V ⟶ X)

omit h [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- If exactly the morphisms along which a section $s$ of an invertible module pulls back to zero
factor through $i$, then $i$ is the scheme of zeros of $s$. -/
theorem zeroScheme_eq_ker_of_factors_iff {M : X.Modules}
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M] (s : Γ(M, ⊤))
    (H : ∀ {T : Scheme.{u}} (f : T ⟶ X),
      pullbackGlobalSections f M s = 0 ↔ ∃ g : T ⟶ V, g ≫ i = f) :
    zeroScheme X M s = i.ker := by
  apply le_antisymm
  · rw [← factorsThrough_ideal_iff_ideal_le_ker,
      ← pullbackSection_eq_zero_iff_factorsThrough_zeroScheme, H]
    exact ⟨𝟙 _, Category.id_comp _⟩
  · obtain ⟨a, ha⟩ := (H _).mp
      ((pullbackSection_eq_zero_iff_factorsThrough_zeroScheme _ _ _ _).mpr
        ⟨𝟙 _, Category.id_comp _⟩)
    conv_rhs => rw [← Scheme.IdealSheafData.ker_subschemeι (zeroScheme X M s), ← ha]
    exact Scheme.Hom.le_ker_comp a i

/-- **The zero locus of a morphism of modules.**  The morphism $i$ represents the condition
$f^*\tau = 0$: the morphisms $f$ with this property are those which factor through $i$. -/
@[expose] def IsZeroLocus {N L : X.Modules} (τ : N ⟶ L) (i : V ⟶ X) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ X),
    (Scheme.Modules.pullback f).map τ = 0 ↔ ∃ g : T ⟶ V, g ≫ i = f

variable (H : IsZeroLocus τ i)
include H

omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- If exactly the morphisms $f$ with $f^*\tau = 0$ factor through $i$, then $i$ is the scheme of
zeros of the section of $\tau$. -/
theorem zeroScheme_homSection_eq_ker
    [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (h.inv ⊗ L : X.Modules)] :
    zeroScheme X (h.inv ⊗ L) ((homSection h τ).eval (op ⊤)) = i.ker :=
  zeroScheme_eq_ker_of_factors_iff i _ fun f ↦
    (pullbackGlobalSections_homSection_eq_zero_iff h τ f).trans (H f)

include h

/-- The scheme of zeros of a morphism of invertible modules is locally principal. -/
theorem isLocallyPrincipal_ker_of_isZeroLocus : IsLocallyPrincipal i.ker := by
  have := isInvertible_hasInverse_inv h
  have := isInvertible_tensor h.inv L
  exact zeroScheme_homSection_eq_ker h τ i H ▸ isLocallyPrincipal_zeroScheme _ _ _

/-- On an integral scheme the zeros of a nonzero morphism of invertible modules are an effective
Cartier divisor. -/
theorem isEffectiveCartierDivisor_ker_of_isZeroLocus [IsIntegral X] (hτ : τ ≠ 0) :
    IsEffectiveCartierDivisor i.ker := by
  have := isInvertible_hasInverse_inv h
  have := isInvertible_tensor h.inv L
  refine zeroScheme_homSection_eq_ker h τ i H ▸
    isEffectiveCartierDivisor_zeroScheme_of_ne_zero _ _ fun h₀ ↦ hτ ?_
  have h₁ := (pullbackGlobalSections_homSection_eq_zero_iff h τ (𝟙 X)).mp
    ((congrArg (pullbackGlobalSections (𝟙 X) _) h₀).trans (map_zero _))
  exact (Functor.map_eq_zero_iff (Scheme.Modules.pullback (𝟙 X))).mp h₁

/-- **The class of the divisor of a morphism.**  If the zeros of $\tau \colon N \to L$ are an
effective Cartier divisor $V$, then $\mathcal{O}_X(V) \cong N^{-1} \otimes L$. -/
theorem nonempty_divisorSheaf_iso_of_isZeroLocus (hV : IsEffectiveCartierDivisor i.ker) :
    Nonempty (divisorSheaf i.ker ≅ h.inv ⊗ L) := by
  have := isInvertible_hasInverse_inv h
  have := isInvertible_tensor h.inv L
  have e := zeroScheme_homSection_eq_ker h τ i H
  rw [← e] at hV ⊢
  obtain ⟨e, -⟩ := existsUnique_invertibleSheafIso_zeroScheme X (h.inv ⊗ L) (homSection h τ)
    ((isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection _ _ _).mp hV)
  exact ⟨e⟩

omit h H in
omit [DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] in
/-- For an effective Cartier divisor $i \colon V \to X$ there is an exact sequence
$0 \to I \to \mathcal{O}_X \to i_*\mathcal{O}_V \to 0$ in which $I$ is the inverse of
$\mathcal{O}_X(V)$. -/
theorem exists_shortExact_ker_of_isEffectiveCartierDivisor [IsClosedImmersion i]
    (hV : IsEffectiveCartierDivisor i.ker) :
    ∃ (I : X.Modules) (_ : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property I)
      (_ : Nonempty (I ⊗ divisorSheaf i.ker ≅ 𝟙_ X.Modules)) (B F : X.Modules)
      (_ : Nonempty (B ≅ 𝟙_ X.Modules))
      (_ : Nonempty (F ≅ (Scheme.Modules.pushforward i).obj (𝟙_ V.Modules)))
      (f : I ⟶ B) (g : B ⟶ F) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact := by
  obtain ⟨h⟩ := (isInvertible_iff_nonempty_hasInverse (divisorSheaf i.ker)).mp inferInstance
  have := isInvertible_hasInverse_inv h
  have hs := (EffectiveCartierDivisor.regularSectionPair ⟨i.ker, hV⟩).regular
  obtain ⟨w, hw⟩ := shortExact_zeroScheme_twist_of_isRegularSection X (divisorSheaf i.ker)
    (canonicalSection' i.ker) hs h.inv
  have hz : zeroScheme X (divisorSheaf i.ker) ((canonicalSection' i.ker).eval (op ⊤)) = i.ker :=
    zeroScheme_canonicalSection i.ker
  obtain ⟨b, hb⟩ := (factorsThrough_ideal_iff_ideal_le_ker (zeroScheme X (divisorSheaf i.ker)
    ((canonicalSection' i.ker).eval (op ⊤))) i).mpr hz.le
  have hk : i.ker ≤ (zeroScheme X (divisorSheaf i.ker)
      ((canonicalSection' i.ker).eval (op ⊤))).subschemeι.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hz]
  obtain ⟨θ⟩ := nonempty_pushforward_pullback_iso_of_factors i _ (IsClosedImmersion.lift_fac i _ hk)
    hb (h.inv ⊗ divisorSheaf i.ker)
  exact ⟨h.inv, inferInstance, ⟨h.isoRight⟩, _, _, ⟨h.isoRight⟩, ⟨θ ≪≫
    (Scheme.Modules.pushforward i).mapIso ((Scheme.Modules.pullback i).mapIso h.isoRight ≪≫
      DCAG.PullbackAlgebra.pullbackUnitIso i.toLRSHom.toShHom)⟩, _, _, w, hw⟩

end AlgebraicGeometry
