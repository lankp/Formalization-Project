/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Defs
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Shift
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.DualizingUniqueness
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Shift
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.StalkMaps.Shift
import SchemeTheory.Divisors.RatCartier.LocalEquation

/-!
# Canonical divisors defined by the same rational section: the choices

Let $h \colon Y \to W$ be a proper birational morphism.  The divisor $K_Y$ defined by the same
rational section as $K_W$ depends on a dualizing complex $\omega$ of `W` and a rational section `s`.

## Main results

* `AlgebraicGeometry.canonicalDivisor_map`: an isomorphism of dualizing complexes does not change
  $K_Y$.
* `AlgebraicGeometry.canonicalDivisor_shift`: a shift does not change $K_Y$.
* `AlgebraicGeometry.canonicalDivisor_smul`: replacing `s` by `f s` changes $K_Y$ by
  $\operatorname{div}(h^*f)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

public section

open CategoryTheory Order
open DCAG.Duality DCAG.ModuleSkyscraper
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

section Cast

private theorem map_cohomologyShiftIso_inv_cast {W : Scheme.{u}}
    (M : quasiCoherentDerivedCategory W) {n a a' : ℤ} {w : W} (d : a = a')
    (e : n + (a' - n) = a') (v : (modulesStalkFunctor W w).obj (cohomologySheaf M.obj a)) :
    (modulesStalkFunctor W w).map (cohomologyShiftIso M e).inv (d ▸ v) =
      congrArg (· - n) d ▸ (modulesStalkFunctor W w).map
        (cohomologyShiftIso M (add_sub_cancel n a)).inv v := by
  subst d
  rfl

private theorem smul_cast {W : Scheme.{u}} {M : DerivedCategory W.Modules} {w : W}
    (c : W.presheaf.stalk w) {a a' : ℤ} (d : a = a')
    (v : (modulesStalkFunctor W w).obj (cohomologySheaf M a)) :
    c • (d ▸ v : (modulesStalkFunctor W w).obj (cohomologySheaf M a')) = d ▸ (c • v) := by
  subst d
  rfl

end Cast

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNoetherian Y] [IsNormal W] [IsNormal Y]
  {ω ω' : quasiCoherentDerivedCategory W}

/-- The naturality of the trace: an isomorphism $\varphi \colon \omega \to \omega'$ and $h^!\varphi$
transport the data which define $K_W$ and $K_Y$, and $K_Y$ does not change. -/
theorem canonicalDivisor_map (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ω'.obj) (s : RationalSection ω.obj)
    (φ : ω ≅ ω') :
    canonicalDivisor h hh hω' (s.map ((ObjectProperty.ι _).mapIso φ)) =
      canonicalDivisor h hh hω s := by
  have hY := isDualizingComplex_properShriek h ω hω
  have hs := (existsUnique_rationalSection_properShriek h hh hω s).choose_spec.1
  refine (canonicalDivisor_eq_of_iso h hh hω' _ ((qcqsTrace h).app ω ≫ φ.hom)
    ((properShriek h).mapIso φ) ((qcqsTrace h).naturality φ.hom).symm hY
    (s.properShriek h hh hω) fun ζ ↦ ?_).symm
  obtain ⟨d, u, hu, hu'⟩ := hs ζ
  refine ⟨d, u, hu, ?_⟩
  refine Eq.trans ?_ (congrArg ((modulesStalkFunctor W (h ζ.1)).map
    ((DerivedCategory.homologyFunctor W.Modules
      (s.degree ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩)).map φ.hom.hom)) hu')
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact congrArg (fun ψ ↦ ConcreteCategory.hom ((modulesStalkFunctor W (h ζ.1)).map ψ) u)
    (Functor.map_comp _ _ _)

/-- The divisor $K_Y$ is the same for $\omega[n]$ and for $\omega$. -/
theorem canonicalDivisor_shift (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (n : ℤ)
    (hω' : IsDualizingComplex (ω⟦n⟧).obj) :
    canonicalDivisor h hh hω' (s.shift n) = canonicalDivisor h hh hω s := by
  obtain ⟨e, he⟩ := exists_iso_properShriek_shift h ω n
  have hY := isDualizingComplex_properShriek h ω hω
  have hs := (existsUnique_rationalSection_properShriek h hh hω s).choose_spec.1
  refine (canonicalDivisor_eq_of_iso h hh hω' (s.shift n) _ e he
    (isDualizingComplex_shiftQCoh hY n) ((s.properShriek h hh hω).shift n) fun ζ ↦ ?_).symm.trans
    (RationalSection.divisor_shift hY n _ _)
  obtain ⟨d, hd⟩ := hs ζ
  refine ⟨congrArg (· - n) d, ?_⟩
  have := hd.shift h (add_sub_cancel n _)
  rwa [map_cohomologyShiftIso_inv_cast _ d (add_sub_cancel n _)] at this

/-- The section `f s` gives the section $(h^*f) s_Y$ on `Y`, and $K_Y$ changes by
$\operatorname{div}(h^*f)$. -/
theorem canonicalDivisor_smul (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (f : W.GenericFunctions)
    (hf : ∀ η, f η ≠ 0) :
    canonicalDivisor h hh hω (s.smul f hf) =
      principalCycle (h.genericPullback hh.isMaximallyDominating f) +
        canonicalDivisor h hh hω s := by
  have hY := isDualizingComplex_properShriek h ω hω
  have hs := (existsUnique_rationalSection_properShriek h hh hω s).choose_spec.1
  have hf' := h.genericPullback_ne_zero hh.isMaximallyDominating hf
  refine Eq.trans ?_ (RationalSection.divisor_smul hY _ hf' (s.properShriek h hh hω))
  refine congrArg (RationalSection.divisor hY) (Eq.symm ?_)
  refine (existsUnique_rationalSection_properShriek h hh hω (s.smul f hf)).choose_spec.2 _
    fun ζ ↦ ?_
  obtain ⟨d, u, hu, hu'⟩ := hs ζ
  refine ⟨d, f ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩ • u, ?_, ?_⟩
  · refine ((pushforwardStalkMap h _ ζ.1 _).hom.map_smul _ u).trans ?_
    exact (congrArg (h.stalkMap ζ.1 (f ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩) • ·) hu).trans
      (smul_cast _ d _)
  · exact (((modulesStalkFunctor W (h ζ.1)).map _).hom.map_smul _ u).trans
      (congrArg (f ⟨h ζ.1, hh.bijOn.mapsTo ζ.2⟩ • ·) hu')

end AlgebraicGeometry
