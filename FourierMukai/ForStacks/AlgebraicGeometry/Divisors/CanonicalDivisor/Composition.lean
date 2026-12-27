/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Defs
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.CodimensionOne
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.StalkMaps.Composition

/-!
# Canonical divisors defined by the same rational section: composites

## Main results

* `AlgebraicGeometry.canonicalDivisor_comp`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (1).
-/

public section

open CategoryTheory
open Stacks.Duality Stacks.ModuleSkyscraper AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y Y' : Scheme.{u}} [IsNoetherian W] [IsNoetherian Y] [IsNoetherian Y'] [IsNormal W]
  [IsNormal Y] [IsNormal Y'] {ω : quasiCoherentDerivedCategory W}

/-- **Lemma 9.10 (1)** (`lem:vanishing-same-section`), composites.

Source statement: "Let $W$ and $\omega^\bullet_W$ be as in Definition 9.9 and $s$ be a rational
section. Consider a proper birational morphism $h\colon Y \to W$ with $Y$ normal.  […] Let $g\colon
Y^\prime \to Y$ be a proper birational morphism with $Y^\prime$ normal.  Denote by $K_{Y^\prime}$
the canonical divisor associated with $h \circ g$, $\omega^\bullet_W$, and $s$.  Then
$K_{Y^\prime}$ is the canonical divisor associated with $g$, the dualizing complex
$h^!\omega^\bullet_W$ of $Y$, and its rational section $s_Y$." -/
@[paper Lan26m "lem:vanishing-same-section" "(1)"]
theorem canonicalDivisor_comp (g : Y' ⟶ Y) (h : Y ⟶ W) [IsProper g] [IsProper h]
    (hg : IsBirational g) (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    canonicalDivisor (g ≫ h) (hg.comp hh) hω s =
      canonicalDivisor g hg (isDualizingComplex_properShriek h ω hω)
        (s.properShriek h hh hω) := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_iso_qcqsTrace_comp g h ω
  have hG := isDualizingComplex_properShriek h ω hω
  refine (canonicalDivisor_eq_of_iso (g ≫ h) (hg.comp hh) hω s
    ((pushforwardQCohComp g h).inv.app _ ≫
      (pushforwardQCoh h).map ((qcqsTrace g).app ((properShriek h).obj ω)) ≫
        (qcqsTrace h).app ω) ψ.symm ?_ (isDualizingComplex_properShriek g _ hG)
          ((s.properShriek h hh hω).properShriek g hg hG) (fun ζ ↦ ?_)).symm
  · rw [hψ, ← Functor.map_comp_assoc, Iso.symm_hom, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  · obtain ⟨d', h'⟩ := (existsUnique_rationalSection_properShriek g hg hG
      (s.properShriek h hh hω)).choose_spec.1 ζ
    obtain ⟨d, h''⟩ := (existsUnique_rationalSection_properShriek h hh hω s).choose_spec.1
      ⟨g ζ.1, hg.bijOn.mapsTo ζ.2⟩
    have hU : h (g ζ.1) ∈ h.isoOpen := mem_isoOpen_of_coheight_le_one h hh
      (AlgebraicGeometry.Scheme.coheight_le_one_of_mem_genericPoints
        (hh.bijOn.mapsTo (hg.bijOn.mapsTo ζ.2)))
    refine ⟨d'.trans d, IsTraceLift.comp g h hU ?_ h''⟩
    have key (n : ℤ) (d' : ((s.properShriek h hh hω).properShriek g hg hG).degree ζ = n)
        (b : (modulesStalkFunctor Y (g ζ.1)).obj (cohomologySheaf ((properShriek h).obj ω).obj n))
        (hb : IsTraceLift g ((qcqsTrace g).app ((properShriek h).obj ω)) ζ.1 n
          (d' ▸ ((s.properShriek h hh hω).properShriek g hg hG).val ζ) b) (m : ℤ) (d : n = m) :
        IsTraceLift g ((qcqsTrace g).app ((properShriek h).obj ω)) ζ.1 m
          (d'.trans d ▸ ((s.properShriek h hh hω).properShriek g hg hG).val ζ) (d ▸ b) := by
      subst d' d
      exact hb
    exact key _ d' _ h' _ d

end AlgebraicGeometry
