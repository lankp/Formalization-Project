/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Projective/ProjectiveOverAmpleBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.SymmetricSituation.DegreeOnePiece
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Locality
public import SchemeTheory.Divisors.ClosedSubschemeProjQuotient.Saturation
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.ClosedSubscheme
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymSurjective
public import SchemeTheory.Schemes.AffinePreimageGluing

/-!
# Projective morphisms to a scheme with an ample invertible sheaf

Let `S` be a scheme with an ample invertible module. The following conditions on `f : X ⟶ S` are
equivalent (Tag 0B45):

1. `f` is projective: `X` is a closed subscheme of `𝐏(ℰ)` for a quasi-coherent `ℰ` of finite type;
2. `f` is H-projective: `X` is a closed subscheme of a projective space over `S`;
3. `f` is proper and quasi-projective;
4. `f` is proper and H-quasi-projective;
5. `f` is proper and `X` has an ample invertible module;
6. `f` is proper and `X` has an `f`-ample invertible module;
7. `f` is proper and `X` has an `f`-very ample invertible module.

The proof shows (1) ⟹ (7) ⟹ (3) ⟹ (4) ⟹ (2) ⟹ (1), then (3) ⟺ (5) and (3) ⟺ (6). The module in (7)
is the restriction of `𝒪(1)` from `𝐏(ℰ)`.

## Main results

* `AlgebraicGeometry.isProjective_tfae_seven_of_exists_isAmple`: the equivalence.

## References

* [Stacks Project, Lemma 37.50.1 (Tag 0B45)](https://stacks.math.columbia.edu/tag/0B45)
* [Stacks Project, Lemma 37.49.1 (Tag 0B42)](https://stacks.math.columbia.edu/tag/0B42)
* [Stacks Project, Lemma 29.44.13 (Tag 0BCL)](https://stacks.math.columbia.edu/tag/0BCL)
* [Stacks Project, Lemma 29.44.3 (Tag 01W9)](https://stacks.math.columbia.edu/tag/01W9)
* [Stacks Project, Definition 29.39.1 (Tag 01VM)](https://stacks.math.columbia.edu/tag/01VM)
* [Stacks Project, Lemma 29.39.2 (Tag 01VN)](https://stacks.math.columbia.edu/tag/01VN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace AlgebraicGeometry

/-! ### The criteria -/

/-- A proper morphism with a relatively ample invertible module is quasi-projective. -/
private theorem isQuasiProjective_and_isProper_of_isRelativelyAmple {X S : Scheme.{u}}
    (f : X ⟶ S) (hp : IsProper f) (L : X.Modules) (hL : DCAG.Ample.IsInvertibleModule X L)
    (h : letI : DCAG.Ample.IsInvertibleModule X L := hL
      DCAG.RelativeAmple.IsRelativelyAmple f L) :
    IsQuasiProjective f ∧ IsProper f :=
  have := hp
  ⟨⟨⟨inferInstance, inferInstance⟩, L, hL, h⟩, hp⟩

/-- Let `S` be a scheme with an ample invertible module and let `f : X ⟶ S` be a morphism of
schemes. The following are equivalent:

1. `f` is projective;
2. `f` is H-projective;
3. `f` is quasi-projective and proper;
4. `f` is H-quasi-projective and proper;
5. `f` is proper and `X` carries an ample invertible module;
6. `f` is proper and carries an `f`-ample invertible module;
7. `f` is proper and carries an `f`-very ample invertible module.

These are the first seven conditions of Tag 0B45. -/
theorem isProjective_tfae_seven_of_exists_isAmple
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hS : ∃ (M : S.Modules) (hM : DCAG.Ample.IsInvertibleModule S M),
      letI : DCAG.Ample.IsInvertibleModule S M := hM
      DCAG.Ample.IsAmple S M) :
    List.TFAE
      [IsProjective f,
        IsProjectiveMorphism f,
        IsQuasiProjective f ∧ IsProper f,
        IsHQuasiProjective f ∧ IsProper f,
        IsProper f ∧
          ∃ (L : X.Modules) (hL : DCAG.Ample.IsInvertibleModule X L),
            letI : DCAG.Ample.IsInvertibleModule X L := hL
            DCAG.Ample.IsAmple X L,
        IsProper f ∧
          ∃ (L : X.Modules) (hL : DCAG.SheafOfModules.IsInvertible X.presheaf
              X.ringCatSheaf.2 L),
            letI : DCAG.SheafOfModules.IsInvertible X.presheaf
              X.ringCatSheaf.2 L := hL
            DCAG.RelativeAmple.IsRelativelyAmple f L,
        IsProper f ∧
          ∃ (L : X.Modules) (hL : DCAG.Ample.IsInvertibleModule X L),
            letI : DCAG.Ample.IsInvertibleModule X L := hL
            DCAG.VeryAmpleTwist.IsRelativelyVeryAmple f L] := by
  obtain ⟨M, hM, hSample⟩ := hS
  have : DCAG.Ample.IsInvertibleModule S M := hM
  tfae_have 1 → 7 := fun h ↦ ⟨h.isProper, h.exists_isRelativelyVeryAmple⟩
  tfae_have 7 → 3 := by
    rintro ⟨hp, L, hL, hvamp⟩
    have : DCAG.Ample.IsInvertibleModule X L := hL
    exact isQuasiProjective_and_isProper_of_isRelativelyAmple f hp L hL
      (DCAG.RelativeAmple.isRelativelyAmple_of_isRelativelyVeryAmple f L inferInstance hvamp)
  tfae_have 3 → 4 := fun h ↦ ⟨isHQuasiProjective_of_isQuasiProjective f M hSample h.1, h.2⟩
  tfae_have 2 → 1 := IsProjectiveMorphism.isProjective
  tfae_have 2 ↔ 4 := isProjectiveMorphism_iff_isHQuasiProjective_and_isProper
  tfae_have 4 → 3 := fun h ↦ ⟨isQuasiProjective_of_isHQuasiProjective f h.1, h.2⟩
  tfae_have 3 → 5 := fun h ↦ ⟨h.2, exists_isAmple_of_isQuasiProjective f M hSample h.1⟩
  tfae_have 5 → 3 := by
    rintro ⟨hp, hL⟩
    have := hp
    exact ⟨isQuasiProjective_of_isHQuasiProjective f
      (isHQuasiProjective_of_exists_isAmple f inferInstance inferInstance hL), hp⟩
  tfae_have 3 ↔ 6 := by
    refine ⟨fun h ↦ ⟨h.2, h.1.2⟩, ?_⟩
    rintro ⟨hp, L, hL, hamp⟩
    exact isQuasiProjective_and_isProper_of_isRelativelyAmple f hp L hL hamp
  tfae_finish

end AlgebraicGeometry
