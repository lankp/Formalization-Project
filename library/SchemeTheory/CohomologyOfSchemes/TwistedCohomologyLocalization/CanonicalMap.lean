/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/CanonicalMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.GradedModule
public import Preliminaries.SheavesOfModules.TwistedCohomologyLocalization.Untwisting
public import Preliminaries.SheavesOfModules.TwistedCohomologyLocalization.PowerSectionGradedRing
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import Preliminaries.Tags.StacksAttribute

/-!
# The comparison map of [Stacks, Tag 09MR] and its bijectivity on the nonvanishing open

Let `X` be a scheme, `ℒ` an invertible `𝒪_X`-module, `s ∈ Γ(X, ℒ)` a global section, `ℱ` an
`𝒪_X`-module, `p` a cohomological degree and `U ⊆ X` an open. [Stacks, Tag 09MR] asserts that the
canonical map

`H^p_*(U, ℒ, ℱ)₍s₎ ⟶ H^p(U ∩ X_s, ℱ)`,  `ξ / sⁿ ↦ s^{-n} ξ`

out of the degree-zero localization at `s` of the graded module
`H^p_*(U, ℒ, ℱ) = ⨁_{j ∈ ℤ} H^p(U, ℱ ⊗ ℒ^{⊗ j})` over `Γ_*(X, ℒ) = ⨁_{n ≥ 0} Γ(X, ℒ^{⊗ n})` is an
isomorphism when `U` is quasi-compact and quasi-separated.

This file constructs that map and proves it **bijective whenever `U` is contained in the
nonvanishing open `X_s`**, with no hypothesis on `X`, on `ℱ` or on `p`.

## The map

Every element of `H^p_*(U, ℒ, ℱ)₍s₎` is a fraction `ξ / sⁿ` with `ξ ∈ H^p(U, ℱ ⊗ ℒ^{⊗ n})`. Its
image is `s^{-n} ξ`: restrict `ξ` to `U ∩ X_s` and undo the twist there, which is possible
because multiplication by `sⁿ` is invertible on the cohomology of any open inside `X_s`.

## Main definitions

* `DCAG.Cohomology.TwistedLocalizationMap.untwistIso`: multiplication by `sⁿ` as an isomorphism
  `H^p(U ∩ X_s, ℱ) ≅ H^p(U ∩ X_s, ℱ ⊗ ℒ^{⊗ n})`.

## The case `U ⊆ X_s`

The case `U ⊆ X_s` needs no finiteness hypothesis: no quasi-compactness or quasi-separatedness
of `U`, no quasi-coherence of `ℱ`. It is **not** a vanishing statement: taking `U = X_s` it says
that

`H^p_*(X_s, ℒ, ℱ)₍s₎ ⟶ H^p(X_s, ℱ)`

is an isomorphism on any scheme at all, and neither side is forced to be zero; contrast
`DCAG.Cohomology.TwistedGradedModule.bijective_of_isAffineOpen`, where the conclusion holds
because both sides are trivial. Neither this case nor the quasi-compact quasi-separated case of
the tag subsumes the other.

## Implementation notes

Isomorphy is carried as explicit data, never as an instance: `untwistIso` is a bundled
`CategoryTheory.Iso` rather than an `IsIso` instance, because in these categories instance search
does not recover the sheaf of rings from a morphism's type. For the same reason the cancellation
of an isomorphism against its inverse is done by `inv_comp_eq_inv`, stated for an abstract
isomorphism of abelian groups, rather than by rewriting inside the concrete types.

The degree of `s` in the graded section ring is `1`, so a numerator over the denominator `sⁿ` has
degree `((n * 1 : ℕ) : ℤ)`.

## References

* [Stacks Project, Tag 09MR](https://stacks.math.columbia.edu/tag/09MR)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.Cohomology DCAG.SheafOfModules DirectSum
open DCAG.Cohomology.TwistedGradedModule
open scoped DirectSum

universe u

namespace DCAG.Cohomology.TwistedLocalizationMap

/-! ### Restriction along an equality of opens -/

section Restriction

variable {Y : Type u} [TopologicalSpace Y]
  (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} R)]

/-- **Restriction of cohomology along `le_refl` is the identity.** -/
theorem hrestrict_refl (W : Opens Y) (p : ℕ) (G : SheafOfModules.{u} R) :
    Hrestrict R (le_refl W) p G = 𝟙 (Hgroup R W p G) := by
  have h : secRestrict R (le_refl W) = 𝟙 (secF R W) := by
    unfold secRestrict
    rw [show (homOfLE (le_refl W)).op = 𝟙 (op W) from rfl, CategoryTheory.Functor.map_id]
    rfl
  change (NatTrans.rightDerived (secRestrict R (le_refl W)) p).app G = _
  rw [h, NatTrans.rightDerived_id]
  rfl

/-- **Restriction of cohomology along an equality of opens is an isomorphism.** -/
theorem isIso_hrestrict_of_eq {V W : Opens Y} (h : W ≤ V) (he : W = V) (p : ℕ)
    (G : SheafOfModules.{u} R) : IsIso (Hrestrict R h p G) := by
  subst he
  rw [hrestrict_refl]
  infer_instance

end Restriction

/-! ### The comparison map -/

attribute [local instance] DCAG.SheafOfModules.sectionDegreeVAdd

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

variable (s : L.sections) (F : X.Modules) (p : ℕ) (U : X.Opens)

/-- The part of the open `U` on which `s` does not vanish, `U ∩ X_s`. -/
abbrev nonvanishingPart : X.Opens := U ⊓ nonvanishingOpen L s

/-- **Multiplication by `sⁿ` on the cohomology of `U ∩ X_s`.** -/
def untwist (n : ℕ) :
    Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p F ⟶
      Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p (twist X L F (n : ℤ)) :=
  (Hfunctor X.ringCatSheaf (nonvanishingPart X L s U) p).map
    (sectionPowerAction (sectionSiteRing X) (sectionSiteSheaf X) L F (n : ℤ)
      (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n))

/-- Multiplication by `sⁿ` is an isomorphism on the cohomology of `U ∩ X_s`, which lies inside
the nonvanishing open of `s`. -/
theorem isIso_untwist (n : ℕ) : IsIso (untwist X L s F p U n) :=
  DCAG.Cohomology.Untwisting.isIso_hfunctor_map_sectionPowerAction X L s F n
    (nonvanishingPart X L s U) inf_le_right p

/-- **Multiplication by `sⁿ` as an isomorphism** `H^p(U ∩ X_s, ℱ) ≅ H^p(U ∩ X_s, ℱ ⊗ ℒ^{⊗ n})`.
Its inverse is the map written `s^{-n}` in [Stacks, Tag 09MR]. -/
def untwistIso (n : ℕ) :
    Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p F ≅
      Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p (twist X L F (n : ℤ)) :=
  @asIso _ _ _ _ (untwist X L s F p U n) (isIso_untwist X L s F p U n)

/-- Restriction from `U` to `U ∩ X_s` on the cohomology of the `j`-th twist. -/
abbrev restrictTwist (j : ℤ) :
    Hgroup X.ringCatSheaf U p (twist X L F j) ⟶
      Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p (twist X L F j) :=
  Hrestrict X.ringCatSheaf (inf_le_left (a := U) (b := nonvanishingOpen L s)) p (twist X L F j)

/-- **Multiplying by `s^k` and raising the exponent of the denominator by `k` is multiplying by
`s^{k + n}`.** -/
theorem sectionPowerAction_comp_actionOf_powerSectionValue (k n : ℕ) :
    sectionPowerAction (sectionSiteRing X) (sectionSiteSheaf X) L F (n : ℤ)
        (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n) ≫
      TwistAction.actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (k : ℤ) (n : ℤ)
        (DCAG.Cohomology.PowerSection.powerSectionValue X L s k) =
      sectionPowerAction (sectionSiteRing X) (sectionSiteSheaf X) L F ((k : ℤ) + (n : ℤ))
        (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s (k + n)) := by
  refine Eq.trans (SectionPower.sectionPowerAction_comp_actionOf (sectionSiteRing X)
    (sectionSiteSheaf X) L F (k : ℤ) (n : ℤ)
    (DCAG.Cohomology.PowerSection.powerSectionValue X L s k)
    (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n)) ?_
  refine SectionPower.sectionPowerAction_congr (sectionSiteRing X) (sectionSiteSheaf X) L F _ ?_
  rw [tensorPowerMulHom_apply, globalSectionHom_apply]
  exact (DCAG.Cohomology.PowerSection.powerSectionValue_add X L s k n).symm

end DCAG.Cohomology.TwistedLocalizationMap

end
