/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/CanonicalMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and proofs.
-/
module

public import Preliminaries.SheavesOfModules.TwistedCohomologyLocalization.PowerSectionGradedRing
public import Preliminaries.SheavesOfModules.TwistedCohomologyLocalization.Untwisting
public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.GradedModule
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree

/-!
# Multiplication by powers of a section where it does not vanish

Let `s` be a section of an invertible module `L` on a scheme `X`, and `U` an open.  On `U ∩ X_s` the
multiplication by `sⁿ` is an isomorphism `Hᵖ(U ∩ X_s, F) ≅ Hᵖ(U ∩ X_s, F ⊗ Lⁿ)`.

## Main definitions

* `nonvanishingPart`: the open `U ∩ X_s`.
* `untwistIso`: this isomorphism.
* `restrictTwist`: the restriction `Hᵖ(U, F ⊗ Lʲ) ⟶ Hᵖ(U ∩ X_s, F ⊗ Lʲ)`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 09MR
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

/-- The restriction from an open to itself is the identity on cohomology. -/
theorem hrestrict_refl (W : Opens Y) (p : ℕ) (G : SheafOfModules.{u} R) :
    Hrestrict R (le_refl W) p G = 𝟙 (Hgroup R W p G) := by
  have h : secRestrict R (le_refl W) = 𝟙 (secF R W) :=
    (congrArg (Functor.whiskerLeft _) (CategoryTheory.Functor.map_id _ (op W))).trans
      (Functor.whiskerLeft_id' _)
  exact (congrArg (fun t : secF R W ⟶ secF R W ↦ (NatTrans.rightDerived t p).app G) h).trans
    (NatTrans.congr_app (NatTrans.rightDerived_id (secF R W) p) G)

/-- The restriction between equal opens is an isomorphism on cohomology. -/
theorem isIso_hrestrict_of_eq {V W : Opens Y} (h : W ≤ V) (he : W = V) (p : ℕ)
    (G : SheafOfModules.{u} R) : IsIso (Hrestrict R h p G) := by
  subst he
  rw [hrestrict_refl]
  infer_instance

end Restriction

/-! ### Multiplication by powers of a section -/

attribute [local instance] DCAG.SheafOfModules.sectionDegreeVAdd

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

variable (s : L.sections) (F : X.Modules) (p : ℕ) (U : X.Opens)

/-- The open `U ∩ X_s`. -/
abbrev nonvanishingPart : X.Opens := U ⊓ nonvanishingOpen L s

/-- The multiplication `Hᵖ(U ∩ X_s, F) ⟶ Hᵖ(U ∩ X_s, F ⊗ Lⁿ)` by `sⁿ`. -/
def untwist (n : ℕ) :
    Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p F ⟶
      Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p (twist X L F (n : ℤ)) :=
  (Hfunctor X.ringCatSheaf (nonvanishingPart X L s U) p).map
    (sectionPowerAction (sectionSiteRing X) (sectionSiteSheaf X) L F (n : ℤ)
      (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n))

/-- The multiplication by `sⁿ` is an isomorphism on the cohomology of `U ∩ X_s`. -/
theorem isIso_untwist (n : ℕ) : IsIso (untwist X L s F p U n) :=
  DCAG.Cohomology.Untwisting.isIso_hfunctor_map_sectionPowerAction X L s F n
    (nonvanishingPart X L s U) inf_le_right p

/-- The isomorphism `Hᵖ(U ∩ X_s, F) ≅ Hᵖ(U ∩ X_s, F ⊗ Lⁿ)` given by `sⁿ`. -/
def untwistIso (n : ℕ) :
    Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p F ≅
      Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p (twist X L F (n : ℤ)) :=
  @asIso _ _ _ _ (untwist X L s F p U n) (isIso_untwist X L s F p U n)

/-- The restriction `Hᵖ(U, F ⊗ Lʲ) ⟶ Hᵖ(U ∩ X_s, F ⊗ Lʲ)`. -/
abbrev restrictTwist (j : ℤ) :
    Hgroup X.ringCatSheaf U p (twist X L F j) ⟶
      Hgroup X.ringCatSheaf (nonvanishingPart X L s U) p (twist X L F j) :=
  Hrestrict X.ringCatSheaf (inf_le_left (a := U) (b := nonvanishingOpen L s)) p (twist X L F j)

/-- The multiplication by `sⁿ` followed by that by `sᵏ` is the multiplication by `sᵏ⁺ⁿ`. -/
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
