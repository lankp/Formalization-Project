/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleThickeningDevissage/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AmpleSurjectiveThickening.Basic
public import SchemeTheory.CohomologyOfSchemes.MoreMorphisms.ThickeningMorphism.QuasiAffineAscent
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic

/-!
# Lifting sections along thickenings: isomorphisms and composites

Let `i : Z ⟶ X` be a morphism and `L` an invertible module on `X`.  The property
`SectionsLiftAfterPower i L` says that every section of a positive power of `i^* L` with affine
nonvanishing locus has the locus of a section of a positive power of `L`.  It depends only on the
isomorphism class of `L`, holds for isomorphisms, and passes to composites of thickenings.

## Main results

* `DCAG.AmpleThickeningDevissage.sectionsLiftAfterPower_congr`: invariance under isomorphism of `L`.
* `DCAG.AmpleThickeningDevissage.sectionsLiftAfterPower_of_isIso`: the case of an isomorphism.
* `DCAG.AmpleThickeningDevissage.sectionsLiftAfterPower_comp`: composites.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 06AD, 09MS
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.AmpleTheory
open DCAG.AmpleSurjectiveThickening (SectionsLiftAfterPower)
open DCAG.AmpleLocallyClosed (pullbackModule)

universe u

namespace DCAG.AmpleThickeningDevissage

/-! ### Nonvanishing loci and isomorphisms of modules -/

/-- An isomorphism `M ≅ N` of invertible modules preserves the nonvanishing loci of the sections of
the powers. -/
theorem powNonvanishingOpen_tensorPowModuleIsoOfIso {X : Scheme.{u}} {M N : X.Modules}
    [IsInvertibleModule X M] [IsInvertibleModule X N] (e : M ≅ N) (n : ℕ)
    (s : Γ(tensorPowModule X M (n : ℤ), ⊤)) :
    powNonvanishingOpen X N n
        (Scheme.Modules.Hom.app
          (DCAG.RelativeVeryAmple.tensorPowModuleIsoOfIso X M N e n).hom ⊤ s) =
      powNonvanishingOpen X M n s := by
  refine Opens.ext ?_
  rw [coe_powNonvanishingOpen, coe_powNonvanishingOpen,
    nonvanishingLocus_congr (DCAG.RelativeVeryAmple.tensorPowModuleIsoOfIso X M N e n) s]

/-- If `M ≅ N`, then every section of a power of `M` has the nonvanishing locus of a section of the
same power of `N`. -/
private theorem exists_powNonvanishingOpen_eq_of_iso {X : Scheme.{u}} {M N : X.Modules}
    [IsInvertibleModule X M] [IsInvertibleModule X N] (e : M ≅ N) (n : ℕ)
    (s : Γ(tensorPowModule X M (n : ℤ), ⊤)) :
    ∃ s' : Γ(tensorPowModule X N (n : ℤ), ⊤),
      powNonvanishingOpen X N n s' = powNonvanishingOpen X M n s :=
  ⟨_, powNonvanishingOpen_tensorPowModuleIsoOfIso e n s⟩

/-! ### Invariance under isomorphism of the module -/

/-- The property `SectionsLiftAfterPower i L` is invariant under isomorphism of `L`. -/
theorem sectionsLiftAfterPower_congr {Z X : Scheme.{u}} (i : Z ⟶ X) {L L' : X.Modules}
    [IsInvertibleModule X L] [IsInvertibleModule X L'] (e : L ≅ L')
    (h : SectionsLiftAfterPower i L) : SectionsLiftAfterPower i L' := by
  intro n hn t haff
  obtain ⟨t₀, hZ⟩ := exists_powNonvanishingOpen_eq_of_iso
    ((modulePullback i.toLRSHom.toShHom).mapIso e).symm n t
  obtain ⟨m, hm, t', ht'⟩ := h n hn t₀ (by rw [hZ]; exact haff)
  obtain ⟨t'', ht''⟩ := exists_powNonvanishingOpen_eq_of_iso e m t'
  exact ⟨m, hm, t'', by rw [ht'', ht', hZ]⟩

/-! ### Isomorphisms -/

/-- The pullback of a module along the identity is the module. -/
def pullbackModuleIdIso (X : Scheme.{u}) (L : X.Modules) : pullbackModule (𝟙 X) L ≅ L :=
  (DCAG.PullbackPseudofunctor.modulePullbackIdIso X.toRingedSpace).app L

/-- The isomorphism `(k⁻¹)^* k^* L ≅ L`, for an isomorphism `k` of schemes. -/
def pullbackModuleInvIso {Y Y' : Scheme.{u}} (k : Y ⟶ Y') [IsIso k] (L : Y'.Modules) :
    pullbackModule (inv k) (pullbackModule k L) ≅ L :=
  (DCAG.RelativeAmpleBaseChange.pullbackModuleCompIso (inv k) k L).symm ≪≫
    DCAG.RelativeAmpleBaseChange.pullbackModuleCongr (IsIso.inv_hom_id k) L ≪≫
    pullbackModuleIdIso Y' L

/-- An isomorphism `k` satisfies `SectionsLiftAfterPower k L` for every invertible module `L`. -/
theorem sectionsLiftAfterPower_of_isIso {Y Y' : Scheme.{u}} (k : Y ⟶ Y') [IsIso k]
    (L : Y'.Modules) [IsInvertibleModule Y' L] : SectionsLiftAfterPower k L := by
  intro n hn t _
  obtain ⟨s, hs⟩ := exists_powNonvanishingOpen_eq_of_iso (pullbackModuleInvIso k L) n
    (DCAG.NonvanishingPullback.pullbackPowSection (inv k) (pullbackModule k L) n t)
  refine ⟨n, hn, s, ?_⟩
  rw [hs,
    DCAG.AmplePullback.powNonvanishingOpen_pullbackPowSection (inv k) (pullbackModule k L) n t,
    ← Scheme.Hom.comp_preimage, IsIso.hom_inv_id]
  simp

/-! ### Composites -/

/-- Let `a : Z ⟶ W` be a thickening and `b : W ⟶ X` a morphism.  If `a` has the lifting property for
`b^* L` and `b` has it for `L`, then `a ≫ b` has it for `L`. -/
theorem sectionsLiftAfterPower_comp {Z W X : Scheme.{u}} {a : Z ⟶ W} {b : W ⟶ X}
    (ha : DCAG.Thickenings.IsThickening a) (L : X.Modules) [IsInvertibleModule X L]
    (h₁ : SectionsLiftAfterPower a (pullbackModule b L)) (h₂ : SectionsLiftAfterPower b L) :
    SectionsLiftAfterPower (a ≫ b) L := by
  intro n hn t haff
  obtain ⟨t₀, hZ⟩ := exists_powNonvanishingOpen_eq_of_iso
    (DCAG.RelativeAmpleBaseChange.pullbackModuleCompIso a b L) n t
  obtain ⟨m, hm, s, hs⟩ := h₁ n hn t₀ (by rw [hZ]; exact haff)
  have hsaff : IsAffineOpen (powNonvanishingOpen W (pullbackModule b L) m s) :=
    (DCAG.Thickenings.isAffineOpen_iff_isAffineOpen_preimage ha _).mpr
      (by rw [hs, hZ]; exact haff)
  obtain ⟨p, hp, t', ht'⟩ := h₂ m hm s hsaff
  exact ⟨p, hp, t', by rw [Scheme.Hom.comp_preimage, ht', hs, hZ]⟩

end DCAG.AmpleThickeningDevissage
