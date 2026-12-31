/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtension/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.NonvanishingAffineIntersection.Consumers
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Functions on a nonvanishing locus as ratios of sections

Let `L` be an invertible module on a scheme `X` and `X_s` the nonvanishing locus of a global section
`s` of a positive power of `L`. The surjectivity in [Stacks, Tag 01PW] says that every function on
`X_s` is a ratio of two sections of a power of `L`. Then every basic open of `X_s` is again a
nonvanishing locus, and for an ample `L` the nonvanishing loci form a basis of the topology.

## Main definitions

* `DCAG.SectionExtension.IsSectionRatio`: every function on every `X_s` is a ratio of two sections.

## Main results

* `DCAG.SectionExtension.nonvanishingOpen_inf_eq_basicOpen`: if `t = g • σ` on an open `U ⊆ X_σ`,
  then `X_t ∩ U` is the basic open of `g`.
* `DCAG.SectionExtension.exists_powNonvanishingOpen_eq_basicOpen`: under `IsSectionRatio`, every
  basic open of an `X_s` is an `X_u`.
* `DCAG.SectionExtension.isBasisNonvanishing_of_isSectionRatio`,
  `DCAG.SectionExtension.isBasisAffineNonvanishing_of_isSectionRatio`: under `IsSectionRatio`, for
  an ample `L` the `X_s`, and the affine ones, form a basis of the topology.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01PX](https://stacks.math.columbia.edu/tag/01PX)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [EGA I, Section 6.8]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.Ample DCAG.ModuleStalk DCAG.NonvanishingOpen
open DCAG.AmpleFiniteAvoidance

universe u

namespace DCAG.SectionExtension

/-! ### The nonvanishing locus of a multiple -/

section Ratio

variable {X : Scheme.{u}} {M : X.Modules}

/-- The restriction of a global section of a module to an open. -/
noncomputable abbrev resTop (U : X.Opens) (t : Γ(M, ⊤)) : Γ(M, U) :=
  M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t

variable [IsInvertibleModule X M]

/-- Let `t = g • σ` on an open `U ⊆ X_σ`. A point of `U` is in `X_t` if and only if `g` is a unit
there. -/
theorem mem_nonvanishingLocus_iff_isUnit_of_res_eq (σ t : Γ(M, ⊤)) {U : X.Opens}
    (hU : U ≤ nonvanishingOpen X M σ) {g : Γ(X, U)} (h : resTop U t = g • resTop U σ) {y : X}
    (hy : y ∈ U) :
    y ∈ nonvanishingLocus M t ↔ IsUnit ((X.presheaf.germ U y hy).hom g) := by
  have hg : (M.presheaf.Γgerm y).hom t =
      (X.presheaf.germ U y hy).hom g • (M.presheaf.Γgerm y).hom σ := by
    rw [← TopCat.Presheaf.Γgerm_res_apply (i := homOfLE (le_top : U ≤ ⊤)) M.presheaf y hy t,
      show M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t = g • resTop U σ from h, germ_smul,
      TopCat.Presheaf.Γgerm_res_apply]
  rw [mem_nonvanishingLocus_iff, hg, smul_mem_maximalSmul_iff, not_or, not_not]
  exact and_iff_left (hU hy)

/-- If `t = g • σ` on an open `U ⊆ X_σ`, then `X_t ∩ U` is the basic open of `g`. -/
theorem nonvanishingOpen_inf_eq_basicOpen (σ t : Γ(M, ⊤)) {U : X.Opens}
    (hU : U ≤ nonvanishingOpen X M σ) (g : Γ(X, U)) (h : resTop U t = g • resTop U σ) :
    nonvanishingOpen X M t ⊓ U = X.basicOpen g := by
  have key (y) (hyU : y ∈ U) : y ∈ nonvanishingLocus M t ↔ y ∈ X.basicOpen g :=
    (mem_nonvanishingLocus_iff_isUnit_of_res_eq σ t hU h hyU).trans (X.mem_basicOpen g y hyU).symm
  exact Opens.ext (Set.ext fun y ↦
    (and_congr_left (key y)).trans (and_iff_left_of_imp (X.basicOpen_le g ·)))

end Ratio

/-! ### Intersections of nonvanishing loci -/

section Bridge

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- Every element of degree `n` of the section ring has the nonvanishing locus of a global section
of `L^{⊗ n}`. -/
theorem exists_tensorPow_section_nonvanishingLocus_eq (n : ℕ)
    (a : DCAG.GradedSections.powSections L n) :
    ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      nonvanishingLocus (tensorPowModule X L (n : ℤ)) s = nvLocus L a := by
  have heq : (MonoidalCategory.tensorPow L n : X.Modules) = tensorPowModule X L (n : ℤ) :=
    DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L n
  let e : (MonoidalCategory.tensorPow L n : X.Modules) ≅ tensorPowModule X L (n : ℤ) :=
    eqToIso (C := X.Modules) heq
  exact ⟨e.hom.app ⊤ (DCAG.SectionProduct.globalSection X _ a),
    nonvanishingLocus_congr e (DCAG.SectionProduct.globalSection X _ a)⟩

/-- For sections `s` of `L^{⊗ n}` and `t` of `L^{⊗ p}` there is a section `u` of `L^{⊗ (p + n)}`
with `X_u = X_t ∩ X_s`. -/
theorem exists_powNonvanishingOpen_eq_inf (n p : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (t : Γ(tensorPowModule X L (p : ℤ), ⊤)) :
    ∃ u : Γ(tensorPowModule X L ((p + n : ℕ) : ℤ), ⊤),
      DCAG.AmpleTheory.powNonvanishingOpen X L (p + n) u =
        DCAG.AmpleTheory.powNonvanishingOpen X L p t ⊓
          DCAG.AmpleTheory.powNonvanishingOpen X L n s := by
  obtain ⟨a, ha⟩ := exists_powSections_nvLocus_eq L n s
  obtain ⟨b, hb⟩ := exists_powSections_nvLocus_eq L p t
  obtain ⟨u, hu⟩ := exists_tensorPow_section_nonvanishingLocus_eq L (p + n)
    (DCAG.GradedSections.mul b a)
  refine ⟨u, TopologicalSpace.Opens.ext ?_⟩
  rw [DCAG.AmpleTheory.coe_powNonvanishingOpen, hu, nvLocus_mul, ha, hb, Opens.coe_inf,
    DCAG.AmpleTheory.coe_powNonvanishingOpen, DCAG.AmpleTheory.coe_powNonvanishingOpen]

end Bridge

/-! ### Functions as ratios of sections -/

section Premise

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- For every global section `s` of a positive power of `L` and every function `g` on `X_s` there
are global sections `t` and `σ` of a power of `L` with `X_s ⊆ X_σ` and `t = g • σ` on `X_s`. -/
def IsSectionRatio : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
    ∀ g : Γ(X, DCAG.AmpleTheory.powNonvanishingOpen X L n s),
      ∃ (p : ℕ) (t σ : Γ(tensorPowModule X L (p : ℤ), ⊤)),
        DCAG.AmpleTheory.powNonvanishingOpen X L n s ≤
            DCAG.AmpleTheory.powNonvanishingOpen X L p σ ∧
          resTop (DCAG.AmpleTheory.powNonvanishingOpen X L n s) t =
            g • resTop (DCAG.AmpleTheory.powNonvanishingOpen X L n s) σ

/-- If functions on nonvanishing loci are ratios of sections, then every basic open of an `X_s` is
an `X_u`, for a global section `u` of a positive power of `L`. -/
theorem exists_powNonvanishingOpen_eq_basicOpen (h : IsSectionRatio X L) (n : ℕ) (hn : 1 ≤ n)
    (s : Γ(tensorPowModule X L (n : ℤ), ⊤))
    (g : Γ(X, DCAG.AmpleTheory.powNonvanishingOpen X L n s)) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ u : Γ(tensorPowModule X L (m : ℤ), ⊤),
      DCAG.AmpleTheory.powNonvanishingOpen X L m u = X.basicOpen g := by
  obtain ⟨p, t, σ, hσ, hratio⟩ := h n hn s g
  obtain ⟨u, hu⟩ := exists_powNonvanishingOpen_eq_inf L n p s t
  refine ⟨p + n, by lia, u, ?_⟩
  rw [hu]
  exact nonvanishingOpen_inf_eq_basicOpen σ t hσ g hratio

end Premise

/-! ### Bases of the topology -/

section Clauses

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- Let `L` be ample. If functions on nonvanishing loci are ratios of sections, then the `X_s` form
a basis of the topology ((1) ⇒ (3) of [Stacks, Tag 01Q3]). -/
theorem isBasisNonvanishing_of_isSectionRatio (h : IsSectionRatio X L) (hL : IsAmple X L) :
    DCAG.AmpleTheory.IsBasisNonvanishing X L := by
  intro x U hx
  obtain ⟨n, hn, s, haff, hxs⟩ :=
    DCAG.AmpleTheory.IsAmple.exists_affine_nonvanishingOpen X L hL x
  obtain ⟨g, hgU, hxg⟩ := haff.exists_basicOpen_le (V := U) ⟨x, hx⟩ hxs
  obtain ⟨m, hm, u, hmu⟩ := exists_powNonvanishingOpen_eq_basicOpen X L h n hn s g
  exact ⟨m, hm, u, hmu ▸ hxg, hmu ▸ hgU⟩

/-- Let `L` be ample. If functions on nonvanishing loci are ratios of sections, then the affine
`X_s` form a basis of the topology ((1) ⇒ (4) of [Stacks, Tag 01Q3]). -/
theorem isBasisAffineNonvanishing_of_isSectionRatio (h : IsSectionRatio X L) (hL : IsAmple X L) :
    DCAG.AmpleTheory.IsBasisAffineNonvanishing X L :=
  DCAG.NonvanishingAffineIntersection.isBasisAffineNonvanishing_of_isBasisNonvanishing X L
    (isBasisNonvanishing_of_isSectionRatio X L h hL)

end Clauses

end DCAG.SectionExtension
