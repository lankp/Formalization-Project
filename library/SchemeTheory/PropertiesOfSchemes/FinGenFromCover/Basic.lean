/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FinGenFromCover/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Generation
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# Global generation from a covering by nonvanishing loci

If the nonvanishing loci of finitely many global sections of an invertible module `M` on a scheme
`X` cover `X`, then these sections generate `M` ([Stacks, Tag 01AN]).

## Main definitions

* `DCAG.FinGenFromCover.ringStalkModule`: the stalk of a module, over the stalk of the structure
  sheaf in `RingCat`.

## Main results

* `DCAG.FinGenFromCover.span_eq_top_of_mem_nonvanishingLocus`: a family of global sections of an
  invertible module spans the stalk at `x` if one of them does not vanish at `x`.
* `DCAG.FinGenFromCover.isFinGen_of_nonvanishingCover`: the statement above.

## References

* [Stacks Project, Tag 01AN](https://stacks.math.columbia.edu/tag/01AN)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Ample AlgebraicGeometry.SheafOfModules
open scoped DCAG.ModuleStalk

universe u

namespace DCAG.FinGenFromCover

variable {X : Scheme.{u}}

/-! ### The module structure over the `RingCat` stalk -/

/-- The stalk of a module on a scheme is a module over the stalk of the structure sheaf in
`RingCat`. -/
noncomputable scoped instance ringStalkModule (M : X.Modules) (x : X) :
    Module (TopCat.Presheaf.stalk X.ringCatSheaf.obj x : RingCat)
      (TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :=
  PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier
    (R := X.ringCatSheaf.obj) M.val x

/-- The germ of `r • t` is the germ of `r` in the stalk in `RingCat`, times the germ of `t`. -/
theorem ringStalk_germ_smul (M : X.Modules) (x : X) (U : X.Opens) (hx : x ∈ U)
    (r : Γ(X, U)) (t : Γ(M, U)) :
    (M.presheaf.germ U x hx).hom (r • t) =
      (TopCat.Presheaf.germ X.ringCatSheaf.obj U x hx).hom r •
        (M.presheaf.germ U x hx).hom t :=
  PresheafOfModules.germ_ringCat_smul (R := X.ringCatSheaf.obj) M.val x U hx r t

/-- Every multiple of an element of the stalk `M_x` by an element of `𝒪_{X,x}` is a multiple of it
by an element of the stalk in `RingCat`. -/
theorem exists_ringStalk_smul_eq (M : X.Modules) (x : X)
    (r : X.presheaf.stalk x) (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x) :
    ∃ r' : (TopCat.Presheaf.stalk X.ringCatSheaf.obj x : RingCat), r • m = r' • m := by
  obtain ⟨U, hU, r₀, hr⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf r
  obtain ⟨V, hV, m₀, hm⟩ := TopCat.Presheaf.exists_germ_eq (C := Ab.{u}) M.presheaf m
  have hxW : x ∈ U ⊓ V := ⟨hU, hV⟩
  set r₁ := X.presheaf.map (homOfLE (inf_le_left (a := U) (b := V))).op r₀ with hr₁
  set m₁ := M.presheaf.map (homOfLE (inf_le_right (a := U) (b := V))).op m₀ with hm₁
  have hrW : (X.presheaf.germ (U ⊓ V) x hxW).hom r₁ = r :=
    (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE inf_le_left) x hxW r₀).trans hr
  have hmW : (TopCat.Presheaf.germ (C := Ab.{u}) M.presheaf (U ⊓ V) x hxW).hom m₁ = m :=
    (TopCat.Presheaf.germ_res_apply (C := Ab.{u}) M.presheaf (homOfLE inf_le_right) x hxW
      m₀).trans hm
  refine ⟨(TopCat.Presheaf.germ X.ringCatSheaf.obj (U ⊓ V) x hxW).hom r₁, ?_⟩
  rw [← hrW, ← hmW, ← DCAG.ModuleStalk.germ_smul, ringStalk_germ_smul]

/-! ### Sections that span the stalks -/

/-- The germs at `x` of a family of global sections of an invertible module span the stalk, if one
of the sections does not vanish at `x`. -/
theorem span_eq_top_of_mem_nonvanishingLocus (M : X.Modules) [IsInvertibleModule X M] {I : Type u}
    (t : I → Γ(M, ⊤)) {x : X} {i : I} (hx : x ∈ nonvanishingLocus M (t i)) :
    Submodule.span (R := (TopCat.Presheaf.stalk X.ringCatSheaf.obj x : RingCat))
      (Set.range fun j ↦ (M.presheaf.Γgerm x).hom (t j)) = ⊤ := by
  refine eq_top_iff.mpr fun w _ ↦ ?_
  obtain ⟨r, hr⟩ := DCAG.SectionProduct.exists_smul_Γgerm M (t i) hx w
  obtain ⟨r', hr'⟩ := exists_ringStalk_smul_eq M x r ((M.presheaf.Γgerm x).hom (t i))
  rw [hr, hr']
  exact Submodule.smul_mem _ r' (Submodule.subset_span ⟨i, rfl⟩)

/-- An invertible module on `X` is generated by finitely many global sections if their nonvanishing
loci cover `X`. -/
theorem isFinGen_of_nonvanishingCover (M : X.Modules) [IsInvertibleModule X M] {I : Type u}
    [Finite I] (t : I → Γ(M, ⊤)) (hcov : ∀ x : X, ∃ i, x ∈ nonvanishingLocus M (t i)) :
    DCAG.AmpleEventualGeneration.IsFinGen M := by
  refine ⟨⟨I, fun i ↦ (DCAG.NonvanishingSpelling.sectionsEquiv X M).symm (t i), ?_⟩, ‹_›⟩
  refine (AlgebraicGeometry.generates_iff_stalkwise_generates X.ringCatSheaf M _).mpr fun x ↦ ?_
  obtain ⟨i, hi⟩ := hcov x
  have hval : ∀ j : I,
      ((DCAG.NonvanishingSpelling.sectionsEquiv X M).symm (t j)).eval (op ⊤) = t j :=
    fun j ↦ (DCAG.NonvanishingSpelling.sectionsEquiv X M).apply_symm_apply (t j)
  simp only [hval]
  exact span_eq_top_of_mem_nonvanishingLocus M t hi

end DCAG.FinGenFromCover
