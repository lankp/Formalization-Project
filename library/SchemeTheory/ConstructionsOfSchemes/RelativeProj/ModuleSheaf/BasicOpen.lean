/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/ModuleSheaf/BasicOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.BasicOpen
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Degreewise
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.SectionModule

/-!
# Sections of a graded module over a basic open

A `DCAG.RelativeProj.Situation` is a scheme `S` with a quasi-coherent commutative graded
algebra `𝒜`.  For an open `U` of `S`, write `𝒜(U)` for its graded ring of sections.  For a graded
module `ℳ` over `𝒜`, write `ℳ(U)` for the graded `𝒜(U)`-module of its sections.  If the pieces of
`ℳ` are quasi-coherent, `W'` is an affine open and `g` a function on it, then `ℳ(W') → ℳ(D(g))` is a
degreewise localization at `g`.

## Main results

* `DCAG.RelativeProj.Situation.isAwayDegreewiseModule_basicOpen`

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DirectSum
open DCAG.GradedLocalization DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.RelativeProj.Situation

variable {s : Situation.{u}} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra)

/-- The image of a function `r` in `𝒜(U)` acts on a homogeneous section `x` of `ℳ` as `r`. -/
theorem sectionRingBaseMap_smul_of (U : s.base.Opens) (n : ℤ)
    (r : s.base.ringCatSheaf.obj.obj (op U)) (x : sectionModulePieces ℳ U n) :
    s.sectionRingBaseMap U r • DirectSum.of (sectionModulePieces ℳ U) n x =
      DirectSum.of (sectionModulePieces ℳ U) n (r • x) := by
  have key : ∀ (d : ℤ) (_ : d = n) (y : (ℳ.piece d).val.obj (op U)),
      y ≍ x → (r • y) ≍ (r • x) := by
    rintro d rfl y hy
    rw [eq_of_heq hy]
  rw [sectionRingBaseMap, (sectionRingStructure s).baseMap_apply,
    sectionModule_of_smul_of ℳ U]
  refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (zero_add n) ?_)
  have hleft : ℳ.smul ((0 : ℕ) : ℤ) n (op U) (r • s.algebra.one.eval (op U)) x =
      r • ℳ.smul ((0 : ℕ) : ℤ) n (op U) (s.algebra.one.eval (op U)) x :=
    ℳ.smul_smul_left _ n (op U) r _ x
  exact (heq_of_eq hleft).trans (key _ (zero_add n) _ (ℳ.one_smul n (op U) x))

/-- A power of the image of a function `r` in `𝒜(U)` acts on a homogeneous section `x` of `ℳ` as the
power of `r`. -/
private theorem sectionRingBaseMap_pow_smul_of (U : s.base.Opens) (n : ℤ)
    (r : s.base.ringCatSheaf.obj.obj (op U)) (k : ℕ) (x : sectionModulePieces ℳ U n) :
    s.sectionRingBaseMap U r ^ k • DirectSum.of (sectionModulePieces ℳ U) n x =
      DirectSum.of (sectionModulePieces ℳ U) n (r ^ k • x) := by
  rw [← map_pow, sectionRingBaseMap_smul_of]

variable [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] {W' : s.base.Opens} (g₀ : Γ(s.base, W'))

/-- Every homogeneous section of `ℳ` over `D(g)` is, up to a power of `g`, the restriction of one
over `W'`. -/
private theorem surj_restrict_module (hW' : IsAffineOpen W') (i : ℤ)
    (y : sectionModule ℳ (s.base.basicOpen g₀))
    (hy : y ∈ sectionModuleGrading ℳ (s.base.basicOpen g₀) i) :
    ∃ (k : ℕ) (x : sectionModule ℳ W'), x ∈ sectionModuleGrading ℳ W' i ∧
      sectionModuleRestrictₛₗ ℳ (s.base.basicOpen_le g₀) x =
        gradedSectionRestriction s (s.base.basicOpen g₀) W' (s.base.basicOpen_le g₀)
            (s.sectionRingBaseMap W' g₀) ^ k • y := by
  obtain ⟨a, rfl⟩ := hy
  let hle := s.base.basicOpen_le g₀
  let := moduleOfLE (ℳ.piece i) hle
  have hloc := isLocalizedModule_restrictₗ (ℳ.piece i) hW' g₀ rfl hle
  obtain ⟨⟨a', ⟨c, k, rfl⟩⟩, hac⟩ :=
    IsLocalizedModule.surj (Submonoid.powers g₀) (restrictₗ (ℳ.piece i) hle) a
  refine ⟨k, DirectSum.of (sectionModulePieces ℳ W') i a', ⟨a', rfl⟩, ?_⟩
  have hbase := gradedSectionRestriction_baseMap s _ W' hle g₀
  rw [sectionModuleRestrictₛₗ_apply, sectionModuleRestrict_of ℳ hle a', hbase,
    sectionRingBaseMap_pow_smul_of ℳ _ i _ k a]
  refine congrArg (DirectSum.of (sectionModulePieces ℳ (s.base.basicOpen g₀)) i) ?_
  have hac2 : (ConcreteCategory.hom (s.base.ringCatSheaf.obj.map (homOfLE hle).op)) (g₀ ^ k) • a =
      (ℳ.piece i).val.map (homOfLE hle).op a' := hac
  exact hac2.symm.trans (congrArg (fun r ↦ r • a)
    (map_pow (ConcreteCategory.hom (s.base.ringCatSheaf.obj.map (homOfLE hle).op)) g₀ k))

/-- A homogeneous section of `ℳ` over `W'` that vanishes on `D(g)` is annihilated by a power of the
image of `g`. -/
private theorem torsion_restrict_module (hW' : IsAffineOpen W') (i : ℤ)
    (x : sectionModule ℳ W') (hx : x ∈ sectionModuleGrading ℳ W' i)
    (hzero : sectionModuleRestrictₛₗ ℳ (s.base.basicOpen_le g₀) x = 0) :
    ∃ k : ℕ, s.sectionRingBaseMap W' g₀ ^ k • x = 0 := by
  obtain ⟨a', rfl⟩ := hx
  let hle := s.base.basicOpen_le g₀
  rw [sectionModuleRestrictₛₗ_apply, sectionModuleRestrict_of ℳ hle a'] at hzero
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero (ℳ.piece i) hW' g₀ a'
    ((DFinsupp.single_eq_zero (β := sectionModulePieces ℳ (s.base.basicOpen g₀))).mp hzero)
  refine ⟨k, ?_⟩
  rw [sectionRingBaseMap_pow_smul_of ℳ W' i g₀ k a']
  exact (congrArg (DirectSum.of (sectionModulePieces ℳ W') i) hk).trans (map_zero _)

/-- The restriction map `ℳ(W') → ℳ(D(g))` is a degreewise localization at the image of `g`. -/
theorem isAwayDegreewiseModule_basicOpen (hW' : IsAffineOpen W') :
    IsAwayDegreewiseModule
      (gradedSectionRestriction s (s.base.basicOpen g₀) W' (s.base.basicOpen_le g₀))
      (sectionModuleGrading ℳ W') (sectionModuleGrading ℳ (s.base.basicOpen g₀))
      (sectionModuleRestrictₛₗ ℳ (s.base.basicOpen_le g₀)) (s.sectionRingBaseMap W' g₀) where
  map_mem _ _ hm := sectionModuleRestrict_mem_grading ℳ (s.base.basicOpen_le g₀) hm
  surj i y hy := surj_restrict_module ℳ g₀ hW' i y hy
  torsion i x hx hzero := torsion_restrict_module ℳ g₀ hW' i x hx hzero

end DCAG.RelativeProj.Situation
