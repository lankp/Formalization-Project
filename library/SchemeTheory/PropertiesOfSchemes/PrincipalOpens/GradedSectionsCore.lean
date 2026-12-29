/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/PrincipalOpens/GradedSectionsCore.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import Preliminaries.SheavesOfModules.SchemeModulesSpelling.Basic
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Localization
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic

/-!
# The graded section calculus on a nonvanishing open: shared steps

Let `X` be a scheme, let `L` be an invertible `𝒪_X`-module with global section `s` and let `H`
be an `𝒪_X`-module. The injectivity proofs of
[Stacks, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW) and
[Stacks, Tag 01XQ](https://stacks.math.columbia.edu/tag/01XQ) share two groups of steps, which
are collected here because neither of their files is below the other.

The first group computes the graded action of Tag 01CV on homogeneous elements: the action is the
coherence isomorphism applied to a pure tensor of global sections, so it restricts to zero on an
open as soon as the restricted pure tensor does; a power of `s` restricted to an open where `s`
has a local equation `r` is divisible by the matching power of `r`; raising the exponent only
multiplies by a further power of `s`, so on a quasi-compact space one exponent serves a finite
cover.

The second group is the local geometry of an invertible module: a frame of `L` over an open turns
`s` into `r · l` and identifies `X_s` there with `X.basicOpen r`, the trivializing opens of
Tag 0B8M cover the scheme, and over an open trivializing `P` the restriction of `A ⊗ P` is the
restriction of `A`.

## Main results

* `DCAG.SheafOfModules.sectionModuleAction_restrict_eq_zero_of_smul` and
  `DCAG.SheafOfModules.sectionPower_restrict_dvd_smul`: the graded action vanishes where a
  local equation for `s` annihilates the acted-on section.
* `DCAG.SheafOfModules.exists_scalar_section_of_generator` and
  `DCAG.SheafOfModules.exists_mem_over_iso_unit`: a local equation for `s` in a frame, and the
  triviality of an invertible module near a point.
* `DCAG.SheafOfModules.tensorOverUnitIso`: the restriction of a tensor product with a
  trivialized factor.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01XQ](https://stacks.math.columbia.edu/tag/01XQ)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

namespace DCAG.SheafOfModules

open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace Opposite Limits
open scoped _root_.TensorProduct

universe u

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj' TensorSheafification.structureSheaf
  DCAG.SheafOfModules.Tensor.ringSheaf

section GradedAction

attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

/- The graded section calculus of Tags 01CU, 0B5L and 0B5M states its algebraic structures over
`TensorSheafification.structureSheaf`, which instance search does not match against the structure
sheaf of a scheme; `DCAG.SchemeModulesSpelling` crosses that gap. -/
attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv DCAG.SchemeModulesSpelling.sectionRingGradedRing DCAG.SchemeModulesSpelling.sectionRingGradingGradedRing

open MonoidalCategory DirectSum

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- The section of a tensor product cut out by a pair of sections is natural in the open. -/
theorem tensorSectionsAt_restrict
    (A B : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    {V W : (Opens X.toRingedSpace)ᵒᵖ} (f : V ⟶ W) (m : A.val.obj V) (n : B.val.obj V) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (A)).obj (B))).val.map f
        (tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) V A B m n) =
      tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) W A B
        (A.val.map f m) (B.val.map f n) :=
  (PresheafOfModules.naturality_apply ((Invertible.structureSheafificationAdjunction
    (sectionSiteRing X) (sectionSiteSheaf X)).unit.app (A.val ⊗ B.val)) f
      (m ⊗ₜ[(sectionSiteRing X).obj V] n)).symm

/-- A scalar may be moved from one factor of a sectionwise tensor to the other. -/
theorem tensorSectionsAt_smul_comm
    (A B : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (V : (Opens X.toRingedSpace)ᵒᵖ) (r : (sectionSiteRing X).obj V) (m : A.val.obj V)
    (n : B.val.obj V) :
    tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) V A B (r • m) n =
      tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) V A B m (r • n) :=
  congrArg (((Invertible.structureSheafificationAdjunction (sectionSiteRing X)
    (sectionSiteSheaf X)).unit.app (A.val ⊗ B.val)).app V).hom (TensorProduct.smul_tmul r m n)

/-- Scalars may be pulled out of both factors of a sectionwise tensor. -/
private theorem tensorSectionsAt_smul_smul
    (A B : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (V : (Opens X.toRingedSpace)ᵒᵖ) (r r' : (sectionSiteRing X).obj V) (m : A.val.obj V)
    (n : B.val.obj V) :
    tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) V A B (r • m) (r' • n) =
      (r * r') • tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) V A B m n :=
  (congrArg (((Invertible.structureSheafificationAdjunction (sectionSiteRing X)
    (sectionSiteSheaf X)).unit.app (A.val ⊗ B.val)).app V).hom
      (TensorProduct.smul_tmul_smul r r' m n)).trans (map_smul _ _ _)

variable (H : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))

/-- The coherence isomorphism multiplying two natural-number tensor powers, with the degree
written as a cast of a sum of naturals. This is the isomorphism through which
`DCAG.SheafOfModules.sectionRingMul` is defined. -/
abbrev sectionRingMulIso (n m : ℕ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L (n : ℤ)))).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L (m : ℤ)))) ≅
      TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L ((n + m : ℕ) : ℤ) :=
  TensorPower.coherentMulIso (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ) (m : ℤ) ≪≫
    TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L
      (Int.natCast_add n m).symm

/-- The product of two homogeneous sections is the coherence isomorphism applied to their
sectionwise tensor. -/
theorem sectionRingMul_eq (n m : ℕ)
    (a : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)).val.obj
      (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))))
    (b : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)).val.obj
      (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))) :
    sectionRingMul (sectionSiteRing X) (sectionSiteSheaf X) L n m a b =
      ((sectionRingMulIso X L n m).hom).val.app (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))
        (tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X)
          (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))) _ _ a b) :=
  rfl

/-- The power sections of `s` satisfy `s ^ (n + 1) = s ^ n · s`. -/
theorem sectionPower_succ (s : L.sections) (n : ℕ) :
    sectionPower X L s (n + 1) =
      sectionRingMul (sectionSiteRing X) (sectionSiteSheaf X) L n 1 (sectionPower X L s n)
        ((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val.app
          (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))
          (s.eval (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))))) := by
  have h := pow_succ (homogeneousSection X L s) n
  rw [homogeneousSection_pow_eq_of_sectionPower X L s (n + 1),
    homogeneousSection_pow_eq_of_sectionPower X L s n] at h
  conv_rhs at h => rw [homogeneousSection]
  rw [DirectSum.of_mul_of,
    (chosenRingStructure (sectionSiteRing X) (sectionSiteSheaf X) L).mul_eq] at h
  have hn := congrArg (fun z => z (n + 1)) h
  simpa only [DirectSum.of_eq_same] using hn

/-- The restriction of a product of homogeneous sections to an open is the coherence isomorphism
there applied to the sectionwise tensor of the restrictions. -/
theorem sectionRingMul_restrict (U : Opens X.toRingedSpace) (n m : ℕ)
    (a : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)).val.obj
      (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))))
    (b : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)).val.obj
      (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))) :
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      ((n + m : ℕ) : ℤ)).val.map (terminal.from U).op
        (sectionRingMul (sectionSiteRing X) (sectionSiteSheaf X) L n m a b) =
      (sectionRingMulIso X L n m).hom.val.app (op U)
        (tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) (op U)
          (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
          (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ))
          ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)).val.map
            (terminal.from U).op a)
          ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)).val.map
            (terminal.from U).op b)) := by
  rw [sectionRingMul_eq]
  refine (PresheafOfModules.naturality_apply (sectionRingMulIso X L n m).hom.val
    (terminal.from U).op _).symm.trans ?_
  exact congrArg (((sectionRingMulIso X L n m).hom.val.app (op U)).hom)
    (tensorSectionsAt_restrict X
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ))
      (terminal.from U).op a b)

/-- **Local divisibility of the power sections.** On an open where `s` is `r` times a section of
`L`, the restriction of `s ^ n` is `r ^ n` times a section of `L^{⊗ n}`. -/
theorem sectionPower_restrict_dvd_smul (s : L.sections) (U : Opens X.toRingedSpace)
    (r : (sectionSiteRing X).obj (op U)) (l : L.val.obj (op U))
    (hs : s.eval (op U) = r • l) (n : ℕ) :
    ∃ q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)).val.obj
      (op U),
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)).val.map
        (terminal.from U).op (sectionPower X L s n) = r ^ n • q := by
  induction n with
  | zero =>
    refine ⟨(TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      ((0 : ℕ) : ℤ)).val.map (terminal.from U).op (sectionPower X L s 0), ?_⟩
    rw [_root_.pow_zero, one_smul]
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    have hc1 : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
          ((1 : ℕ) : ℤ)).val.map (terminal.from U).op
          ((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val.app
            (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))
            (s.eval (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))))) =
        r • (TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val.app
          (op U) l := by
      refine Eq.trans (PresheafOfModules.naturality_apply
        (TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val
        (terminal.from U).op
        (s.eval (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))))).symm ?_
      refine Eq.trans (congrArg
        (((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X)
          L).inv.val.app (op U)).hom)
        ((PresheafOfModules.sections_property s (terminal.from U).op).trans hs)) ?_
      exact ((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X)
        L).inv.val.app (op U)).hom.map_smul r l
    refine ⟨((sectionRingMulIso X L n 1).hom).val.app (op U)
      (tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) (op U) _ _ q
        ((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val.app
          (op U) l)), ?_⟩
    rw [sectionPower_succ X L s n, sectionRingMul_restrict, hq, hc1]
    refine Eq.trans (congrArg (((sectionRingMulIso X L n 1).hom.val.app (op U)).hom)
      (tensorSectionsAt_smul_smul X _ _ (op U) _ _ _ _)) ?_
    exact (map_smul _ _ _).trans (congrArg (· • _) (_root_.pow_succ r n).symm)

end GradedAction

section LocalTriviality

attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

/-- The sections of an `𝒪_X`-module over an open form a module over the sections of the
structure sheaf there. Mathlib states this for the abelian-presheaf spelling `Γ(M, U)`, which
instance search does not match against the `ModuleCat`-valued spelling used by the graded section
calculus. -/
@[instance_reducible]
def moduleOfSections {Y : Scheme.{u}} (M : Y.Modules) (V : Y.Opens) :
    Module (Y.presheaf.obj (op V)) (M.val.obj (op V)) :=
  (M.val.obj (op V)).isModule

attribute [local instance] moduleOfSections

/-- **Restriction of a tensor product with a trivialized factor.** Over an open on which `P` is
isomorphic to the structure sheaf, the restriction of `A ⊗ P` is the restriction of `A`. -/
noncomputable def tensorOverUnitIso
    {Y : Scheme.{u}} (A P : Y.Modules) (U : Y.Opens)
    (e : P.over U ≅ _root_.SheafOfModules.unit
      ((structureSheafRing Y.toRingedSpace).over U)) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing Y),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing Y)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf Y))⟩).obj (A)).obj (P))).over U ≅
      A.over U :=
  _root_.AlgebraicGeometry.tensorRestrictionIso Y.toRingedSpace A P U ≪≫
    Invertible.tensorProductIso (Y.toRingedSpace.sheaf.over U).obj
      (Y.ringCatSheaf.over U).property (Iso.refl _) e ≪≫
    Invertible.tensorProductRightUnitor (Y.toRingedSpace.sheaf.over U).obj
      (Y.ringCatSheaf.over U).property (A.over U)

/-- **A local equation for a global section in a frame.** If `g` trivializes `M` over `U`, then
the restriction of `s` to `U` is a multiple `r • g` of the frame, and the basic open of `r` is
contained in the open where `s` does not vanish. -/
lemma exists_scalar_section_of_generator
    {Y : Scheme.{u}}
    (M : _root_.SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    [IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing Y.toRingedSpace).property M]
    (s : M.sections) {U : Opens Y.toRingedSpace}
    (g : GeneratorSections Y.toRingedSpace M U) :
    ∃ (r : (sectionSiteRing Y).obj (op U)) (l : M.val.obj (op U)),
      s.eval (op U) = r • l ∧ Y.basicOpen r ≤ nonvanishingOpen M s := by
  have hbij := g.property U le_rfl
  rw [generator_restrict_self M U g] at hbij
  obtain ⟨r, hr⟩ := hbij.surjective (s.eval (op U))
  refine ⟨r, g.val, hr.symm, fun z hz => ?_⟩
  have hzU : z ∈ U := Y.basicOpen_le r hz
  exact (mem_nonvanishingLocus_iff_isUnit_ringGerm M s g r hr.symm z hzU).mpr
    ((isUnit_ringGerm_iff_mem_basicOpen r z hzU).mpr hz)

/-- **An invertible module on a scheme is trivial near every point**, at the ringed-space
spelling of the structure sheaf: the trivializing opens of Tag 0B8M cover the scheme, so one of
them contains any given point. -/
lemma exists_mem_over_iso_unit
    {Y : Scheme.{u}}
    (M : _root_.SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    [IsInvertible Y.toRingedSpace.presheaf
      (structureSheafRing Y.toRingedSpace).property M] (z : Y) :
    ∃ V : Opens Y.toRingedSpace, z ∈ V ∧ Nonempty (M.over V ≅
      _root_.SheafOfModules.unit
        ((structureSheafRing Y.toRingedSpace).over V)) := by
  obtain ⟨I, V, hV, e⟩ :=
    (Invertible.isLocallyTrivial_of_isInvertible M).exists_trivializing_cover
  have hz : z ∈ ⨆ i, V i := ((Opens.coversTop_iff _ V).mp hV) ▸ Opens.mem_top z
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz
  exact ⟨V i, hi, e i⟩

end LocalTriviality

end DCAG.SheafOfModules

end
