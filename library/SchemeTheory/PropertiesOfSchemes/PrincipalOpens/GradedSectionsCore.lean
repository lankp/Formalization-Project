/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/PrincipalOpens/GradedSectionsCore.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.SchemeModulesSpelling.Basic
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Localization

/-!
# Products and powers of sections on a nonvanishing open

Let `L` be an invertible module on a scheme `X`, with a global section `s`.

## Main definitions

* `DCAG.SheafOfModules.sectionRingMulIso`: the isomorphism `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}` that
  defines the product of the section ring.
* `DCAG.SheafOfModules.tensorOverUnitIso`: over an open that trivializes `P`, `A ⊗ P` restricts to
  `A`.

## Main results

* `DCAG.SheafOfModules.sectionRingMul_restrict`: the product of the section ring commutes with
  restriction.
* `DCAG.SheafOfModules.sectionPower_restrict_dvd_smul`: if `s = r • l` on `U`, then `s ^ n` is a
  multiple of `r ^ n` on `U`.
* `DCAG.SheafOfModules.exists_scalar_section_of_generator`: the function `r` with `s = r • g` for a
  generator `g` of an invertible module.
* `DCAG.SheafOfModules.exists_mem_over_iso_unit`: an invertible module is trivial near every point.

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

/- Instance search does not match `TensorSheafification.structureSheaf` with the structure sheaf of
a scheme; the instances of `DCAG.SchemeModulesSpelling` do. -/
attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv
  DCAG.SchemeModulesSpelling.sectionRingGradedRing
  DCAG.SchemeModulesSpelling.sectionRingGradingGradedRing

open MonoidalCategory DirectSum

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- The product of two sections commutes with restriction. -/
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

/-- A scalar moves from one factor of a product of sections to the other. -/
theorem tensorSectionsAt_smul_comm
    (A B : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (V : (Opens X.toRingedSpace)ᵒᵖ) (r : (sectionSiteRing X).obj V) (m : A.val.obj V)
    (n : B.val.obj V) :
    tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) V A B (r • m) n =
      tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) V A B m (r • n) :=
  congrArg (((Invertible.structureSheafificationAdjunction (sectionSiteRing X)
    (sectionSiteSheaf X)).unit.app (A.val ⊗ B.val)).app V).hom (TensorProduct.smul_tmul r m n)

/-- The product of `r • m` and `r' • n` is `r * r'` times that of `m` and `n`. -/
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

/-- The isomorphism `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}` that defines the product of the section
ring. It is an abbreviation, so that `rw` sees the coherence isomorphism. -/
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

/-- The product of two homogeneous sections is the image of their tensor under
`sectionRingMulIso`. -/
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

/-- The powers of `s` satisfy `s ^ (n + 1) = s ^ n * s`. -/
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
  have hn := congrArg (fun z ↦ z (n + 1)) h
  simpa only [DirectSum.of_eq_same] using hn

/-- The restriction of a product of homogeneous sections is the image under `sectionRingMulIso` of
the tensor of the restrictions. -/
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

/-- If `s = r • l` on `U`, then the section of `L^{⊗ 1}` given by `s` is `r` times that given by `l`
on `U`. -/
private theorem map_tensorPowerOneIso_inv_eval (s : L.sections) (U : Opens X.toRingedSpace)
    (r : (sectionSiteRing X).obj (op U)) (l : L.val.obj (op U)) (hs : s.eval (op U) = r • l) :
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
        ((1 : ℕ) : ℤ)).val.map (terminal.from U).op
        ((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val.app
          (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))
          (s.eval (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))))) =
      r • (TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val.app
        (op U) l :=
  (PresheafOfModules.naturality_apply
    (TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val
    (terminal.from U).op (s.eval (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace))))).symm.trans
    ((congrArg (((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X)
      L).inv.val.app (op U)).hom)
      ((PresheafOfModules.sections_property s (terminal.from U).op).trans hs)).trans
      (((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X)
        L).inv.val.app (op U)).hom.map_smul r l))

/-- If `s = r • l` on `U`, then `s ^ n` is `r ^ n` times a section of `L^{⊗ n}` on `U`. -/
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
    refine ⟨((sectionRingMulIso X L n 1).hom).val.app (op U)
      (tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) (op U) _ _ q
        ((TensorPower.tensorPowerOneIso (sectionSiteRing X) (sectionSiteSheaf X) L).inv.val.app
          (op U) l)), ?_⟩
    rw [sectionPower_succ X L s n, sectionRingMul_restrict, hq,
      map_tensorPowerOneIso_inv_eval X L s U r l hs]
    refine Eq.trans (congrArg (((sectionRingMulIso X L n 1).hom.val.app (op U)).hom)
      (tensorSectionsAt_smul_smul X _ _ (op U) _ _ _ _)) ?_
    exact (map_smul _ _ _).trans (congrArg (· • _) (_root_.pow_succ r n).symm)

end GradedAction

section LocalTriviality

attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

/-- The module structure over the sections of `𝒪_X` on the sections of a module over an open, for
the sections as an object of `ModuleCat`. -/
@[instance_reducible]
def moduleOfSections {Y : Scheme.{u}} (M : Y.Modules) (V : Y.Opens) :
    Module (Y.presheaf.obj (op V)) (M.val.obj (op V)) :=
  (M.val.obj (op V)).isModule

attribute [local instance] moduleOfSections

/-- Over an open on which `P` is isomorphic to the structure sheaf, the restriction of `A ⊗ P` is
isomorphic to that of `A`. -/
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

/-- If `g` generates the invertible module `M` over `U`, then the restriction of `s` to `U` is
`r • g` for some function `r`, and `s` does not vanish on the basic open of `r`. -/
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
  refine ⟨r, g.val, hr.symm, fun z hz ↦ ?_⟩
  have hzU : z ∈ U := Y.basicOpen_le r hz
  exact (mem_nonvanishingLocus_iff_isUnit_ringGerm M s g r hr.symm z hzU).mpr
    ((isUnit_ringGerm_iff_mem_basicOpen r z hzU).mpr hz)

/-- An invertible module on a scheme is trivial near every point. -/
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
