/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedCohomologyLocalization/DegreeZeroNumerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.Locality.DegreeZeroSections
public import SchemeTheory.CohomologyOfSchemes.TwistedCohomologyLocalization.NumeratorCriterion
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.GradedSectionInjective
import all Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TwistSectionRing
import all SchemeTheory.PropertiesOfSchemes.PrincipalOpens.GradedSectionInjective

/-!
# Restriction of twisted sections to a nonvanishing open, in cohomological degree zero

Let `ℒ` be an invertible module on a scheme `X` with a global section `s`, and `ℱ` a quasi-coherent
module.

## Main definitions

* `DCAG.Cohomology.TwistedLocalizationMap.toSection`: the section that corresponds to a class in
  `H⁰(U, 𝒢)`.

## Main results

* `DCAG.Cohomology.TwistedLocalizationMap.restrictKernelTorsion_zero_of_isCompact`: a class in
  `H⁰(A, ℱ ⊗ ℒ^{⊗ n})`, where `A` is quasi-compact, that vanishes on `A ∩ X_s` is killed by a power
  of `s`.
* `DCAG.Cohomology.TwistedLocalizationMap.exists_twistedSection_of_isAffineOpen`: if `A` is affine
  and `ℒ` is trivial on `A`, then every section of `ℱ` over `A ∩ X_s` extends to `A` after
  multiplication by a power of `s`.
* `DCAG.Cohomology.TwistedLocalizationMap.restrictPowerSurjective_zero_of_generator`: the same for
  classes in `H⁰`.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.Cohomology DCAG.SheafOfModules DirectSum
open DCAG.Cohomology.TwistedGradedModule
open DCAG.SheafOfModules.TwistAction

universe u

namespace DCAG.Cohomology.TwistedLocalizationMap

attribute [local instance] DCAG.SheafOfModules.sectionDegreeVAdd

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars TensorSheafification.structureSheaf

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv

variable (s : L.sections) (F : X.Modules)

/-- The definitions `sectionPower` and `powerSectionValue` of the power `s ^ n` agree. -/
theorem sectionPower_eq_powerSectionValue (n : ℕ) :
    sectionPower X L s n = PowerSection.powerSectionValue X L s n := by
  rw [sectionPower, ← DCAG.Cohomology.PowerSection.of_powerSectionValue X L s n,
    DirectSum.of_eq_same]

/-- The composite of the isomorphisms of tensor powers given by two equalities of degrees is that
given by the composite equality. -/
theorem tensorPowerReindex_app_trans {i j k : ℤ} (h₁ : i = j) (h₂ : j = k)
    (U : Opens X.toRingedSpace)
    (z : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L i).val.obj
      (op U)) :
    (TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L
          h₂).hom.val.app (op U)
        ((TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L
          h₁).hom.val.app (op U) z) =
      (TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L
        (h₁.trans h₂)).hom.val.app (op U) z := by
  subst h₁ h₂
  rfl

/-- Multiplication of a section of `ℱ ⊗ ℒ^{⊗ n}` by `s ^ m` is the value of `sectionPowerAction`
followed by `twistedPowerAddIso`. -/
private theorem twistSectionByPower_eq_app (n m : ℕ)
    (U : Opens X.toRingedSpace)
    (a : (twist X L F (n : ℤ)).val.obj (op U)) :
    twistSectionByPower X L F s n m U a =
      ((sectionPowerAction (sectionSiteRing X) (sectionSiteSheaf X) L
            (twist X L F (n : ℤ)) (m : ℤ)
            (globalSectionHom (sectionSiteRing X) (sectionSiteSheaf X) _
              (sectionPower X L s m)) ≫
          (twistedPowerAddIso X L F n m).hom).val.app (op U)) a := by
  have hsp := SectionPower.sectionPowerAction_app (sectionSiteRing X) (sectionSiteSheaf X) L
    (twist X L F (n : ℤ)) (m : ℤ)
    (globalSectionHom (sectionSiteRing X) (sectionSiteSheaf X)
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ))
      (sectionPower X L s m)) (op U) a
  rw [globalSectionHom_app] at hsp
  exact congrArg (fun z ↦ (twistedPowerAddIso X L F n m).hom.val.app (op U) z) hsp.symm

/-- The degree of `s ^ m · ξ` for `ξ` of degree `n`, as the cast of a sum. -/
theorem degree_add_swap (n m : ℕ) : (m : ℤ) + (n : ℤ) = ((n + m : ℕ) : ℤ) := by push_cast; ring

/-- The value of `actionOf` for `s ^ m` on `x ⊗ y` is the tensor of `x` and the product of `s ^ m`
and `y`. -/
private theorem actionOf_reindexTwist_pure (n m : ℕ) (U : Opens X.toRingedSpace)
    (x : F.val.obj (op U))
    (y : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op U)) :
    ((actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (m : ℤ) (n : ℤ)
          (PowerSection.powerSectionValue X L s m) ≫
        reindexTwist X L F (degree_add_swap n m)).val.app (op U))
      (tensorSectionAtOpen X L F U n x y) =
    tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) (op U) F
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L ((n + m : ℕ) : ℤ)) x
      ((TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L
          (degree_add_swap n m)).hom.val.app (op U)
        (tensorPowerMulSectionAt (sectionSiteRing X) (sectionSiteSheaf X) (op U) L (m : ℤ) (n : ℤ)
          ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
            (m : ℤ)).val.map (terminal.from U).op
            (PowerSection.powerSectionValue X L s m)) y)) := by
  have h := twistActionHom_pure (sectionSiteRing X) (sectionSiteSheaf X) L F (m : ℤ) (n : ℤ)
    (globalSectionHom (sectionSiteRing X) (sectionSiteSheaf X)
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ))
      (PowerSection.powerSectionValue X L s m)) (op U) x y
  rw [globalSectionHom_app] at h
  refine (congrArg ((reindexTwist X L F (degree_add_swap n m)).val.app (op U)).hom h).trans ?_
  exact tensorSections_tensorProductIsoAt (sectionSiteRing X) (sectionSiteSheaf X) (op U)
    F F (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L ((m : ℤ) + (n : ℤ)))
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L ((n + m : ℕ) : ℤ))
    (Iso.refl F) (TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L
      (degree_add_swap n m)) x _

/-- The two definitions `sectionPowerAction` and `actionOf` of the multiplication by `s ^ m` agree
on `x ⊗ y`. -/
private theorem sectionPowerAction_twistedPowerAddIso_pure (n m : ℕ)
    (U : Opens X.toRingedSpace) (x : F.val.obj (op U))
    (y : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op U)) :
    ((sectionPowerAction (sectionSiteRing X) (sectionSiteSheaf X) L
            (twist X L F (n : ℤ)) (m : ℤ)
            (globalSectionHom (sectionSiteRing X) (sectionSiteSheaf X) _
              (sectionPower X L s m)) ≫
          (twistedPowerAddIso X L F n m).hom).val.app (op U))
        (tensorSectionAtOpen X L F U n x y) =
      ((actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (m : ℤ) (n : ℤ)
            (PowerSection.powerSectionValue X L s m) ≫
          reindexTwist X L F (degree_add_swap n m)).val.app (op U))
        (tensorSectionAtOpen X L F U n x y) := by
  have hL := (twistSectionByPower_eq_app X L s F n m U
      (tensorSectionAtOpen X L F U n x y)).symm.trans
    (twistSectionByPower_tensorSectionAtOpen X L F s n m U x y)
  rw [hL, sectionPower_eq_powerSectionValue X L s m, actionOf_reindexTwist_pure,
    tensorPowerMulSectionAt_comm (sectionSiteRing X) (sectionSiteSheaf X) (op U) L
      (m : ℤ) (n : ℤ)
      ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)).val.map
        (terminal.from U).op (PowerSection.powerSectionValue X L s m)) y,
    tensorPowerReindex_app_trans]
  rfl

/-- The two definitions `sectionPowerAction` and `actionOf` of the multiplication by `s ^ m`
agree. -/
theorem sectionPowerAction_comp_twistedPowerAddIso (n m : ℕ) :
    sectionPowerAction (sectionSiteRing X) (sectionSiteSheaf X) L
          (twist X L F (n : ℤ)) (m : ℤ)
          (globalSectionHom (sectionSiteRing X) (sectionSiteSheaf X) _
            (sectionPower X L s m)) ≫
        (twistedPowerAddIso X L F n m).hom =
      actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (m : ℤ) (n : ℤ)
          (PowerSection.powerSectionValue X L s m) ≫
        reindexTwist X L F (degree_add_swap n m) :=
  tensorSheaf_hom_ext (sectionSiteRing X) (sectionSiteSheaf X) fun U x y ↦
    sectionPowerAction_twistedPowerAddIso_pure X L s F n m U.unop x y

/-- An isomorphism of modules is injective on sections. -/
private theorem iso_val_app_injective {M N : X.Modules} (e : M ≅ N)
    (U : (Opens X.toRingedSpace)ᵒᵖ)
    {a b : M.val.obj U} (hab : e.hom.val.app U a = e.hom.val.app U b) : a = b := by
  have h1 : (e.hom ≫ e.inv).val.app U a = (e.hom ≫ e.inv).val.app U b :=
    congrArg (e.inv.val.app U) hab
  rwa [e.hom_inv_id] at h1

/-- The section over `U` that corresponds to a class in `H⁰(U, 𝒢)`. It is an abbreviation, so that
`rw` sees the isomorphism `HzeroIso`. -/
abbrev toSection (G : X.Modules) (U : X.Opens)
    (ξ : (Hgroup X.ringCatSheaf U 0 G : Type u)) : G.val.obj (op U) :=
  ConcreteCategory.hom ((HzeroIso X.ringCatSheaf U).hom.app G) ξ

/-- The map `H⁰(U, 𝒢) → Γ(U, 𝒢)` is bijective. -/
theorem bijective_toSection (G : X.Modules) (U : X.Opens) :
    Function.Bijective (toSection X G U) :=
  bijective_Hzero X.ringCatSheaf U G

/-- The map `H⁰(U, 𝒢) → Γ(U, 𝒢)` is natural in the module. -/
theorem toSection_map (U : X.Opens) {G G' : X.Modules} (φ : G ⟶ G')
    (ξ : (Hgroup X.ringCatSheaf U 0 G : Type u)) :
    toSection X G' U (ConcreteCategory.hom ((Hfunctor X.ringCatSheaf U 0).map φ) ξ) =
      φ.val.app (op U) (toSection X G U ξ) :=
  Hzero_map X.ringCatSheaf U φ ξ

/-- The map `H⁰(U, 𝒢) → Γ(U, 𝒢)` commutes with restriction. -/
theorem toSection_Hrestrict {U V : X.Opens} (h : U ≤ V) (G : X.Modules)
    (ξ : (Hgroup X.ringCatSheaf V 0 G : Type u)) :
    toSection X G U (ConcreteCategory.hom (Hrestrict X.ringCatSheaf h 0 G) ξ) =
      G.val.map (homOfLE h).op (toSection X G V ξ) :=
  Hzero_Hrestrict X.ringCatSheaf h G ξ

/-- In degree zero the isomorphism `untwistIso` is multiplication of sections by `s ^ n`. -/
theorem toSection_untwist (U : X.Opens) (n : ℕ)
    (y : (Hgroup X.ringCatSheaf (U ⊓ nonvanishingOpen L s) 0 F : Type u)) :
    toSection X (twist X L F (n : ℤ)) (U ⊓ nonvanishingOpen L s)
        (ConcreteCategory.hom
          (untwistIso X L s F 0 U n).hom y) =
      tensorSectionAtOpen X L F (U ⊓ nonvanishingOpen L s) n
        (toSection X F (U ⊓ nonvanishingOpen L s) y)
        ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)).val.map
          (terminal.from (U ⊓ nonvanishingOpen L s)).op (sectionPower X L s n)) := by
  refine Eq.trans (toSection_map X (U ⊓ nonvanishingOpen L s)
    (sectionPowerAction (sectionSiteRing X) (sectionSiteSheaf X) L F (n : ℤ)
      (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n)) y) ?_
  have hsp := SectionPower.sectionPowerAction_app (sectionSiteRing X) (sectionSiteSheaf X) L F
    (n : ℤ) (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n)
    (op (U ⊓ nonvanishingOpen L s)) (toSection X F (U ⊓ nonvanishingOpen L s) y)
  have hu := unitHom_app_eq_map (sectionSiteRing X) (sectionSiteSheaf X)
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
    (sectionPowerHom (sectionSiteRing X) (sectionSiteSheaf X) L s n)
    (op (U ⊓ nonvanishingOpen L s))
  refine hsp.trans ?_
  rw [sectionPower_eq_powerSectionValue X L s n]
  exact congrArg (tensorSectionAtOpen X L F _ n _) hu

/-- Multiplication of a section of `ℱ ⊗ ℒ^{⊗ n}` by `s ^ m` is the value of `actionOf`. -/
theorem twistSectionByPower_eq_actionOf (n m : ℕ) (U : Opens X.toRingedSpace)
    (a : (twist X L F (n : ℤ)).val.obj (op U)) :
    twistSectionByPower X L F s n m U a =
      (reindexTwist X L F (degree_add_swap n m)).val.app (op U)
        ((actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (m : ℤ) (n : ℤ)
          (PowerSection.powerSectionValue X L s m)).val.app (op U) a) := by
  rw [twistSectionByPower_eq_app X L s F n m U a,
    sectionPowerAction_comp_twistedPowerAddIso X L s F n m]
  rfl

/-- In degree zero the map `restrictTwist` is the restriction of sections to `A ∩ X_s`. -/
private theorem toSection_restrictTwist (A : X.Opens) (n : ℕ)
    (ξ : (Hgroup X.ringCatSheaf A 0 (twist X L F (n : ℤ)) : Type u)) :
    toSection X (twist X L F (n : ℤ)) (A ⊓ nonvanishingOpen L s)
        (ConcreteCategory.hom (restrictTwist X L s F 0 A (n : ℤ)) ξ) =
      (twist X L F (n : ℤ)).val.map
        (homOfLE (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A)).op
        (toSection X (twist X L F (n : ℤ)) A ξ) :=
  toSection_Hrestrict X inf_le_left (twist X L F (n : ℤ)) ξ

/-- Let `A` be a quasi-compact open. A class in `H⁰(A, ℱ ⊗ ℒ^{⊗ n})` that vanishes on `A ∩ X_s` is
killed by a power of `s`. -/
theorem restrictKernelTorsion_zero_of_isCompact [F.IsQuasicoherent] (A : X.Opens)
    (hA : IsCompact (A : Set X)) :
    RestrictKernelTorsion X L s F 0 A := by
  intro n ξ hξ
  have h0 : (twist X L F (n : ℤ)).val.map
      (homOfLE (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A)).op
      (toSection X (twist X L F (n : ℤ)) A ξ) = 0 := by
    rw [← toSection_restrictTwist X L s F A n ξ, hξ]
    exact map_zero _
  obtain ⟨k, hk⟩ := hasTwistedCompactAnnihilation X L F s A hA n
    (toSection X (twist X L F (n : ℤ)) A ξ) 0 (by rw [map_zero]; exact h0)
  have hzero : twistSectionByPower X L F s n k A 0 = 0 := by
    rw [twistSectionByPower_eq_app X L s F n k A 0, map_zero]
  have hkk := (hk k le_rfl).trans hzero
  rw [twistSectionByPower_eq_actionOf X L s F n k A] at hkk
  have hact := iso_val_app_injective X
    (Invertible.tensorProductIso (sectionSiteRing X) (sectionSiteSheaf X) (Iso.refl F)
      (TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L
        (degree_add_swap n k))) (op A)
    (a := (actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (k : ℤ) (n : ℤ)
      (PowerSection.powerSectionValue X L s k)).val.app (op A)
        (toSection X (twist X L F (n : ℤ)) A ξ)) (b := 0)
    (by rw [hkk, map_zero])
  exact ⟨k, (bijective_toSection X (twist X L F ((k : ℤ) + (n : ℤ))) A).1 <|
    (toSection_map X A (actionOf (sectionSiteRing X) (sectionSiteSheaf X) L F (k : ℤ) (n : ℤ)
      (PowerSection.powerSectionValue X L s k)) ξ).trans (hact.trans (map_zero _).symm)⟩

/-- The restriction of a section along `V ≤ V` is the section. -/
private theorem res_self
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    {V : Opens X.toRingedSpace} (h : V ≤ V) (z : M.val.obj (op V)) :
    M.val.map (homOfLE h).op z = z := by
  refine Eq.trans (congrArg (fun φ ↦ M.val.presheaf.map φ z)
    (Subsingleton.elim (homOfLE h).op (𝟙 (op V)))) ?_
  exact congr($(M.val.presheaf.map_id _) z)

/-- Let `A` be an affine open on which `s = r • l`, and let `t` be a section of `ℱ` over an open `W`
that is the basic open of `r`. Then for some `N` the section `t ⊗ s ^ N` extends to a section of
`ℱ ⊗ ℒ^{⊗ N}` over `A`. -/
private theorem exists_twistedSection_of_eq_basicOpen [F.IsQuasicoherent]
    {A W : Opens X.toRingedSpace} (hA : IsAffineOpen A) (r : (sectionSiteRing X).obj (op A))
    (l : L.val.obj (op A)) (hs : s.eval (op A) = r • l) (hW : W = X.basicOpen r) (hWA : W ≤ A)
    (t : F.val.obj (op W)) :
    ∃ (N : ℕ) (a : (twist X L F (N : ℤ)).val.obj (op A)),
      (twist X L F (N : ℤ)).val.map (homOfLE hWA).op a =
        tensorSectionAtOpen X L F W N t
          ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
            (N : ℤ)).val.map (terminal.from W).op (sectionPower X L s N)) := by
  subst hW
  obtain ⟨e, c, hc⟩ := DCAG.ModuleSectionExtension.exists_pow_smul_eq_res F hA r t
  obtain ⟨q, hq⟩ := sectionPower_restrict_dvd_smul X L s A r l hs e
  let P := TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (e : ℤ)
  refine ⟨e, tensorSectionAtOpen X L F A e c q, ?_⟩
  have hsq : P.val.map (terminal.from (X.basicOpen r)).op (sectionPower X L s e) =
      X.presheaf.map (homOfLE hWA).op r ^ e • P.val.map (homOfLE hWA).op q := by
    rw [← res_terminal_comp X P hWA (sectionPower X L s e), hq]
    exact (PresheafOfModules.map_smul P.val (homOfLE hWA).op (r ^ e) q).trans
      (congrArg (· • _) (map_pow (X.presheaf.map (homOfLE hWA).op).hom r e))
  refine (tensorSectionAtOpen_res X L F e hWA c q).trans ?_
  refine (congrArg (fun y ↦ tensorSectionAtOpen X L F (X.basicOpen r) e y
    (P.val.map (homOfLE hWA).op q)) hc.symm).trans ?_
  exact (tensorSectionsAt_smul_comm X F P (op (X.basicOpen r)) _ _ _).trans
    (congrArg (tensorSectionAtOpen X L F (X.basicOpen r) e t) hsq.symm)

/-- Let `A` be an affine open inside an open on which `g` generates `ℒ`, and let `t` be a section of
`ℱ` over `A ∩ X_s`. Then for some `N` the section `t ⊗ s ^ N` extends to a section of `ℱ ⊗ ℒ^{⊗ N}`
over `A`. -/
theorem exists_twistedSection_of_isAffineOpen [F.IsQuasicoherent] {W₀ : Opens X.toRingedSpace}
    (g : GeneratorSections X.toRingedSpace L W₀) {A : Opens X.toRingedSpace}
    (hAaff : IsAffineOpen A) (hAW₀ : A ≤ W₀)
    (t : F.val.obj (op (A ⊓ nonvanishingOpen L s))) :
    ∃ (N : ℕ) (a : (twist X L F (N : ℤ)).val.obj (op A)),
      (twist X L F (N : ℤ)).val.map
          (homOfLE (inf_le_left : A ⊓ nonvanishingOpen L s ≤ A)).op a =
        tensorSectionAtOpen X L F (A ⊓ nonvanishingOpen L s) N t
          ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
            (N : ℤ)).val.map
            (terminal.from (A ⊓ nonvanishingOpen L s)).op (sectionPower X L s N)) := by
  obtain ⟨r, hs, hAr⟩ := exists_scalar_section_inf_eq_basicOpen X L s (generatorRestrict L hAW₀ g)
  exact exists_twistedSection_of_eq_basicOpen X L s F hAaff r (generatorRestrict L hAW₀ g).val hs
    hAr inf_le_left t

/-- Let `A` be an affine open inside an open on which `g` generates `ℒ`. Every class in
`H⁰(A ∩ X_s, ℱ)` extends to `A` after multiplication by a power of `s`. -/
theorem restrictPowerSurjective_zero_of_generator [F.IsQuasicoherent] {W₀ : Opens X.toRingedSpace}
    (g : GeneratorSections X.toRingedSpace L W₀) {A : Opens X.toRingedSpace}
    (hAaff : IsAffineOpen A) (hAW₀ : A ≤ W₀) :
    RestrictPowerSurjective X L s F 0 A := by
  intro y
  obtain ⟨N, a, ha⟩ := exists_twistedSection_of_isAffineOpen X L s F g hAaff hAW₀
    (toSection X F (A ⊓ nonvanishingOpen L s) y)
  obtain ⟨ξ, hξ⟩ := (bijective_toSection X (twist X L F (N : ℤ)) A).2 a
  refine ⟨N, ξ, (bijective_toSection X (twist X L F (N : ℤ)) (A ⊓ nonvanishingOpen L s)).1 ?_⟩
  rw [toSection_untwist X L s F A N y]
  rw [toSection_restrictTwist X L s F A N ξ, hξ]
  exact ha

end DCAG.Cohomology.TwistedLocalizationMap
