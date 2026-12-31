/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/CohomologyReesSystemGraded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and proofs.
-/
module

public import SchemeTheory.Divisors.ReesIdealPowerComparison

/-!
# The action of the Rees algebra of the base on graded modules

Let `X` be a scheme over `Spec A`, `I` an ideal of `A` and `ℐ = I 𝒪_X`.  An element `a` of `Iᵏ`
defines a global section of the piece `ℐᵏ` of the Rees algebra `⨁ₙ ℐⁿ`, and hence a morphism
`Mₙ ⟶ Mₙ₊ₖ` for every graded module `M` over this algebra.  For `M = ⨁ₙ ℐⁿℱ` it is the
multiplication by `a` on `ℱ`.

## Main definitions

* `smulSectionsHom`: the morphism `Mₙ ⟶ Mₙ₊ᵢ` of a global section of degree `i`.
* `baseReesSection`: the global section of `ℐᵏ` given by an element of `Iᵏ`.

## Main results

* `smulSectionsHom_reesGradedModule_coe`: the action on `⨁ₙ ℐⁿℱ`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02O8, 0897
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower DCAG.Cohomology.AffineBase

universe u u' v' t' a' m'

namespace SheafOfModules.GradedModule

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t'}}
  {B : SheafOfModules.GradedAlgebra.{t', a'} R}

/-- Multiplication by a global homogeneous section of degree `i` of the algebra, as a morphism
`Mₙ ⟶ Mₙ₊ᵢ` of sheaves of modules. -/
def smulSectionsHom (M : SheafOfModules.GradedModule.{t', a', m'} B) (n i : ℤ)
    (r : (B.piece i).val.sections) : M.piece n ⟶ M.piece (n + i) :=
  ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom ((M.smul n i U).flip (r.eval U))
      naturality := by
        intro U V f
        apply AddCommGrpCat.hom_ext
        ext x
        exact (congrArg (fun z ↦ M.smul n i V (DCAG.restr (M.piece n).val f x) z)
            (DCAG.restr_sections (B.piece i).val r f).symm).trans
          (M.smul_naturality n i f x (r.eval U)).symm }
    (fun U b x ↦ M.smul_smul_left n i U b x (r.eval U))⟩

/-- On sections, the morphism of a global section `r` is the multiplication by the values of `r`. -/
@[simp]
theorem smulSectionsHom_app (M : SheafOfModules.GradedModule.{t', a', m'} B) (n i : ℤ)
    (r : (B.piece i).val.sections) (U : Cᵒᵖ) (x : (M.piece n).val.obj U) :
    ((smulSectionsHom M n i r).val.app U) x = M.smul n i U x (r.eval U) :=
  rfl

end SheafOfModules.GradedModule

namespace DCAG.Cohomology.FormalFunctions

attribute [local instance] AlgebraicGeometry.modulesLinear baseSectionsAlgebra
  DCAG.Algebraization.sectionsModuleΓ DCAG.Algebraization.sectionsModuleΓSheaf

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))

/-- The functions on opens given by `a` are compatible with restriction. -/
theorem res_baseRingToSections {U V : X.left.Opens} (h : V ≤ U) (a : A) :
    (X.left.presheaf.map (homOfLE h).op).hom
        (baseRingToSections A X (op U) a : Γ(X.left, U)) =
      (baseRingToSections A X (op V) a : Γ(X.left, V)) := by
  change (X.left.presheaf.map (homOfLE h).op).hom
      ((X.left.presheaf.map (homOfLE (le_top (a := U))).op).hom
        (((Scheme.ΓSpecIso (.of A)).inv ≫ X.hom.appTop).hom a)) = _
  exact (ConcreteCategory.congr_hom (X.left.presheaf.map_comp _ _) _).symm

/-- Over an affine open the function attached to `a ∈ Iᵏ` lies in the `k`-th power of the ideal
that `I · 𝒪_X` cuts out there. -/
theorem baseRingToSections_mem_pow (k : ℕ) {a : A} (ha : a ∈ I ^ k) (V : X.left.affineOpens) :
    (baseRingToSections A X (op V.1) a : Γ(X.left, V.1)) ∈
      ((baseIdealSheaf A I X.hom).ideal V) ^ k := by
  rw [baseIdealSheaf_ideal, ← Ideal.map_pow, ← baseIdeal_pow]
  exact Ideal.mem_map_of_mem _ (mem_baseIdeal A (I ^ k) X.hom ha)

/-- The global function attached to `a : A`, read as a section of `𝒪_X` over `U`. -/
def baseUnitSection (a : A) (U : X.left.Opens) :
    (SheafOfModules.unit X.left.ringCatSheaf).val.obj (op U) :=
  baseRingToSections A X (op U) a

/-- Over an affine open, the function given by `a ∈ Iᵏ` maps to zero in the structure sheaf of the
closed subscheme of `ℐᵏ`. -/
private theorem subschemeι_app_baseRingToSections_eq_zero (k : ℕ) {a : A} (ha : a ∈ I ^ k)
    (V : X.left.affineOpens) :
    (((baseIdealSheaf A I X.hom) ^ k).subschemeι.app V.1).hom
      (baseRingToSections A X (op V.1) a : Γ(X.left, V.1)) = 0 := by
  have hmem : (baseRingToSections A X (op V.1) a : Γ(X.left, V.1)) ∈
      ((baseIdealSheaf A I X.hom) ^ k).ideal V := by
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    exact baseRingToSections_mem_pow I X k ha V
  exact RingHom.mem_ker.mp ((((baseIdealSheaf A I X.hom) ^ k).ker_subschemeι_app V).ge hmem)

/-- The function given by `a ∈ Iᵏ` maps to zero in the structure sheaf of the closed subscheme of
`ℐᵏ`. -/
theorem quotient_baseUnitSection_eq_zero (k : ℕ) {a : A} (ha : a ∈ I ^ k) (U : X.left.Opens) :
    ((SheafOfModules.unitToPushforwardObjUnit
        (((baseIdealSheaf A I X.hom) ^ k).subschemeι.toRingCatSheafHom)).val.app (op U)).hom
      (baseUnitSection X a U) = 0 := by
  let J := (baseIdealSheaf A I X.hom) ^ k
  let q := SheafOfModules.unitToPushforwardObjUnit J.subschemeι.toRingCatSheafHom
  let Q := (SheafOfModules.pushforward J.subschemeι.toRingCatSheafHom).obj
    (SheafOfModules.unit J.subscheme.ringCatSheaf)
  apply TopCat.Presheaf.IsSheaf.section_ext (U := op U) Q.isSheaf
  intro z hz
  obtain ⟨V, ⟨V₀, hV₀, rfl⟩, hzV, hVU⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open hz U.2
  let V : X.left.affineOpens := ⟨V₀, hV₀⟩
  let h : V.1 ≤ U := hVU
  let f := (homOfLE h).op
  have hqV : ((q.val.app (op V.1)).hom) (baseUnitSection X a V.1) = 0 :=
    subschemeι_app_baseRingToSections_eq_zero I X k ha V
  refine ⟨V.1, h, hzV, ?_⟩
  change ConcreteCategory.hom (Q.val.map f)
      (((q.val.app (op U)).hom) (baseUnitSection X a U)) =
    ConcreteCategory.hom (Q.val.map f) 0
  have hunit : ConcreteCategory.hom ((SheafOfModules.unit X.left.ringCatSheaf).val.map f)
      (baseUnitSection X a U) = baseUnitSection X a V.1 :=
    res_baseRingToSections X h a
  have hnat : ConcreteCategory.hom (Q.val.map f)
      (((q.val.app (op U)).hom) (baseUnitSection X a U)) =
      ((q.val.app (op V.1)).hom)
        (ConcreteCategory.hom ((SheafOfModules.unit X.left.ringCatSheaf).val.map f)
          (baseUnitSection X a U)) :=
    (PresheafOfModules.naturality_apply q.val f _).symm
  rw [hnat, hunit, hqV]
  exact (map_zero _).symm

/-- `𝒪_X`, as an object of the category of `𝒪_X`-modules. -/
abbrev unitModule : X.left.Modules := SheafOfModules.unit X.left.ringCatSheaf

/-- The direct image on `X` of the structure sheaf of the closed subscheme of `ℐᵏ`. -/
abbrev baseSubschemeUnit (k : ℕ) : X.left.Modules :=
  (SheafOfModules.pushforward
      (((baseIdealSheaf A I X.hom) ^ k).subschemeι.toRingCatSheafHom)).obj
    (SheafOfModules.unit ((baseIdealSheaf A I X.hom) ^ k).subscheme.ringCatSheaf)

/-- The homomorphism `𝒪_X ⟶ 𝒪_X / ℐᵏ`, whose kernel is the piece of degree `k` of the Rees algebra.
-/
abbrev baseQuotientHom (k : ℕ) : unitModule X ⟶ baseSubschemeUnit I X k :=
  SheafOfModules.unitToPushforwardObjUnit _

/-- The multiplication by `a ∈ Iᵏ` on `𝒪_X` composes to zero with `𝒪_X ⟶ 𝒪_X / ℐᵏ`. -/
theorem baseSmul_comp_quotient_eq_zero (k : ℕ) {a : A} (ha : a ∈ I ^ k) :
    (a • 𝟙 (unitModule X)) ≫ baseQuotientHom I X k = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  change (((baseIdealSheaf A I X.hom) ^ k).subschemeι.app U.unop).hom
      (DCAG.Blowup.ringSectionToGamma (baseRingToSections A X U a) *
        DCAG.Blowup.ringSectionToGamma x) = 0
  rw [map_mul]
  have h0 := quotient_baseUnitSection_eq_zero I X k ha U.unop
  change (((baseIdealSheaf A I X.hom) ^ k).subschemeι.app U.unop).hom
      (DCAG.Blowup.ringSectionToGamma (baseRingToSections A X U a)) = 0 at h0
  rw [h0, zero_mul]

/-- The multiplication by `a ∈ Iᵏ` as a homomorphism `𝒪_X ⟶ ℐᵏ`. -/
def baseReesLift (k : ℕ) (a : A) (ha : a ∈ I ^ k) :
    unitModule X ⟶ DCAG.Blowup.idealPowerKernel (baseIdealSheaf A I X.hom) k :=
  kernel.lift (baseQuotientHom I X k) (a • 𝟙 (unitModule X))
    (baseSmul_comp_quotient_eq_zero I X k ha)

/-- The homomorphism `𝒪_X ⟶ ℐᵏ` of `a`, followed by the inclusion in `𝒪_X`, is the multiplication by
`a`. -/
theorem baseReesLift_comp_ι (k : ℕ) (a : A) (ha : a ∈ I ^ k) :
    baseReesLift I X k a ha ≫ kernel.ι (baseQuotientHom I X k) = a • 𝟙 (unitModule X) :=
  kernel.lift_ι _ _ _

/-- The global section of `ℐᵏ` given by an element of `Iᵏ`. -/
def baseReesSection (k : ℕ) (a : A) (ha : a ∈ I ^ k) :
    (DCAG.Blowup.reesPiece (baseIdealSheaf A I X.hom) (k : ℤ)).val.sections :=
  (DCAG.Blowup.reesPiece (baseIdealSheaf A I X.hom) (k : ℤ)).val.sectionsMk
    (fun U ↦ (baseReesLift I X k a ha).val.app U (DCAG.Blowup.unitOne U.unop))
    (fun {U V} f ↦ ((PresheafOfModules.naturality_apply (baseReesLift I X k a ha).val f
        (DCAG.Blowup.unitOne U.unop)).symm.trans
      (congrArg ((baseReesLift I X k a ha).val.app V)
        (PresheafOfModules.unit_map_one (R := X.left.ringCatSheaf.obj) f))))

/-- The global section of `ℐᵏ` given by `a` is, as a function, `a`. -/
theorem reesPieceAmbient_baseReesSection (k : ℕ) (a : A) (ha : a ∈ I ^ k) (U : X.left.Opens) :
    DCAG.Blowup.reesPieceAmbient (baseIdealSheaf A I X.hom) (k : ℤ) U
        ((baseReesSection I X k a ha).eval (op U)) =
      DCAG.Blowup.ringSectionToGamma (baseRingToSections A X (op U) a) := by
  have h := congrArg (fun φ : unitModule X ⟶ unitModule X ↦
    (φ.val.app (op U)).hom (DCAG.Blowup.unitOne U)) (baseReesLift_comp_ι I X k a ha)
  change DCAG.Blowup.idealPowerKernelAmbient (baseIdealSheaf A I X.hom) k U
      ((baseReesLift I X k a ha).val.app (op U) (DCAG.Blowup.unitOne U)) = _
  refine h.trans ?_
  change DCAG.Blowup.ringSectionToGamma (baseRingToSections A X (op U) a) *
    DCAG.Blowup.ringSectionToGamma (DCAG.Blowup.unitOne U) = _
  change _ * (1 : Γ(X.left, U)) = _
  rw [mul_one]

/-- A section of `ℐᵏ` is determined by its image in the functions on `X`. -/
private theorem eq_of_reesPieceAmbient_eq {k : ℕ} {U : X.left.Opens}
    {x y : (DCAG.Blowup.reesPiece (baseIdealSheaf A I X.hom) (k : ℤ)).val.obj (op U)}
    (h : DCAG.Blowup.reesPieceAmbient (baseIdealSheaf A I X.hom) (k : ℤ) U x =
      DCAG.Blowup.reesPieceAmbient (baseIdealSheaf A I X.hom) (k : ℤ) U y) : x = y :=
  DCAG.Blowup.reesPieceAmbient_injective (baseIdealSheaf A I X.hom) (k : ℤ)
    (Int.natCast_nonneg k) U h

/-- The global section of `ℐᵏ` is additive in `a`. -/
theorem eval_baseReesSection_add (k : ℕ) {a b : A} (ha : a ∈ I ^ k) (hb : b ∈ I ^ k)
    (U : X.left.Opens) :
    (baseReesSection I X k (a + b) (Ideal.add_mem _ ha hb)).eval (op U) =
      (baseReesSection I X k a ha).eval (op U) + (baseReesSection I X k b hb).eval (op U) := by
  refine eq_of_reesPieceAmbient_eq I X ?_
  rw [reesPieceAmbient_baseReesSection, DCAG.Blowup.reesPieceAmbient_add,
    reesPieceAmbient_baseReesSection, reesPieceAmbient_baseReesSection]
  exact congrArg DCAG.Blowup.ringSectionToGamma (map_add (baseRingToSections A X (op U)) a b)

/-- The product of the global sections given by `a ∈ Iᵏ` and `b ∈ Iˡ` is, as a function, `a b`. -/
theorem reesPieceAmbient_reesMultiplication_baseReesSection (k l : ℕ) {a b : A} (ha : a ∈ I ^ k)
    (hb : b ∈ I ^ l) (U : X.left.Opens) :
    DCAG.Blowup.reesPieceAmbient (baseIdealSheaf A I X.hom) ((k : ℤ) + (l : ℤ)) U
        ((DCAG.Blowup.reesMultiplication (baseIdealSheaf A I X.hom) (k : ℤ) (l : ℤ)).app (op U)
          ((baseReesSection I X k a ha).eval (op U))
          ((baseReesSection I X l b hb).eval (op U))) =
      DCAG.Blowup.ringSectionToGamma (baseRingToSections A X (op U) (a * b)) := by
  rw [DCAG.Blowup.reesMultiplication_ambient, reesPieceAmbient_baseReesSection,
    reesPieceAmbient_baseReesSection]
  exact (congrArg DCAG.Blowup.ringSectionToGamma
    (map_mul (baseRingToSections A X (op U)) a b)).symm

/-- The global section given by `1` is the unit of the Rees algebra. -/
theorem eval_baseReesSection_one (U : X.left.Opens) :
    (baseReesSection I X 0 1 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)).eval
        (op U) =
      (DCAG.Blowup.reesUnit (baseIdealSheaf A I X.hom)).eval (op U) := by
  refine eq_of_reesPieceAmbient_eq I X ?_
  rw [reesPieceAmbient_baseReesSection]
  exact (congrArg DCAG.Blowup.ringSectionToGamma
      (map_one (baseRingToSections A X (op U)))).trans
    (DCAG.Blowup.reesUnit_ambient (baseIdealSheaf A I X.hom) (op U)).symm

section Bridge

variable (F : X.left.Modules)

/-- On sections of `ℱ`, the morphism `ℐⁿℱ ⟶ ℐᵐℱ` of `a` is the multiplication by `a`. -/
theorem idealPowerSmul_coe {k n m : ℕ} (hm : m ≤ k + n) (a : A) (ha : a ∈ I ^ k)
    (U : (Opens X.left)ᵒᵖ) (x : (idealPowerMod I X F n).val.obj U) :
    (((idealPowerSmul I X F hm a ha).val.app U) x).1 =
      baseRingToSections A X U a • (x.1 : F.val.obj U) :=
  apply_congr X (idealPowerSmul_comp_ι I X F hm a ha) U x

/-- The action of `a ∈ Iᵏ` on `⨁ₙ ℐⁿℱ` is the multiplication by `a` on sections of `ℱ`. -/
theorem smulSectionsHom_reesGradedModule_coe (k n : ℕ) (a : A) (ha : a ∈ I ^ k)
    (U : (Opens X.left)ᵒᵖ)
    (x : ((DCAG.Blowup.reesGradedModule (baseIdealSheaf A I X.hom) F).piece (n : ℤ)).val.obj U) :
    (((SheafOfModules.GradedModule.smulSectionsHom
          (DCAG.Blowup.reesGradedModule (baseIdealSheaf A I X.hom) F) (n : ℤ) (k : ℤ)
          (baseReesSection I X k a ha)).val.app U) x).1 =
      baseRingToSections A X U a • (x.1 : F.val.obj U) := by
  have h : (((SheafOfModules.GradedModule.smulSectionsHom
          (DCAG.Blowup.reesGradedModule (baseIdealSheaf A I X.hom) F) (n : ℤ) (k : ℤ)
          (baseReesSection I X k a ha)).val.app U) x).1 =
      DCAG.Blowup.reesPieceAmbient (baseIdealSheaf A I X.hom) (k : ℤ) U.unop
        ((baseReesSection I X k a ha).eval U) • (x.1 : F.val.obj U) := rfl
  exact h.trans (congrArg (· • (x.1 : F.val.obj U)) (reesPieceAmbient_baseReesSection I X k a ha _))

/-- The piece of degree `n` of `⨁ₙ ℐⁿℱ` is the `n`th term of the filtration of `ℱ` by powers of `ℐ`.
-/
theorem reesMultiple_natCast_eq_idealPowerSub (n : ℕ) :
    DCAG.Blowup.reesMultiple (baseIdealSheaf A I X.hom) (n : ℤ) F = idealPowerSub I X F n :=
  DCAG.Blowup.reesMultiple_eq_idealPowerMultiple (baseIdealSheaf A I X.hom) F n

/-- The isomorphism between two equal submodules. -/
def submoduleCast {P Q : F.Submodule} (e : P = Q) :
    (P.toSheafOfModules : X.left.Modules) ⟶ (Q.toSheafOfModules : X.left.Modules) :=
  eqToHom (congrArg (fun N : F.Submodule ↦ (N.toSheafOfModules : X.left.Modules)) e)

/-- The isomorphism between two equal submodules is the identity on sections. -/
@[simp]
theorem submoduleCast_coe {P Q : F.Submodule} (e : P = Q) (U : (Opens X.left)ᵒᵖ)
    (y : (P.toSheafOfModules).val.obj U) :
    (((submoduleCast X F e).val.app U) y).1 = (y.1 : F.val.obj U) := by
  subst e
  rfl

end Bridge

end DCAG.Cohomology.FormalFunctions
