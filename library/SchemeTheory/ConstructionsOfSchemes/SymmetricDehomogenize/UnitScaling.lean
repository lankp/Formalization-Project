/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricDehomogenize/UnitScaling.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.UnitRescale
public import SchemeTheory.Divisors.SymmetricDehomogenize.Basic

/-!
# Rescaling the trivialization of an invertible quotient

Let `g : X ⟶ T` be a morphism of schemes, `F` a sheaf of modules on `T` and `κ : F ⟶ g_*𝒪_X` a
morphism. `DCAG.SymmetricDehomogenize.dehomogenize` attaches to `κ` a ring homomorphism out of the
graded ring of sections of `Sym F`, hence a morphism to its `Proj`. If `κ` comes from a
trivialization of an invertible quotient of `F`, it is determined up to a unit `w` of `Γ(X, 𝒪_X)`.
Replacing `κ` by `w κ` multiplies the part of degree `d` of the ring homomorphism by `w ^ d`, so the
morphism to `Proj` does not change.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.pushforwardUnitMulBy`: multiplication by a function
  on `X`, as an endomorphism of `g_*𝒪_X`.
* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.pushforwardUnitScale`: multiplication by `w ^ n` in
  degree `n`, as an endomorphism of the graded algebra `g_*𝒪_X`.
* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.globalOfUnitEnd`,
  `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.unitOfUnitIso`: the function of an endomorphism of
  `𝒪_X`, and the unit of an automorphism.

## Main results

* `DCAG.SymmetricDehomogenize.dehomogenize_pow_mul`: the homomorphism of `w κ` is `w ^ d` times that
  of `κ` in degree `d`.
* `DCAG.SymmetricDehomogenize.fromOfGlobalSections_dehomogenize_congr_mulBy`: the two define the
  same morphism to `Proj`.
* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.eq_unitMulBy`: every endomorphism of `𝒪_X` is
  multiplication by a function.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.SymGraded

universe u

namespace DCAG.AlgebraicGeometry.ProjF1Dehomogenization

variable {X T : Scheme.{u}} (g : X ⟶ T)

/-- The identity `(a b) (c d) = (a c) (b d)` in a ring of sections of the structure sheaf. Mathlib's
`mul_mul_mul_comm` needs an instance of commutativity, which these objects of `RingCat` do not
carry. -/
theorem ringCatSheaf_mul_mul_mul_comm (W : X.Opensᵒᵖ)
    (a b c d : X.ringCatSheaf.obj.obj W) : a * b * (c * d) = a * c * (b * d) := by
  rw [mul_assoc a b (c * d), ← mul_assoc b c d, isCommutativeRingSheaf_scheme X W b c,
    mul_assoc c b d, ← mul_assoc a c (b * d)]

/-- The restriction of functions from `X` to `g⁻¹W`. -/
def resPushforward (W : T.Opensᵒᵖ) :
    Γ(X, ⊤) →+* X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ W.unop)) :=
  (X.ringCatSheaf.obj.map (isTerminalTop.from (g ⁻¹ᵁ W.unop)).op).hom

/-- Multiplication by a function `w` on `X`, as an endomorphism of `𝒪_X`. -/
def unitMulBy (w : Γ(X, ⊤)) :
    SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf :=
  (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm
    (DCAG.SheafOfModules.terminalSection X.ringCatSheaf ⊤ isTerminalTop w)

/-- Multiplication by a function `w` on `X`, as an endomorphism of `g_*𝒪_X`. -/
def pushforwardUnitMulBy (w : Γ(X, ⊤)) : pushforwardUnit g ⟶ pushforwardUnit g :=
  (Scheme.Modules.pushforward g).map (unitMulBy w)

/-- On sections over `W`, `pushforwardUnitMulBy g w` is multiplication by the restriction of `w` to
`g⁻¹W`. -/
@[simp]
theorem ofPushforwardUnit_pushforwardUnitMulBy_app (w : Γ(X, ⊤)) (W : T.Opensᵒᵖ)
    (x : (pushforwardUnit g).val.obj W) :
    ofPushforwardUnit g ((pushforwardUnitMulBy g w).val.app W x) =
      ofPushforwardUnit g x * resPushforward g W w :=
  rfl

/-- The identification of the sections of `g_*𝒪_X` over `W` with `Γ(X, g⁻¹W)` is injective. -/
theorem ofPushforwardUnit_injective {W : T.Opensᵒᵖ}
    {a b : (pushforwardUnit g).val.obj W}
    (h : ofPushforwardUnit g a = ofPushforwardUnit g b) : a = b :=
  h

/-- For a unit `w` of `Γ(X, 𝒪_X)`, the endomorphism of the graded algebra `g_*𝒪_X` that is
multiplication by `w ^ n` in degree `n`. -/
def pushforwardUnitScale (w : Γ(X, ⊤)ˣ) :
    SheafOfModules.GradedAlgebra.UnitalHom (pushforwardUnitGradedAlgebra g)
      (pushforwardUnitGradedAlgebra g) where
  app n := pushforwardUnitMulBy g ((w ^ n : Γ(X, ⊤)ˣ) : Γ(X, ⊤))
  map_mul i j W x y := by
    refine ofPushforwardUnit_injective g ?_
    change ofPushforwardUnit g x * ofPushforwardUnit g y *
        resPushforward g W ((w ^ (i + j) : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) =
      ofPushforwardUnit g x * resPushforward g W ((w ^ i : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) *
        (ofPushforwardUnit g y * resPushforward g W ((w ^ j : Γ(X, ⊤)ˣ) : Γ(X, ⊤)))
    rw [zpow_add, Units.val_mul, map_mul, ringCatSheaf_mul_mul_mul_comm]
  map_one W := by
    refine ofPushforwardUnit_injective g ?_
    change ofPushforwardUnit g ((pushforwardUnitOne g).eval W) *
        resPushforward g W ((w ^ (0 : ℤ) : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) =
      ofPushforwardUnit g ((pushforwardUnitOne g).eval W)
    rw [zpow_zero, Units.val_one, map_one, mul_one]

/-- In degree `n`, `pushforwardUnitScale g w` is multiplication by `w ^ n`. -/
@[simp]
theorem pushforwardUnitScale_app (w : Γ(X, ⊤)ˣ) (n : ℤ) :
    (pushforwardUnitScale g w).app n =
      pushforwardUnitMulBy g ((w ^ n : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) :=
  rfl

/-! ### Every endomorphism of `𝒪_X` is multiplication by a global function -/

/-- On sections, `unitMulBy w` is multiplication by the restriction of `w`. -/
@[simp]
theorem ofUnit_unitMulBy_app (w : Γ(X, ⊤)) (V : X.Opensᵒᵖ)
    (x : (SheafOfModules.unit X.ringCatSheaf).val.obj V) :
    ofUnit X.ringCatSheaf ((unitMulBy w).val.app V x) =
      ofUnit X.ringCatSheaf x *
        (X.ringCatSheaf.obj.map (isTerminalTop.from V.unop).op).hom w :=
  rfl

/-- Restriction along the unique morphism `⊤ ⟶ ⊤` is the identity. -/
theorem map_isTerminalTop_from_top (w : Γ(X, ⊤)) :
    (X.ringCatSheaf.obj.map (isTerminalTop.from (⊤ : X.Opens)).op).hom w = w :=
  congr($(X.ringCatSheaf.obj.map_id (op (⊤ : X.Opens))).hom w)

/-- The function by which an endomorphism of `𝒪_X` multiplies: the image of the unit section. -/
def globalOfUnitEnd
    (α : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) : Γ(X, ⊤) :=
  ofUnit X.ringCatSheaf (α.val.app (op ⊤) (toUnit X.ringCatSheaf 1))

/-- Every endomorphism of `𝒪_X` is multiplication by a function on `X`. -/
theorem eq_unitMulBy
    (α : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) :
    α = unitMulBy (globalOfUnitEnd α) := by
  have h : DCAG.SheafOfModules.terminalSection X.ringCatSheaf ⊤ isTerminalTop
        (globalOfUnitEnd α) =
      (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv α := by
    ext V
    exact ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv α).property
      (isTerminalTop.from V.unop).op
  rw [unitMulBy, h, Equiv.symm_apply_apply]

/-- The function of a composite of endomorphisms of `𝒪_X` is the product of the functions. -/
theorem globalOfUnitEnd_comp
    (α β : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) :
    globalOfUnitEnd (α ≫ β) = globalOfUnitEnd α * globalOfUnitEnd β :=
  (congrArg (fun γ : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf ↦
        ofUnit X.ringCatSheaf
          (γ.val.app (op ⊤) (α.val.app (op ⊤) (toUnit X.ringCatSheaf 1))))
      (eq_unitMulBy β)).trans
    ((ofUnit_unitMulBy_app (globalOfUnitEnd β) (op ⊤)
        (α.val.app (op ⊤) (toUnit X.ringCatSheaf 1))).trans
      (congrArg (globalOfUnitEnd α * ·) (map_isTerminalTop_from_top (globalOfUnitEnd β))))

/-- The unit of `Γ(X, 𝒪_X)` by which an automorphism of `𝒪_X` multiplies. -/
def unitOfUnitIso
    (α : SheafOfModules.unit X.ringCatSheaf ≅ SheafOfModules.unit X.ringCatSheaf) :
    Γ(X, ⊤)ˣ where
  val := globalOfUnitEnd α.hom
  inv := globalOfUnitEnd α.inv
  val_inv := (globalOfUnitEnd_comp α.hom α.inv).symm.trans (congrArg globalOfUnitEnd α.hom_inv_id)
  inv_val := (globalOfUnitEnd_comp α.inv α.hom).symm.trans (congrArg globalOfUnitEnd α.inv_hom_id)

/-- The value of the unit `unitOfUnitIso α` is the function of `α`. -/
@[simp]
theorem unitOfUnitIso_val
    (α : SheafOfModules.unit X.ringCatSheaf ≅ SheafOfModules.unit X.ringCatSheaf) :
    ((unitOfUnitIso α : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) = globalOfUnitEnd α.hom :=
  rfl

end DCAG.AlgebraicGeometry.ProjF1Dehomogenization

namespace DCAG.SymmetricDehomogenize

open DCAG.AlgebraicGeometry.ProjF1Dehomogenization

variable {X T : Scheme.{u}} (g : X ⟶ T) (F : T.Modules) (κ : F ⟶ pushforwardUnit g)

/-- The homomorphism of graded algebras of `w κ` is that of `κ` followed by multiplication by
`w ^ n` in degree `n`. -/
theorem gradedHom_comp_pushforwardUnitMulBy (w : Γ(X, ⊤)ˣ) :
    gradedHom g F (κ ≫ pushforwardUnitMulBy g (w : Γ(X, ⊤))) =
      (gradedHom g F κ).comp (pushforwardUnitScale g w) := by
  refine ((isSymmetricAlgebra_symmetricAlgebra T F).isUniversal.desc_unique
    (pushforwardUnitGradedAlgebra g) _
      (pairwiseCommutes_pushforwardUnit g F _) ?_).symm
  have h₁ : (pushforwardUnitScale g w).app 1 = pushforwardUnitMulBy g (w : Γ(X, ⊤)) :=
    congrArg (fun v : Γ(X, ⊤)ˣ ↦ pushforwardUnitMulBy g (v : Γ(X, ⊤))) (zpow_one w)
  change symmetricAlgebraGen T F ≫ (gradedHom g F κ).app 1 ≫ (pushforwardUnitScale g w).app 1 =
    κ ≫ pushforwardUnitMulBy g (w : Γ(X, ⊤))
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (pushforwardUnitScale g w).app 1) (gradedHom_degree_one g F κ))).trans
    (congrArg (κ ≫ ·) h₁)

/-- In degree `n`, the family of maps of `w κ` is `w ^ n` times that of `κ`. -/
theorem datum_toFun_pushforwardUnitMulBy (U : T.Opens) {B : Type u} [CommRing B]
    (φ : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U)) →+* B) (w : Γ(X, ⊤)ˣ) (n : ℕ)
    (x : ((Scheme.Modules.symmetricAlgebra T F).piece (n : ℤ)).val.obj (op U)) :
    (datum g F (κ ≫ pushforwardUnitMulBy g (w : Γ(X, ⊤))) U φ).toFun (n : ℤ) x =
      φ (resPushforward g (op U) (w : Γ(X, ⊤))) ^ n *
        (datum g F κ U φ).toFun (n : ℤ) x := by
  have hg : ((gradedHom g F (κ ≫ pushforwardUnitMulBy g (w : Γ(X, ⊤)))).app
        (n : ℤ)).val.app (op U) x =
      (pushforwardUnitMulBy g ((w ^ (n : ℤ) : Γ(X, ⊤)ˣ) : Γ(X, ⊤))).val.app (op U)
        (((gradedHom g F κ).app (n : ℤ)).val.app (op U) x) :=
    congrArg (fun h : SheafOfModules.GradedAlgebra.UnitalHom
        (Scheme.Modules.symmetricAlgebra T F) (pushforwardUnitGradedAlgebra g) =>
      (h.app (n : ℤ)).val.app (op U) x) (gradedHom_comp_pushforwardUnitMulBy g F κ w)
  have hw : ((w ^ (n : ℤ) : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) = (w : Γ(X, ⊤)) ^ n :=
    (congrArg Units.val (zpow_natCast w n)).trans (Units.val_pow_eq_pow_val w n)
  have hu : resPushforward g (op U) ((w ^ (n : ℤ) : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) =
      resPushforward g (op U) (w : Γ(X, ⊤)) ^ n :=
    (congrArg (resPushforward g (op U)) hw).trans (map_pow _ _ _)
  have key : ofPushforwardUnit g
        ((pushforwardUnitMulBy g ((w ^ (n : ℤ) : Γ(X, ⊤)ˣ) : Γ(X, ⊤))).val.app (op U)
          (((gradedHom g F κ).app (n : ℤ)).val.app (op U) x)) =
      ofPushforwardUnit g (((gradedHom g F κ).app (n : ℤ)).val.app (op U) x) *
        resPushforward g (op U) (w : Γ(X, ⊤)) ^ n :=
    (ofPushforwardUnit_pushforwardUnitMulBy_app g _ (op U) _).trans
      (congrArg (ofPushforwardUnit g (((gradedHom g F κ).app (n : ℤ)).val.app (op U) x) * ·) hu)
  refine ((congrArg (fun z ↦ φ (ofPushforwardUnit g z)) hg).trans (congrArg φ key)).trans ?_
  exact ((map_mul φ _ _).trans
    (congrArg (φ (ofPushforwardUnit g (((gradedHom g F κ).app (n : ℤ)).val.app (op U) x)) * ·)
      (map_pow φ _ _))).trans (mul_comm _ _)

/-- On elements of degree `n`, the ring homomorphism of `w κ` is `w ^ n` times that of `κ`. -/
theorem dehomogenize_pow_mul (U : T.Opens) {B : Type u} [CommRing B]
    (φ : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U)) →+* B) (hqc : IsQuasicoherentPieces F)
    (w : Γ(X, ⊤)ˣ) (n : ℕ) (a : (schemeSheafGradedAlgebra F hqc).sectionRing U)
    (ha : a ∈ (schemeSheafGradedAlgebra F hqc).grading U n) :
    dehomogenize g F (κ ≫ pushforwardUnitMulBy g (w : Γ(X, ⊤))) U φ hqc a =
      φ (resPushforward g (op U) (w : Γ(X, ⊤))) ^ n *
        dehomogenize g F κ U φ hqc a := by
  obtain ⟨x, rfl⟩ := ha
  rw [dehomogenize_of, dehomogenize_of]
  exact datum_toFun_pushforwardUnitMulBy g F κ U φ w n x

/-- The ring homomorphisms of `κ` and `w κ` define the same morphism to `Proj` of the graded ring of
sections of `Sym F`. -/
theorem fromOfGlobalSections_dehomogenize_congr_mulBy (U : T.Opens) {W : Scheme.{u}}
    (φ : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U)) →+* Γ(W, ⊤)) (hqc : IsQuasicoherentPieces F)
    (w : Γ(X, ⊤)ˣ)
    (h : (HomogeneousIdeal.irrelevant
        ((schemeSheafGradedAlgebra F hqc).grading U)).toIdeal.map
      (dehomogenize g F κ U φ hqc) = ⊤)
    (h' : (HomogeneousIdeal.irrelevant
        ((schemeSheafGradedAlgebra F hqc).grading U)).toIdeal.map
      (dehomogenize g F (κ ≫ pushforwardUnitMulBy g (w : Γ(X, ⊤))) U φ hqc) = ⊤) :
    AlgebraicGeometry.Proj.fromOfGlobalSections ((schemeSheafGradedAlgebra F hqc).grading U)
        (dehomogenize g F κ U φ hqc) h =
      AlgebraicGeometry.Proj.fromOfGlobalSections ((schemeSheafGradedAlgebra F hqc).grading U)
        (dehomogenize g F (κ ≫ pushforwardUnitMulBy g (w : Γ(X, ⊤))) U φ hqc) h' := by
  have hinv : ∀ v : Γ(X, ⊤)ˣ, φ (resPushforward g (op U) (v : Γ(X, ⊤))) *
      φ (resPushforward g (op U) ((v⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))) = 1 := by
    intro v
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  exact AlgebraicGeometry.Proj.fromOfGlobalSections_congr_unit _ _ _
    ⟨φ (resPushforward g (op U) (w : Γ(X, ⊤))),
      φ (resPushforward g (op U) ((w⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))), hinv w,
      (mul_comm _ _).trans (hinv w)⟩
    (fun d a ha ↦ dehomogenize_pow_mul g F κ U φ hqc w d a ha) h h'

end DCAG.SymmetricDehomogenize

end
