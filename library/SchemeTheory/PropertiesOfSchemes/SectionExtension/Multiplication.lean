/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtension/Multiplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.GradedSectionRing.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.Varieties.AmpleFromAffineNonvanishing.Basic

/-!
# Products of sections of the powers of an invertible module over an open

Let `L` be an invertible module on a ringed space `X` with local stalks. Sections of `L^{⊗ a}` and
`L^{⊗ b}` over an open `U` have a product in `L^{⊗ (a + b)}` ([Stacks, Tag 01CV]).

## Main definitions

* `DCAG.SheafOfModules.Invertible.sectionMulOver`: the product over an open.
* `DCAG.SheafOfModules.Invertible.sectionMul'` and `DCAG.SheafOfModules.Invertible.sectionPow'`: the
  product of two global sections and the powers of one.
* `DCAG.SheafOfModules.Invertible.tensorPowerModule'` and
  `DCAG.SheafOfModules.Invertible.tensorSheafPowerMulIso'`: the powers of `L` and the isomorphism
  `L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ (a + b)}`, over the sheaf of rings `structureSheafRing X`.

## Main results

* `DCAG.SheafOfModules.Invertible.sectionMulOver_smul_left` and
  `DCAG.SheafOfModules.Invertible.sectionMulOver_smul_right`: the product is bilinear.
* `DCAG.SheafOfModules.Invertible.nonvanishingLocus_sectionMul'` and
  `DCAG.SheafOfModules.Invertible.nonvanishingLocus_sectionPow'`: `X_{s t} = X_s ∩ X_t`, and
  `X_{s^k} = X_s` for `k ≥ 1`.
* `DCAG.SheafOfModules.Invertible.sectionPow'_eval_eq_of_smul_eq`: if `p = h • q` over an open, then
  `p^k = h^k • q^k` there.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk)
open scoped TensorProduct

universe u

namespace DCAG.SheafOfModules.Invertible

attribute [local instance] DCAG.SheafOfModules.monoidalCategory
  DCAG.SheafOfModules.monoidalPreadditive DCAG.SheafOfModules.braidedCategory

section Helpers

variable {X : RingedSpace.{u, u}}

/-- The map from the tensor product of sections to the sections of the tensor product is linear. -/
theorem toTensorSheafSection_smul (F G : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) (c : X.presheaf.obj U)
    (z : TensorProduct (X.presheaf.obj U) (F.val.obj U) (G.val.obj U)) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G U (c • z)
      = @SMul.smul ((DCAG.SheafOfModules.Tensor.ringSheaf
            (⟨X.presheaf, X.IsSheaf⟩ :
              Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u})).obj.obj U) _ _ c
          (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G U z) :=
  (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    (⟨X.presheaf, X.IsSheaf⟩ :
      Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u})).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) F.val G.val)).app U).hom.map_smul c z

/-- A morphism of sheaves of modules is linear on sections. -/
theorem hom_app_smul {F H : SheafOfModules.{u} (structureSheafRing X)} (φ : F ⟶ H)
    (U : (Opens X.carrier)ᵒᵖ) (c : X.presheaf.obj U) (z : F.val.obj U) :
    (φ.val.app U).hom (c • z) = c • (φ.val.app U).hom z :=
  map_smul (φ.val.app U).hom c z

/-- A global section is determined by its value on the whole space. -/
theorem sectionsOfTop_eval_top_self (M : SheafOfModules.{u} (structureSheafRing X))
    (s : M.sections) : DCAG.SheafOfModules.sectionsOfTop M (s.eval (op ⊤)) = s := by
  refine PresheafOfModules.sections_ext _ _ fun W ↦ ?_
  exact PresheafOfModules.sections_property s (homOfLE (le_top (a := W.unop))).op

end Helpers

/-- The `n`-th power of an invertible module on a ringed space `X`, as a module over
`structureSheafRing X`. -/
noncomputable abbrev tensorPowerModule' {X : RingedSpace.{u, u}}
    (L : SheafOfModules.{u} (structureSheafRing X))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X).property L] (n : ℤ) :
    SheafOfModules.{u} (structureSheafRing X) :=
  DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf (structureSheafRing X).property L n

variable {X : RingedSpace.{u, u}}
  (L : SheafOfModules.{u} (structureSheafRing X))
  [DCAG.SheafOfModules.IsInvertible X.presheaf
    (structureSheafRing X).property L]

local notation "Lpow[" n "]" => tensorPowerModule' L ((n : ℕ) : ℤ)

/-- The powers of an invertible module are invertible. -/
instance isInvertible_tensorPowerModule' (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible X.presheaf (structureSheafRing X).property
      (tensorPowerModule' L n) := by
  obtain ⟨F, hF, ⟨u⟩⟩ := (DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.presheaf
    (structureSheafRing X).property L n).exists_tensorFunctor
  exact ⟨F, hF, ⟨{ ι := u.ι, bijective := u.bijective }⟩⟩

/-- The isomorphism `L^{⊗ a} ⊗ L^{⊗ b} ≅ L^{⊗ (a + b)}`, of modules over `structureSheafRing X`. -/
noncomputable def tensorSheafPowerMulIso' (a b : ℕ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
          (forget₂ CommRingCat RingCat) (structureSheafRing X).property⟩).obj
      (Lpow[a])).obj (Lpow[b])) ≅ Lpow[a + b] :=
  tensorSheafPowerMulIso X.presheaf (structureSheafRing X).property L a b

/-- The product of a section of `L^{⊗ a}` and a section of `L^{⊗ b}` over an open. -/
noncomputable def sectionMulOver (a b : ℕ) (U : (Opens X.carrier)ᵒᵖ)
    (x : Lpow[a].val.obj U) (y : Lpow[b].val.obj U) : Lpow[a + b].val.obj U :=
  (((tensorSheafPowerMulIso' L a b).hom.val.app U)).hom
    (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X Lpow[a] Lpow[b] U (x
      ⊗ₜ[X.presheaf.obj U] y))

/-- The product of a global section of `L^{⊗ a}` and a global section of `L^{⊗ b}`. -/
noncomputable def sectionMul' {a b : ℕ} (s : Lpow[a].sections) (t : Lpow[b].sections) :
    Lpow[a + b].sections :=
  SheafOfModules.sectionsMap (tensorSheafPowerMulIso' L a b).hom
    (DCAG.SheafOfModules.tensorSections Lpow[a] Lpow[b] s t)

/-- The restriction to `U` of the product of two global sections is the product of the restrictions.
-/
theorem sectionMul'_eval {a b : ℕ} (s : Lpow[a].sections) (t : Lpow[b].sections)
    (U : (Opens X.carrier)ᵒᵖ) :
    (sectionMul' L s t).eval U = sectionMulOver L a b U (s.eval U) (t.eval U) := rfl

/-- The product is linear on the tensor product of sections. -/
private theorem mulIso'_toTensorSheafSection_smul (a b : ℕ) (U : (Opens X.carrier)ᵒᵖ)
    (c : X.presheaf.obj U)
    (z : TensorProduct (X.presheaf.obj U) (Lpow[a].val.obj U) (Lpow[b].val.obj U)) :
    ((tensorSheafPowerMulIso' L a b).hom.val.app U).hom
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X Lpow[a] Lpow[b] U
          (c • z))
      = c • ((tensorSheafPowerMulIso' L a b).hom.val.app U).hom
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X Lpow[a] Lpow[b] U
          z) :=
  (congrArg _ (toTensorSheafSection_smul Lpow[a] Lpow[b] U c z)).trans
    (hom_app_smul (tensorSheafPowerMulIso' L a b).hom U c _)

/-- The product of sections over `U` is linear in the first argument. -/
theorem sectionMulOver_smul_left (a b : ℕ) (U : (Opens X.carrier)ᵒᵖ) (c : X.presheaf.obj U)
    (x : Lpow[a].val.obj U) (y : Lpow[b].val.obj U) :
    sectionMulOver L a b U (c • x) y = c • sectionMulOver L a b U x y := by
  unfold sectionMulOver
  rw [← mulIso'_toTensorSheafSection_smul, TensorProduct.smul_tmul']

/-- The product of sections over `U` is linear in the second argument. -/
theorem sectionMulOver_smul_right (a b : ℕ) (U : (Opens X.carrier)ᵒᵖ) (c : X.presheaf.obj U)
    (x : Lpow[a].val.obj U) (y : Lpow[b].val.obj U) :
    sectionMulOver L a b U x (c • y) = c • sectionMulOver L a b U x y := by
  unfold sectionMulOver
  rw [← mulIso'_toTensorSheafSection_smul, TensorProduct.tmul_smul]

/-! ### Powers of a global section -/

/-- The `k`-th power of a global section of `L^{⊗ n}`, a global section of `L^{⊗ (n * k)}`. -/
noncomputable def sectionPow' {n : ℕ} (s : Lpow[n].sections) : (k : ℕ) → Lpow[n * k].sections
  | 0 => sectionOne X.presheaf (structureSheafRing X).property L
  | k + 1 => sectionMul' L (sectionPow' s k) s

/-- The power of exponent `k + 1` of `s` is its `k`-th power times `s`. -/
theorem sectionPow'_succ {n : ℕ} (s : Lpow[n].sections) (k : ℕ) :
    sectionPow' L s (k + 1) = sectionMul' L (sectionPow' L s k) s := rfl

/-- If `p = h • q` over an open `V`, then `p^k = h^k • q^k` over `V`. -/
theorem sectionPow'_eval_eq_of_smul_eq {n : ℕ} (p q : Lpow[n].sections)
    (V : Opens X.carrier) (h : X.presheaf.obj (op V))
    (hh : h • q.eval (op V) = p.eval (op V)) (k : ℕ) :
    (sectionPow' L p k).eval (op V) = h ^ k • (sectionPow' L q k).eval (op V) := by
  induction k with
  | zero => simp [sectionPow']
  | succ k ih =>
      rw [sectionPow'_succ, sectionPow'_succ, sectionMul'_eval, sectionMul'_eval, ih, ← hh,
        sectionMulOver_smul_left, sectionMulOver_smul_right, pow_succ, ← smul_smul]

/-! ### Nonvanishing loci -/

variable [∀ x : X.carrier, IsLocalRing (ringStalk X x)]

/-- The nonvanishing locus of a product is the intersection of the nonvanishing loci. -/
theorem nonvanishingLocus_sectionMul' {a b : ℕ} (s : Lpow[a].sections) (t : Lpow[b].sections) :
    DCAG.SheafOfModules.nonvanishingLocus _ (sectionMul' L s t)
      = DCAG.SheafOfModules.nonvanishingLocus _ s
        ∩ DCAG.SheafOfModules.nonvanishingLocus _ t :=
  (DCAG.SheafOfModules.nonvanishingLocus_sectionsMap (e := tensorSheafPowerMulIso' L a b)
      (s := DCAG.SheafOfModules.tensorSections Lpow[a] Lpow[b] s t)).trans
    (DCAG.SheafOfModules.nonvanishingLocus_tensorSections _ _ s t)

/-- The zeroth power of a global section vanishes nowhere. -/
theorem nonvanishingLocus_sectionPow'_zero {n : ℕ} (s : Lpow[n].sections) :
    DCAG.SheafOfModules.nonvanishingLocus Lpow[n * 0] (sectionPow' L s 0) = Set.univ :=
  DCAG.SheafOfModules.nonvanishingLocus_unitSections X

/-- For `k ≥ 1`, the `k`-th power of a global section has the nonvanishing locus of the section. -/
theorem nonvanishingLocus_sectionPow' {n : ℕ} (s : Lpow[n].sections) (k : ℕ) (hk : 1 ≤ k) :
    DCAG.SheafOfModules.nonvanishingLocus _ (sectionPow' L s k)
      = DCAG.SheafOfModules.nonvanishingLocus _ s := by
  induction k with
  | zero => exact absurd hk (by simp)
  | succ k ih =>
      refine (nonvanishingLocus_sectionMul' L (sectionPow' L s k) s).trans ?_
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0
        rw [nonvanishingLocus_sectionPow'_zero L s]
        exact Set.univ_inter _
      · rw [ih hk0, Set.inter_self]

end DCAG.SheafOfModules.Invertible
