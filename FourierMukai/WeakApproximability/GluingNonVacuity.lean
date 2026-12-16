/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Scheme.AffineNeemanEndpointM3
import FourierMukai.Scheme.AffineSpaltenstein
import FourierMukai.Scheme.AffineUniverse
import FourierMukai.WeakApproximability.Gluing
import FourierMukai.WeakApproximability.CompactThick
import FourierMukai.WeakApproximability.SumUniverse
import FourierMukai.WeakApproximability.ZeroSubcategory

/-!
# Non-vacuity of LP26 Theorem 1.1 with the paper's hypotheses

Source: Lank--Pauwels (LP26), Theorem 1.1 (`thm:glueing_weak_approx`).  This file
checks CLAUDE.md verification step 5 for
`PaperHypothesesW6.satisfiesPaperWA_iff_eventually_hom_shift_eq_zero`: its hypotheses can be met.

## What is constructed

* `ZeroSubcategory C` (`FourierMukai/WeakApproximability/ZeroSubcategory.lean`): the full
  triangulated subcategory of zero objects of a triangulated category `C`.  Every triangle in it
  is distinguished; it has small coproducts; it is weakly approximable
  (`ZeroSubcategory.satisfiesPaperWA`), and Stacks 09SR holds in it (`zeroSub_tag09SR`, here).
  For every coproduct universe `w` it has `Type w`-indexed coproducts, `w`-small morphism types, and
  it is weakly approximable in the sense of `SumUniverse.SatisfiesPaperWA.{w}`
  (`ZeroSubcategory.satisfiesPaperWA_sumUniverse`).
* `trivialRecollement D : Recollement (ZeroSubcategory D) D D`: the recollement with
  `D_Z = 0`, `i_* = ι`, `i^* = i^! = 0` and `j_! = j^* = j_* = 𝟭`, for any
  triangulated `D` (all fields proved).

## Instances of the headline

* `nonempty_gluingSetup_zeroSub`: Setup 4.4 (`GluingSetup`) holds for the trivial recollement
  `0 → ZeroSubcategory C → ZeroSubcategory C`.

* `satisfiesPaperWA_iff_zeroSub`: every hypothesis of
  `satisfiesPaperWA_iff_eventually_hom_shift_eq_zero`, including the two Stacks 09SR hypotheses, is
  discharged for `trivialRecollement (ZeroSubcategory C)`.
* `satisfiesPaperWA_iff_smallAffineD`: for the trivial recollement
  `0 → D(A) → D(A)` of the small-Hom affine derived category `D(A)` of any
  commutative ring `A` (which has small coproducts and the proved regular-module
  weak approximation data), every hypothesis except Stacks 09SR for `D(A)` is
  discharged; that one remaining hypothesis is the Stacks-allowed input.
-/

@[expose] public section

namespace RelativeWeakApprox.PaperHypothesesW6.NonVacuity

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open RelativeWeakApprox RelativeWeakApprox.PaperM2
open ZeroObject

universe w v u

noncomputable section

/-! ### Stacks 09SR in the zero subcategory -/

section ZeroSubcategory

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Stacks 09SR holds trivially in `ZeroSubcategory C`. -/
theorem zeroSub_tag09SR :
    ∀ (G : ZeroSubcategory C), IsPaperGenerator G → IsCompactAb G → IsClassicalGeneratorOnCompacts
      G :=
  fun _ _ _ X _ => ObjectProperty.prop_of_isZero _ (ZeroSubcategory.isZero X)

end ZeroSubcategory

/-! ### The trivial recollement `0 → D → D` -/

section Trivial

variable (D : Type u) [Category.{v} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [CategoryTheory.IsTriangulated D]

/-- The functor `D ⥤ 0`. -/
def toZero : D ⥤ ZeroSubcategory D where
  obj _ := ⟨0, isZero_zero D⟩
  map _ := 0
  map_id _ := (ZeroSubcategory.isZero _).eq_of_src _ _
  map_comp _ _ := (ZeroSubcategory.isZero _).eq_of_src _ _

instance : (toZero D).CommShift ℤ where
  commShiftIso _ := NatIso.ofComponents
    (fun _ => (ZeroSubcategory.isZero _).iso (ZeroSubcategory.isZero _))
    (fun _ => (ZeroSubcategory.isZero _).eq_of_src _ _)
  commShiftIso_zero :=
    Iso.ext (NatTrans.ext (funext fun _ => (ZeroSubcategory.isZero _).eq_of_src _ _))
  commShiftIso_add _ _ :=
    Iso.ext (NatTrans.ext (funext fun _ => (ZeroSubcategory.isZero _).eq_of_src _ _))

instance : (toZero D).IsTriangulated where
  map_distinguished _ _ := ZeroSubcategory.mem_distTriang _

/-- `i^* ⊣ i_*`. -/
def iStarAdj : toZero D ⊣ (zeroObjects D).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y =>
        { toFun := fun _ => 0
          invFun := fun _ => 0
          left_inv := fun _ => (ZeroSubcategory.isZero _).eq_of_src _ _
          right_inv := fun _ => Y.property.eq_of_tgt _ _ }
      homEquiv_naturality_left_symm := fun _ _ => (ZeroSubcategory.isZero _).eq_of_src _ _
      homEquiv_naturality_right := fun {_ _ Y'} _ _ => Y'.property.eq_of_tgt _ _ }

/-- `i_* ⊣ i^!`. -/
def iLowerAdj : (zeroObjects D).ι ⊣ toZero D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y _ =>
        { toFun := fun _ => 0
          invFun := fun _ => 0
          left_inv := fun _ => Y.property.eq_of_src _ _
          right_inv := fun _ => (ZeroSubcategory.isZero _).eq_of_src _ _ }
      homEquiv_naturality_left_symm := fun {X' _ _} _ _ => X'.property.eq_of_src _ _
      homEquiv_naturality_right := fun _ _ => (ZeroSubcategory.isZero _).eq_of_src _ _ }

/-- **The trivial recollement** `0 → D → D`: `D_Z = 0`, `i_*` the inclusion of
the zero objects, `i^* = i^! = 0`, and `j_! = j^* = j_* = 𝟭`. -/
def trivialRecollement : Recollement (ZeroSubcategory D) D D where
  iStar := toZero D
  iLower := (zeroObjects D).ι
  iShriek := toZero D
  jShriek := 𝟭 D
  jStar := 𝟭 D
  jUpper := 𝟭 D
  iStarAdj := iStarAdj D
  iLowerAdj := iLowerAdj D
  jShriekAdj := Adjunction.id
  jStarAdj := Adjunction.id
  kernel X := ⟨fun ⟨e⟩ => ⟨⟨X, IsZero.of_iso (isZero_zero D) e⟩, ⟨Iso.refl _⟩⟩,
    fun ⟨Y, ⟨e⟩⟩ => ⟨e ≪≫ Y.property.isoZero⟩⟩
  iLowerCompJStarIso := (Functor.isZero _ fun Y => Y.property).isoZero
  jUpperCompIShriekIso := (Functor.isZero _ fun _ => ZeroSubcategory.isZero _).isoZero
  jShriekCompIStarIso := (Functor.isZero _ fun _ => ZeroSubcategory.isZero _).isoZero
  firstConnecting := 0
  secondConnecting := 0
  first_distinguished X := by
    refine isomorphic_distinguished _ (contractible_distinguished X) _ ?_
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [Adjunction.id]; rfl) ((isZero_zero D).eq_of_tgt _ _)
      ((isZero_zero D).eq_of_src _ _)
  second_distinguished X := by
    refine isomorphic_distinguished _ (contractible_distinguished₁ X) _ ?_
    exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((isZero_zero D).eq_of_src _ _) (by simp [Adjunction.id]) (by simp)

end Trivial

/-! ### Instances of the headline -/

/-- **Non-vacuity, all hypotheses.**  For any triangulated `C`, the trivial
recollement `0 → ZeroSubcategory C → ZeroSubcategory C` satisfies every hypothesis of
`satisfiesPaperWA_iff_eventually_hom_shift_eq_zero`, including both Stacks 09SR hypotheses. -/
theorem satisfiesPaperWA_iff_zeroSub (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [CategoryTheory.IsTriangulated C] :
    SatisfiesPaperWA (ZeroSubcategory C) ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∀ f : (⟨0, isZero_zero C⟩ : ZeroSubcategory C) ⟶ (⟨0, isZero_zero C⟩ : ZeroSubcategory C)⟦n⟧,
        f = 0 :=
  satisfiesPaperWA_iff_eventually_hom_shift_eq_zero (trivialRecollement (ZeroSubcategory C))
    (ZeroSubcategory.satisfiesPaperWA _)
    (ZeroSubcategory.satisfiesPaperWA C) _ (isCompactAb_of_isZero (ZeroSubcategory.isZero _))
    (fun {E} _ => ZeroSubcategory.isZero E) (zeroSub_tag09SR C) (zeroSub_tag09SR _)

/-- **Non-vacuity of Setup 4.4.**  For any triangulated `C`, Setup 4.4 (`GluingSetup`) holds for
the trivial recollement `0 → ZeroSubcategory C → ZeroSubcategory C` with `G' = 0`: the data of
`exists_paperSetupMainMinimal`, completed by `PaperSetupMainMinimal.toGluingSetup`, with Stacks
09SR in the zero category (`zeroSub_tag09SR`). -/
theorem nonempty_gluingSetup_zeroSub (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [CategoryTheory.IsTriangulated C] :
    Nonempty (GluingSetup (ZeroSubcategory (ZeroSubcategory C)) (ZeroSubcategory C)
      (ZeroSubcategory C)) := by
  let G' : ZeroSubcategory C := ⟨0, isZero_zero C⟩
  have hG'c : IsCompactAb G' := isCompactAb_of_isZero (ZeroSubcategory.isZero G')
  have hG'g : IsPaperGenerator G' := fun {E} _ => ZeroSubcategory.isZero E
  have hG'e : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 :=
    ⟨0, fun _ _ _ => (ZeroSubcategory.isZero G').eq_of_src _ _⟩
  obtain ⟨S, -, -⟩ := exists_paperSetupMainMinimal (trivialRecollement (ZeroSubcategory C))
    (ZeroSubcategory.satisfiesPaperWA _) (ZeroSubcategory.satisfiesPaperWA C) G' hG'c hG'g
    (zeroSub_tag09SR C)
    (zeroSub_tag09SR _) hG'e
  exact ⟨S.toGluingSetup ⟨0, fun _ _ _ => (ZeroSubcategory.isZero S.G').eq_of_src _ _⟩
    (zeroSub_tag09SR C _ S.G'_paperGenerates S.G'_compact)⟩

/-- The small-Hom affine derived category of `ℤ`. -/
abbrev DInt : Type 1 :=
  RelativeFM.SmallAffineD ℤ (RelativeFM.Spaltenstein.affineSpaltensteinInput ℤ)

/-- A concrete instance of `satisfiesPaperWA_iff_zeroSub`: `C = D(ℤ)`. -/
example : SatisfiesPaperWA (ZeroSubcategory DInt) ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
    ∀ f : (⟨0, isZero_zero DInt⟩ : ZeroSubcategory DInt) ⟶ (⟨0, isZero_zero DInt⟩ : ZeroSubcategory
        DInt)⟦n⟧,
      f = 0 :=
  satisfiesPaperWA_iff_zeroSub DInt

/-- **Non-vacuity, nonzero middle term.**  For any commutative ring `A`, the
trivial recollement `0 → D(A) → D(A)` of the small-Hom affine derived category,
with `G'` the ring object, meets every hypothesis of
`satisfiesPaperWA_iff_eventually_hom_shift_eq_zero` except Stacks 09SR for `D(A)`, which is the
remaining (Stacks-allowed) argument. -/
theorem satisfiesPaperWA_iff_smallAffineD (A : Type u) [CommRing A]
    (h09SR : ∀ (G : RelativeFM.SmallAffineD A (RelativeFM.Spaltenstein.affineSpaltensteinInput A)),
      IsPaperGenerator G → IsCompactAb G → IsClassicalGeneratorOnCompacts G) :
    SatisfiesPaperWA
        (RelativeFM.SmallAffineD A (RelativeFM.Spaltenstein.affineSpaltensteinInput A)) ↔
      ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
        ∀ f : (RelativeFM.AffineNeemanEndpointM3.smallRegularModulePaperData A
            (RelativeFM.Spaltenstein.affineSpaltensteinInput A)).G ⟶
          (RelativeFM.AffineNeemanEndpointM3.smallRegularModulePaperData A
            (RelativeFM.Spaltenstein.affineSpaltensteinInput A)).G⟦n⟧, f = 0 := by
  let H := RelativeFM.Spaltenstein.affineSpaltensteinInput A
  let W := RelativeFM.AffineNeemanEndpointM3.smallRegularModulePaperData A H
  have : HasCoproducts.{u} (RelativeFM.SmallAffineD A H) :=
    RelativeFM.smallAffineHasCoproductsOfUnivLE A H
  exact satisfiesPaperWA_iff_eventually_hom_shift_eq_zero (trivialRecollement _)
    (ZeroSubcategory.satisfiesPaperWA _) ⟨W⟩ W.G
    W.G_compact W.G_paperGenerates h09SR (zeroSub_tag09SR _)

end

end RelativeWeakApprox.PaperHypothesesW6.NonVacuity

#print axioms RelativeWeakApprox.PaperHypothesesW6.NonVacuity.trivialRecollement
#print axioms RelativeWeakApprox.ZeroSubcategory.satisfiesPaperWA
#print axioms RelativeWeakApprox.ZeroSubcategory.satisfiesPaperWA_sumUniverse
#print axioms RelativeWeakApprox.PaperHypothesesW6.NonVacuity.satisfiesPaperWA_iff_zeroSub
#print axioms RelativeWeakApprox.PaperHypothesesW6.NonVacuity.satisfiesPaperWA_iff_smallAffineD
