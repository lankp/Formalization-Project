/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/SelfProdOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.FinProductPeel
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen

/-!
# Powers over `X` inside fibre products over the base

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.isPullback_selfProdSucc`: the power `Uⁿ⁺¹` over `X` is the
  fibre product of `U` and `Uⁿ` over `X`.
* `AlgebraicGeometry.Space.SpacesEtale.exists_isImmersion_selfProdOverBase`: if `X` is separated
  over `S`, then immersions of `U` in `Y₀, …, Yₙ` give an immersion of `Uⁿ⁺¹` in the fibre product
  of the `Yᵢ` over `S`.

## References

* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.SpacesEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The projection `Uⁿ⁺¹ ⟶ Uⁿ` that forgets the first factor. -/
def selfProdTail (U : SpacesEtale B S hS X) (n : ℕ) :
    selfProd B S hS X U (n + 1) ⟶ selfProd B S hS X U n :=
  DCAG.FinProd.piTail fun _ : Fin (n + 1) ↦ U

/-- The projection `Uⁿ⁺¹ ⟶ Uⁿ` is compatible with the projections to the factors. -/
@[simp]
theorem selfProdTail_comp_π (U : SpacesEtale B S hS X) (n : ℕ) (i : Fin n) :
    selfProdTail B S hS X U n ≫ Pi.π (fun _ : Fin n ↦ U) i =
      Pi.π (fun _ : Fin (n + 1) ↦ U) i.succ :=
  DCAG.FinProd.piTail_comp_π (fun _ : Fin (n + 1) ↦ U) i

/-- The power `Uⁿ⁺¹` is the product of `U` and `Uⁿ` in the site. -/
def isLimitBinaryFanSelfProdSucc (U : SpacesEtale B S hS X) (n : ℕ) :
    IsLimit (BinaryFan.mk (Pi.π (fun _ : Fin (n + 1) ↦ U) 0) (selfProdTail B S hS X U n)) :=
  DCAG.FinProd.isLimitBinaryFanPiSucc fun _ : Fin (n + 1) ↦ U

/-- The power `Uⁿ⁺¹` over `X` is the fibre product of `U` and `Uⁿ` over `X`. -/
theorem isPullback_selfProdSucc (U : SpacesEtale B S hS X) (n : ℕ) :
    IsPullback ((toSpaces B S hS X).map (Pi.π (fun _ : Fin (n + 1) ↦ U) 0)).hom
      ((toSpaces B S hS X).map (selfProdTail B S hS X U n)).hom
      U.obj.hom.hom (selfProd B S hS X U n).obj.hom.hom := by
  have h0 := IsPullback.of_is_product' (isLimitBinaryFanSelfProdSucc B S hS X U n)
    (isTerminalFinal B S hS X)
  rw [show (isTerminalFinal B S hS X).from U = toFinal B S hS U from
        (isTerminalFinal B S hS X).hom_ext _ _,
    show (isTerminalFinal B S hS X).from (selfProd B S hS X U n) =
        toFinal B S hS (selfProd B S hS X U n) from
      (isTerminalFinal B S hS X).hom_ext _ _] at h0
  exact AlgebraicSpaces.isPullback_hom B S hS (h0.map (toSpaces B S hS X))

/-- Let `X` be separated over the final presheaf `T`. Immersions `k : A ⟶ Y₁` and `φ : C ⟶ Y₂` of
presheaves over `X` give an immersion of `A ×_X C` in `Y₁ ×_T Y₂`. -/
theorem exists_isImmersion_pullback_over {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hT : IsTerminal T)
    {X A C Y₁ Y₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hsep : IsSeparated B S hS (hT.from X))
    (a : A ⟶ X) (c : C ⟶ X) {k : A ⟶ Y₁} {φ : C ⟶ Y₂}
    (hk : IsImmersion B S hS k) (hφ : IsImmersion B S hS φ) :
    ∃ ψ : pullback a c ⟶ pullback (hT.from Y₁) (hT.from Y₂), IsImmersion B S hS ψ ∧
      ψ ≫ pullback.fst _ _ = pullback.fst a c ≫ k ∧
        ψ ≫ pullback.snd _ _ = pullback.snd a c ≫ φ := by
  have hbc := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsImmersion.{u})
      (BigFppfOver.toScheme B S hS))
  have : MorphismProperty.IsStableUnderComposition
      (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have hcomp := MorphismProperty.IsStableUnderComposition.inverseImage
    (P := (@_root_.AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u}))
    (BigFppfOver.toScheme B S hS)
  have e₁ : a ≫ hT.from X = k ≫ hT.from Y₁ := hT.hom_ext _ _
  have e₂ : c ≫ hT.from X = φ ≫ hT.from Y₂ := hT.hom_ext _ _
  have hem := MorphismProperty.pullbackMap
    (P := MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsImmersion.{u}) (BigFppfOver.toScheme B S hS))) hk hφ e₁ e₂
  refine ⟨pullback.mapDesc a c (hT.from X) ≫ pullback.map _ _ _ _ k φ (𝟙 T)
      ((Category.comp_id _).trans e₁) ((Category.comp_id _).trans e₂),
    isImmersion_comp B S hS _ _ (isImmersion_of_isClosedImmersion B S hS
      (isClosedImmersion_mapDesc B S hS _ _ _ hsep)) hem, ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]

/-- An immersion of `U` in `𝒴` gives an immersion of the first power of `U` in the product of the
one presheaf `𝒴`. -/
private theorem exists_isImmersion_selfProd_one (U : SpacesEtale B S hS X)
    (𝒴 : Fin 1 → ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u))
    (k : ∀ i, (underlying B S hS X U).obj ⟶ 𝒴 i) (hk : ∀ i, IsImmersion B S hS (k i)) :
    ∃ φ : (underlying B S hS X (selfProd B S hS X U 1)).obj ⟶ ∏ᶜ 𝒴, IsImmersion B S hS φ ∧
      ∀ i, φ ≫ Pi.π 𝒴 i =
        ((toSpaces B S hS X).map (Pi.π (fun _ : Fin 1 ↦ U) i)).hom ≫ k i := by
  have ha : IsIso ((toSpaces B S hS X).map (Pi.π (fun _ : Fin 1 ↦ U) 0)).hom := by
    rw [← ObjectProperty.ι_map]
    infer_instance
  have hπ : IsIso (Pi.π 𝒴 0) := DCAG.FinProd.isIso_pi_π_fin_one 𝒴
  refine ⟨(((toSpaces B S hS X).map (Pi.π (fun _ : Fin 1 ↦ U) 0)).hom ≫ k 0) ≫ inv (Pi.π 𝒴 0),
    isImmersion_comp B S hS _ _ (isImmersion_comp B S hS _ _ ?_ (hk 0)) ?_, fun i ↦ ?_⟩
  · exact isImmersion_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS _)
  · exact isImmersion_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS _)
  · obtain rfl := Subsingleton.elim i 0
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- Let `X` be separated over `S`, and let `k i : U ⟶ 𝒴 i` be `n + 1` immersions. The morphism from
the power `Uⁿ⁺¹` over `X` to the fibre product of the `𝒴 i` over `S` that they give is an immersion.
-/
theorem exists_isImmersion_selfProdOverBase {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hT : IsTerminal T) (hsep : IsSeparated B S hS (hT.from X.obj))
    (U : SpacesEtale B S hS X) :
    ∀ (n : ℕ) (𝒴 : Fin (n + 1) → ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u))
      (k : ∀ i, (underlying B S hS X U).obj ⟶ 𝒴 i), (∀ i, IsImmersion B S hS (k i)) →
      ∃ φ : (underlying B S hS X (selfProd B S hS X U (n + 1))).obj ⟶ ∏ᶜ 𝒴,
        IsImmersion B S hS φ ∧
          ∀ i, φ ≫ Pi.π 𝒴 i =
            ((toSpaces B S hS X).map (Pi.π (fun _ : Fin (n + 1) ↦ U) i)).hom ≫ k i := by
  intro n
  induction n with
  | zero => exact exists_isImmersion_selfProd_one B S hS X U
  | succ n ih =>
    intro 𝒴 k hk
    obtain ⟨φ, hφ, hφc⟩ := ih (fun i ↦ 𝒴 i.succ) (fun i ↦ k i.succ) fun i ↦ hk i.succ
    have sq := isPullback_selfProdSucc B S hS X U (n + 1)
    have sqP := IsPullback.of_is_product' (DCAG.FinProd.isLimitBinaryFanPiSucc 𝒴) hT
    obtain ⟨ψ, hψ, h₁, h₂⟩ := exists_isImmersion_pullback_over B S hS hT hsep U.obj.hom.hom
      (selfProd B S hS X U (n + 1)).obj.hom.hom (hk 0) hφ
    have hfst : sqP.isoPullback.inv ≫ Pi.π 𝒴 0 = pullback.fst _ _ :=
      (Iso.inv_comp_eq _).2 sqP.isoPullback_hom_fst.symm
    have hsnd : sqP.isoPullback.inv ≫ DCAG.FinProd.piTail 𝒴 = pullback.snd _ _ :=
      (Iso.inv_comp_eq _).2 sqP.isoPullback_hom_snd.symm
    refine ⟨sq.isoPullback.hom ≫ ψ ≫ sqP.isoPullback.inv, isImmersion_comp B S hS _ _
      (isImmersion_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS _))
      (isImmersion_comp B S hS _ _ hψ
        (isImmersion_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS _))), fun j ↦ ?_⟩
    induction j using Fin.cases with
    | zero =>
      rw [Category.assoc, Category.assoc, hfst, h₁, ← Category.assoc, sq.isoPullback_hom_fst]
    | succ i =>
      rw [← DCAG.FinProd.piTail_comp_π 𝒴 i, Category.assoc, Category.assoc, reassoc_of% hsnd,
        reassoc_of% h₂, hφc i, reassoc_of% sq.isoPullback_hom_snd]
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k i.succ) ?_)
      exact (hom_toSpaces_map_comp B S hS X _ _).symm.trans
        (congrArg (fun f ↦ ((toSpaces B S hS X).map f).hom) (selfProdTail_comp_π ..))

end AlgebraicGeometry.Space.SpacesEtale

end
