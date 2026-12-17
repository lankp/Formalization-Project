/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Scheme.NeemanApproximation
import FourierMukai.WeakApproximability.Affine.ModuleDerivedCategory

/-!
# Approximation triangles in `D(A)` for the standard `t`-structure

For a commutative ring `A`, every object `F` of the aisle `D^{≤ 0}` of the standard `t`-structure
of `D(A)` sits in a distinguished triangle `E → F → D → E[1]` with `E` in the envelope
`⟨A⟩^{[-1, 1]}` of the regular module and `D` in `D^{≤ -1}`: represent `F` by a complex `P` of
projective modules strictly in degrees `≤ 0` and split off its degree-zero term by the brutal
truncations.  This is the approximation-triangle field of weak approximation data for `D(A)`
with generator `A[0]` and bound one.

## Main results

* `RelativeWeakApprox.Affine.exists_approximation_triangle`.

## Implementation notes

The statement holds at every model of `D(ModuleCat.{u} A)` with morphisms in `Type u`, the
universe of the coproducts of the envelope (see
`FourierMukai/WeakApproximability/Affine/ModuleDerivedCategory.lean`).
-/

namespace RelativeWeakApprox.Affine

open RelativeFM RelativeFM.AisleGeneration.Brutal RelativeFM.AisleGeneration.Ring
  RelativeFM.NeemanApproximation
open CategoryTheory Limits Pretriangulated

universe u

variable (A : Type u) [CommRing A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- **Approximation triangles in `D(A)`**: every `F ∈ D^{≤ 0}` admits a distinguished triangle
`E → F → D → E[1]` with `E` in the envelope `⟨A⟩^{[-1, 1]}` of the regular module and
`D ∈ D^{≤ -1}`. -/
theorem exists_approximation_triangle (F : DerivedCategory (ModuleCat.{u} A))
    (hF : DerivedCategory.TStructure.t.le 0 F) :
    ∃ (E D : DerivedCategory (ModuleCat.{u} A)) (f : E ⟶ F) (g : F ⟶ D) (h : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory (ModuleCat.{u} A)) ∧
      envelope ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
        (-1) 1 E ∧
      DerivedCategory.TStructure.t.le (-1) D := by
  let G := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  have stupidTruncLE_neg_one_mem_standard_le (K : CochainComplex (ModuleCat.{u} A) ℤ) :
      DerivedCategory.TStructure.t.le (-1)
        (DerivedCategory.Q.obj (K.stupidTrunc (ComplexShape.embeddingUpIntLE (-1)))) := by
    let D : CochainComplex (ModuleCat.{u} A) ℤ :=
      K.stupidTrunc (ComplexShape.embeddingUpIntLE (-1))
    let _ : D.IsStrictlyLE (-1) := inferInstance
    exact ⟨D, Iso.refl _, inferInstance⟩
  /- The regular module in degree zero lies in the interval `[-1,1]`. -/
  have single_regular_zero_mem :
      Coprod (shiftInterval (G) (-1) 1) (DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
          (ModuleCat.of A A))) := by
    apply Coprod.of_mem
    refine ⟨0, by omega, by omega, ⟨?_⟩⟩
    exact (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso
      0 0 0 (by omega)).app (ModuleCat.of A A)).symm
  /- A free module in degree zero lies in the coproduct/extension closure of the
  regular module shifted in the interval `[-1,1]`. -/
  have single_free_zero_mem (I : Type u) :
      Coprod (shiftInterval (G) (-1) 1) (DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
          ((ModuleCat.free A).obj I))) := by
    let R : I → ModuleCat.{u} A := fun _ => ModuleCat.of A A
    let K : I → CochainComplex (ModuleCat.{u} A) ℤ := fun j =>
      (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj (R j)
    have hKproj : ∀ j, (K j).IsKProjective := fun j => by
      dsimp [K, R]
      exact CochainComplex.isKProjective_of_projective _ 0
    have hK (j : I) : Coprod (shiftInterval (G) (-1) 1)
        (DerivedCategory.Q.obj (K j)) := by
      exact single_regular_zero_mem
    have hcop := @RelativeFM.AisleGeneration.DerivedCoproduct.coprod_Q_coproductComplex
      (ModuleCat.{u} A) _ _ _ I _ _ (shiftInterval (G) (-1) 1) K hKproj hK
    let cc := colimit.cocone (Discrete.functor R)
    have hcc : IsColimit cc := colimit.isColimit _
    let hcSingle : IsColimit
        ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).mapCocone cc) :=
      isColimitOfPreserves (HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0) hcc
    let eD : (Discrete.functor R ⋙
        HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0) ≅
        Discrete.functor K := Discrete.natIsoFunctor
    let presSingle : ColimitPresentation (Discrete I)
        ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj cc.pt) :=
      { diag := Discrete.functor R ⋙
          HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0
        ι := ((HomologicalComplex.single (ModuleCat.{u} A)
          (ComplexShape.up ℤ) 0).mapCocone cc).ι
        isColimit := hcSingle }
    let presK := presSingle.changeDiag eD.symm
    let e₁ : (CochainComplex.coproductCocone K).pt ≅
        ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj
          cc.pt) :=
      IsColimit.coconePointUniqueUpToIso
        (CochainComplex.isColimitCoproductCocone K) presK.isColimit
    let e₂ : cc.pt ≅ (ModuleCat.free A).obj I :=
      IsColimit.coconePointUniqueUpToIso hcc (ModuleCat.finsuppCoconeIsColimit A A I)
    exact (Coprod (shiftInterval (G) (-1) 1)).prop_of_iso
      (DerivedCategory.Q.mapIso (e₁ ≪≫
        (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).mapIso e₂)) hcop
  /- A projective module in degree zero belongs to the `[-1,1]` envelope. -/
  have single_projective_zero_mem_envelope (M : ModuleCat.{u} A) [Projective M] :
      envelope (G) (-1) 1 (DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj M)) := by
    obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective A M)
    let r : Retract M ((ModuleCat.free A).obj M) :=
      { i := ModuleCat.ofHom s
        r := ModuleCat.ofHom (Finsupp.linearCombination A _root_.id)
        retract := by
          apply ModuleCat.hom_ext
          exact LinearMap.ext hs }
    exact ObjectProperty.prop_retractClosure (single_free_zero_mem M)
      (r.map (CochainComplex.singleFunctor (ModuleCat.{u} A) 0 ⋙ DerivedCategory.Q))
  /- The degree-zero brutal truncation of a projective complex strictly bounded
  above by zero belongs to the `[-1,1]` envelope. -/
  have brutalGE_zero_mem_envelope (P : CochainComplex (ModuleCat.{u} A) ℤ) [P.IsStrictlyLE 0]
      [∀ i, Projective (P.X i)] :
      envelope (G) (-1) 1 (DerivedCategory.Q.obj (brutalGE P 0)) := by
    let E : CochainComplex (ModuleCat.{u} A) ℤ := brutalGE P 0
    let _ : E.IsStrictlyGE 0 := inferInstance
    let _ : E.IsStrictlyLE 0 := M3.brutalGE_zero_isStrictlyLE A P
    let _ : Projective (E.X 0) :=
      Projective.of_iso (brutalGEXIso P 0 0 le_rfl).symm inferInstance
    let e : E ≅ (HomologicalComplex.single (ModuleCat.{u} A)
        (ComplexShape.up ℤ) 0).obj (P.X 0) :=
      isoSingleOfBounds E 0 ≪≫
        (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).mapIso
          (brutalGEXIso P 0 0 le_rfl)
    exact (envelope (G) (-1) 1).prop_of_iso
      (DerivedCategory.Q.mapIso e).symm (single_projective_zero_mem_envelope (P.X 0))
  let _ : F.IsLE 0 := (DerivedCategory.TStructure.t.le_iff_isLE F 0).mp hF
  obtain ⟨K, hK, ⟨eFK⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE F 0
  let _ : K.IsStrictlyLE 0 := hK
  obtain ⟨P, π, hπ, hP, hproj⟩ :=
    CochainComplex.exists_projective_resolution_of_isStrictlyLE K 0
  let _ : QuasiIso π := hπ
  let _ : P.IsStrictlyLE 0 := hP
  let _ (i : ℤ) : Projective (P.X i) := hproj i
  let _ : IsIso (DerivedCategory.Q.map π) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  let e : DerivedCategory.Q.obj P ≅ F := asIso (DerivedCategory.Q.map π) ≪≫ eFK.symm
  let e₁ := ComplexShape.embeddingUpIntGE (0 : ℤ)
  let e₂ := ComplexShape.embeddingUpIntLE (-1 : ℤ)
  let ac : e₁.AreComplementary e₂ :=
    (ComplexShape.Embedding.embeddingUpInt_areComplementary (-1) 0 (by omega)).symm
  have hS := RelativeFM.AffinePerfect.stupidTruncShortComplex_shortExact P e₁ e₂ ac
  let T := DerivedCategory.triangleOfSES hS
  have hT : T ∈ distTriang (DerivedCategory (ModuleCat.{u} A)) :=
    DerivedCategory.triangleOfSES_distinguished hS
  refine ⟨T.obj₁, T.obj₃, T.mor₁ ≫ e.hom, e.inv ≫ T.mor₂, T.mor₃,
    M3.distinguished_transport_obj₂ T hT e, ?_, ?_⟩
  · change envelope (G) (-1) 1
      (DerivedCategory.Q.obj (P.stupidTrunc e₁))
    simpa [e₁, brutalGE] using brutalGE_zero_mem_envelope P
  · change DerivedCategory.TStructure.t.le (-1)
      (DerivedCategory.Q.obj (P.stupidTrunc e₂))
    simpa [e₂] using stupidTruncLE_neg_one_mem_standard_le P

end RelativeWeakApprox.Affine
