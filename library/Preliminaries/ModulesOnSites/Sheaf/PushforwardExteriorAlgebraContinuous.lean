/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardExteriorAlgebraContinuous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExteriorAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SliceExteriorAlgebra
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PushforwardSheafifyLocallyBijective

/-!
# The direct image of an exterior algebra along a functor of sites

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules
  DCAG.SheafOfModules.PushforwardSheafification

universe w t a v u v' u'

namespace SheafOfModules.ContinuousPushforward

section Pushforward

open _root_.SheafOfModules.GradedAlgebra

variable {Cs : Type u} [Category.{v} Cs] {Ct : Type u'} [Category.{v'} Ct]
  (Js : GrothendieckTopology Cs) {Jt : GrothendieckTopology Ct} (Φ : Cs ⥤ Ct)
  [Φ.IsContinuous Js Jt]
  {Osharp : Sheaf Jt CommRingCat.{w}}
  [Jt.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Js.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Jt.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Jt AddCommGrpCat.{w}]
  [Js.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Js AddCommGrpCat.{w}]
  (M : SheafOfModules.{w} (toRingCat Jt Osharp))
  (A : GradedAlgebra.{w, w} (toRingCat Jt Osharp)) (gen : M ⟶ A.piece 1)
  (hgen : GradedAlgebra.SquareZero gen)

/-- The restriction of the generator `gen` along `Φ`. -/
noncomputable def pushforwardGen :
    (sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj M ⟶
      (GradedAlgebra.pushforwardAlg.{w, w} Js Φ A).piece 1 :=
  (sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).map gen

omit [Js.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Jt.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Jt AddCommGrpCat.{w}]
  [Js.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Js AddCommGrpCat.{w}] in
include hgen in
/-- The values of `pushforwardGen` square to zero. -/
theorem squareZero_pushforwardGen :
    GradedAlgebra.SquareZero (pushforwardGen.{w} Js Φ M A gen) :=
  fun V x ↦ hgen (Φ.op.obj V) x

/-- The two restrictions of presheaves of modules along `Φ` agree. -/
noncomputable def pushforwardRestrictIso (P : PresheafOfModules.{w} (toRingCat Jt Osharp).obj) :
    (sitePushforward Φ (O := Osharp.obj)).obj P ≅
      (presheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj P := Iso.refl _

/-- The exterior powers of the restriction of `M` are the restrictions of those of `M`, on
presheaves. -/
noncomputable def extPowPushforwardPresheafIso (n : ℕ) :=
  (extPowPushforwardIso (O := Osharp.obj) Φ n M.val).symm ≪≫
    pushforwardRestrictIso.{w} Js Φ (Osharp := Osharp) (extPow n M.val)

/-- The exterior powers of the restriction of `M` are the restrictions of those of `M`, if
sheafification commutes with the restriction of `⋀^n M`. -/
noncomputable def sectionwiseExtPowPushforwardIso (n : ℕ)
    [IsIso (pushforwardSheafifyHom.{w} Js Φ (toRingCat Jt Osharp) (extPow n M.val))] :=
  (PresheafOfModules.sheafification.{w}
        (𝟙 (pushforwardRingSheaf Js Φ (toRingCat Jt Osharp)).obj)).mapIso
      (extPowPushforwardPresheafIso.{w} Js Φ M n) ≪≫
    asIso (pushforwardSheafifyHom.{w} Js Φ (toRingCat Jt Osharp) (extPow n M.val))

omit [Js.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `sectionwiseExtPowPushforwardIso` on sections. -/
theorem sectionwiseExtPowPushforwardIso_hom_val_app (n : ℕ)
    [IsIso (pushforwardSheafifyHom.{w} Js Φ (toRingCat Jt Osharp) (extPow n M.val))] (V : Csᵒᵖ)
    (x : ((PresheafOfModules.sheafification.{w}
      (𝟙 (pushforwardRingSheaf Js Φ (toRingCat Jt Osharp)).obj)).obj
        (extPow (O := Φ.op ⋙ Osharp.obj) n
          ((sitePushforward Φ (O := Osharp.obj)).obj M.val))).val.obj V) :
    (sectionwiseExtPowPushforwardIso.{w} Js Φ M n).hom.val.app V x =
      (pushforwardSheafifyHom.{w} Js Φ (toRingCat Jt Osharp) (extPow n M.val)).val.app V
        (((PresheafOfModules.sheafification.{w}
              (𝟙 (pushforwardRingSheaf Js Φ (toRingCat Jt Osharp)).obj)).map
            (extPowPushforwardPresheafIso.{w} Js Φ M n).hom).val.app V x) := rfl

omit [Js.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `pushforwardSheafifyHom` respects the units of sheafification. -/
theorem pushforwardSheafifyHom_sheafifyUnit (P : PresheafOfModules.{w} (toRingCat Jt Osharp).obj)
    (V : Csᵒᵖ)
    (y : ((presheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj P).obj V) :
    (pushforwardSheafifyHom.{w} Js Φ (toRingCat Jt Osharp) P).val.app V
        (Hom.app (sheafifyUnit (𝟙 (pushforwardRingSheaf Js Φ (toRingCat Jt Osharp)).obj)
          ((presheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj P)) V y) =
      Hom.app (sheafifyUnit (𝟙 (toRingCat Jt Osharp).obj) P) (Φ.op.obj V) y :=
  sheafificationHomEquiv_symm_app
    (R₀ := (pushforwardRingSheaf Js Φ (toRingCat Jt Osharp)).obj)
    (Rs := pushforwardRingSheaf Js Φ (toRingCat Jt Osharp))
    (𝟙 (pushforwardRingSheaf Js Φ (toRingCat Jt Osharp)).obj)
    (P := (presheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj P)
    (T := (sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj
      ((PresheafOfModules.sheafification.{w} (𝟙 (toRingCat Jt Osharp).obj)).obj P))
    (pushforwardUnit.{w} Js Φ (toRingCat Jt Osharp) P) V y

omit [Js.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- `sectionwiseExtPowPushforwardIso` respects the units of sheafification. -/
theorem sectionwiseExtPowPushforwardIso_hom_sheafifyUnit (n : ℕ)
    [IsIso (pushforwardSheafifyHom.{w} Js Φ (toRingCat Jt Osharp) (extPow n M.val))] (V : Csᵒᵖ)
    (z : (extPow (O := Φ.op ⋙ Osharp.obj) n
      ((sitePushforward Φ (O := Osharp.obj)).obj M.val)).obj V) :
    (sectionwiseExtPowPushforwardIso.{w} Js Φ M n).hom.val.app V
        (Hom.app (sheafifyUnit (𝟙 (pushforwardRingSheaf Js Φ (toRingCat Jt Osharp)).obj)
          (extPow (O := Φ.op ⋙ Osharp.obj) n
            ((sitePushforward Φ (O := Osharp.obj)).obj M.val))) V z) =
      Hom.app (sheafifyUnit (𝟙 (toRingCat Jt Osharp).obj) (extPow n M.val)) (Φ.op.obj V)
        (Hom.app (extPowPushforwardPresheafIso.{w} Js Φ M n).hom V z) := by
  refine Eq.trans (sectionwiseExtPowPushforwardIso_hom_val_app.{w} Js Φ M n V _) ?_
  refine Eq.trans (congrArg (fun t ↦
    (pushforwardSheafifyHom.{w} Js Φ (toRingCat Jt Osharp) (extPow n M.val)).val.app V t)
    (PresheafOfModules.unit_naturality_apply
      (R₀ := (pushforwardRingSheaf Js Φ (toRingCat Jt Osharp)).obj)
      (R := pushforwardRingSheaf Js Φ (toRingCat Jt Osharp))
      (α := 𝟙 (pushforwardRingSheaf Js Φ (toRingCat Jt Osharp)).obj)
      (extPowPushforwardPresheafIso.{w} Js Φ M n).hom V z)) ?_
  exact pushforwardSheafifyHom_sheafifyUnit.{w} Js Φ (extPow n M.val) V
    (Hom.app (extPowPushforwardPresheafIso.{w} Js Φ M n).hom V z)

omit [Js.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Jt.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Jt AddCommGrpCat.{w}]
  [Js.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Js AddCommGrpCat.{w}] in
/-- The product of sections of degree one in the restriction of `A` is that in `A`. -/
theorem homogeneousProd_pushforward (V : Csᵒᵖ) (n : ℕ)
    (z : Fin n → ((GradedAlgebra.pushforwardAlg.{w, w} Js Φ A).piece 1).val.obj V) :
    DCAG.GradedAlgebra.homogeneousProd.{v, u, w, w}
        (O := (_root_.DCAG.SheafOfModules.pushforwardCommRingSheaf Js Φ (Osharp := Osharp)).obj)
        (GradedAlgebra.pushforwardAlg.{w, w} Js Φ A).toPresheafGradedAlgebra V n z =
      DCAG.GradedAlgebra.homogeneousProd.{v', u', w, w} (O := Osharp.obj)
        A.toPresheafGradedAlgebra (Φ.op.obj V) n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
      exact congrArg (fun y ↦ (A.mul (n : ℤ) 1).app (Φ.op.obj V) y
        (z (Fin.last n))) (ih fun i ↦ z i.castSucc)

include hgen in
/-- The homomorphism from the exterior algebra of the restriction of `M` to the restriction of `A`
is `sectionwiseExtPowPushforwardIso` in degree `n`. -/
theorem exteriorDescSq_pushforward_app (n : ℕ)
    [IsIso (pushforwardSheafifyHom.{w} Js Φ (toRingCat Jt Osharp) (extPow n M.val))] :
    (exteriorDescSq (J := Js)
        (Osharp := _root_.DCAG.SheafOfModules.pushforwardCommRingSheaf Js Φ
          (Osharp := Osharp))
        ((sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj M)
        (GradedAlgebra.pushforwardAlg.{w, w} Js Φ A) (pushforwardGen.{w} Js Φ M A gen)
        (squareZero_pushforwardGen.{w} Js Φ M A gen hgen)).app (n : ℤ) =
      (sectionwiseExtPowPushforwardIso.{w} Js Φ M n).hom ≫
        (sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).map
          ((exteriorDescSq M A gen hgen).app (n : ℤ)) := by
  refine PresheafOfModules.sheafification_hom_ext
    (PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext ?_)
  refine ExteriorAlgebra.powExtₛₗ fun s ↦ ?_
  have hL := exteriorDescSq_sheafifyUnit_ιMulti (J := Js)
    (Osharp := _root_.DCAG.SheafOfModules.pushforwardCommRingSheaf Js Φ (Osharp := Osharp))
    ((sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj M)
    (GradedAlgebra.pushforwardAlg.{w, w} Js Φ A) (pushforwardGen.{w} Js Φ M A gen)
    (squareZero_pushforwardGen.{w} Js Φ M A gen hgen) n V s
  have hR := sectionwiseExtPowPushforwardIso_hom_sheafifyUnit.{w} Js Φ M n V
    (exteriorPower.ιMulti _ n s)
  have hR2 := exteriorDescSq_sheafifyUnit_ιMulti M A gen hgen n (Φ.op.obj V) s
  refine Eq.trans hL (Eq.symm ?_)
  refine Eq.trans (congrArg (fun z ↦
    ((sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).map
      ((exteriorDescSq M A gen hgen).app (n : ℤ))).val.app V z) hR) ?_
  exact Eq.trans hR2 (homogeneousProd_pushforward.{w} Js Φ A V n _).symm

end Pushforward

section PushforwardUniversal

open _root_.SheafOfModules.GradedAlgebra

variable {Cs : Type u} [Category.{v} Cs] {Ct : Type u'} [Category.{v'} Ct]
  (Js : GrothendieckTopology Cs) {Jt : GrothendieckTopology Ct} (Φ : Cs ⥤ Ct)
  [Φ.IsContinuous Js Jt]
  {Osharp : Sheaf Jt CommRingCat.{w}}
  [Jt.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Js.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Jt.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Jt AddCommGrpCat.{w}]
  [Js.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Js AddCommGrpCat.{w}]
  (M : SheafOfModules.{w} (toRingCat Jt Osharp))
  (A : GradedAlgebra.{w, w} (toRingCat Jt Osharp)) (gen : M ⟶ A.piece 1)
  (hA : GradedAlgebra.IsExteriorAlgebra A gen)
  [∀ n : ℕ, IsIso (pushforwardSheafifyHom.{w} Js Φ (toRingCat Jt Osharp) (extPow n M.val))]

include hA in
/-- If sheafification commutes with the restriction of the `⋀^n M`, then the homomorphism from the
exterior algebra of the restriction of `M` to the restriction of `A` is an isomorphism. -/
theorem isIso_exteriorDescSq_pushforward_app (n : ℤ) :
    IsIso ((exteriorDescSq (J := Js)
      (Osharp := _root_.DCAG.SheafOfModules.pushforwardCommRingSheaf Js Φ (Osharp := Osharp))
        ((sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj M)
        (GradedAlgebra.pushforwardAlg.{w, w} Js Φ A) (pushforwardGen.{w} Js Φ M A gen)
        (squareZero_pushforwardGen.{w} Js Φ M A gen hA.1)).app n) := by
  by_cases hn : n < 0
  · refine Limits.IsZero.isIso ?_ ?_ _
    · rw [Limits.IsZero.iff_id_eq_zero]
      ext V x
      exact sectionwiseExteriorAlgebra_piece_eq_zero_of_neg Js
        (𝟙 (_root_.DCAG.SheafOfModules.pushforwardCommRingSheaf Js Φ
          (Osharp := Osharp)).obj)
        ((sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj M).val hn V x
    · rw [Limits.IsZero.iff_id_eq_zero]
      ext V y
      exact exteriorPiece_eq_zero_of_neg M A gen hA hn (Φ.op.obj V) y
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hn)
    have he : (exteriorDescSq M A gen hA.1).app (m : ℤ) =
        (exteriorPieceIso M A gen hA (m : ℤ)).hom := rfl
    rw [exteriorDescSq_pushforward_app.{w} Js Φ M A gen hA.1 m, he]
    exact IsIso.comp_isIso' (Iso.isIso_hom _)
      (((sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).mapIso
        (exteriorPieceIso M A gen hA (m : ℤ))).isIso_hom)

include hA in
/-- If sheafification commutes with the restriction of the `⋀^n M`, then the restriction of an
exterior algebra of `M` is one of the restriction of `M`. -/
theorem isExteriorAlgebra_pushforward :
    GradedAlgebra.IsExteriorAlgebra (GradedAlgebra.pushforwardAlg.{w, w} Js Φ A)
      (pushforwardGen.{w} Js Φ M A gen) := by
  set e := sheafifySectionsIso (J := Js)
    (Osharp := _root_.DCAG.SheafOfModules.pushforwardCommRingSheaf Js Φ (Osharp := Osharp))
    ((sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj M)
  have huniv := GradedAlgebra.IsExteriorAlgebra.of_desc_isIso
    (isExteriorAlgebra_sectionwiseExteriorAlgebra Js
      (𝟙 (_root_.DCAG.SheafOfModules.pushforwardCommRingSheaf Js Φ (Osharp := Osharp)).obj)
      ((sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj M).val)
    (e.hom ≫ pushforwardGen.{w} Js Φ M A gen)
    (GradedAlgebra.squareZero_comp _ (squareZero_pushforwardGen.{w} Js Φ M A gen hA.1))
    (fun n ↦ isIso_exteriorDescSq_pushforward_app.{w} Js Φ M A gen hA n)
  have h2 := GradedAlgebra.IsExteriorAlgebra.comp_iso huniv e.inv e.isIso_inv
  rwa [show e.inv ≫ e.hom ≫ pushforwardGen.{w} Js Φ M A gen = _ from
    Iso.inv_hom_id_assoc _ _] at h2

variable (B : GradedAlgebra.{w, w} (toRingCat Js
    (_root_.DCAG.SheafOfModules.pushforwardCommRingSheaf Js Φ (Osharp := Osharp))))
  (gen' : (sheafPushforwardFunctor.{w} Js Φ (toRingCat Jt Osharp)).obj M ⟶ B.piece 1)
  (hB : GradedAlgebra.IsExteriorAlgebra B gen')

/-- The degree-`n` isomorphism between the pushforward of an exterior algebra `A` of `M` and an
exterior algebra `B` of the pushforward of `M`, given by their universal properties. -/
noncomputable def exteriorPushforwardIso (n : ℤ) :
    (GradedAlgebra.pushforwardAlg.{w, w} Js Φ A).piece n ≅ B.piece n :=
  GradedAlgebra.IsUniversal.pieceIso
    (isExteriorAlgebra_pushforward.{w} Js Φ M A gen hA).isUniversal hB.isUniversal n

end PushforwardUniversal

end SheafOfModules.ContinuousPushforward
