/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/BilinearValueFormulas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.BilinearSourceNaturality
public import Preliminaries.ModulesOnSites.Sheaf.InverseImageTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison

/-!
# Bilinear pairings and tensor products on sections

## References

* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.PresheafOfModules.ChangeOfRings

universe w v u

namespace DCAG.SheafOfModules

section TensorSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A : Cᵒᵖ ⥤ CommRingCat.{w}} {hA : Presheaf.IsSheaf J (ringPresheaf A)}
  {F G N : SheafOfModules.{w} (commRingSheaf J A hA)}

omit [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- A morphism `t` from the sheaf `F ⊗ G` is sent to its composition with the unit of
sheafification. -/
lemma tensorSheafHomEquivPresheafTensorHom_apply
    (t : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj F).obj G ⟶
        N) :
    tensorSheafHomEquivPresheafTensorHom (hA := hA) t =
      (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).unit.app
            (_root_.PresheafOfModules.tensorObj F.val G.val) ≫ t.val :=
  (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
    ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).homEquiv_unit _ _ t

/-- The morphism from the sheaf `F ⊗ G` of a pairing restricts to that from the presheaf `F ⊗ G`. -/
lemma unit_comp_bilinearEquivTensorSheafHom_val
    (q : { q : moduleSheaf (commRingSheaf J A hA) F ⨯ moduleSheaf (commRingSheaf J A hA) G ⟶
        moduleSheaf (commRingSheaf J A hA) N //
      IsBilinearPairing (commRingSheaf J A hA) q }) :
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).unit.app
            (_root_.PresheafOfModules.tensorObj F.val G.val) ≫
        (bilinearEquivTensorSheafHom (hA := hA) q).val =
      tensorHomOfPairing (hO := hA) q.2 :=
  (tensorSheafHomEquivPresheafTensorHom_apply (hA := hA) (bilinearEquivTensorSheafHom (hA := hA)
      q)).symm.trans
    (Equiv.apply_symm_apply (tensorSheafHomEquivPresheafTensorHom (hA := hA) (F := F) (G := G) (N :=
        N))
      (tensorHomOfPairing (hO := hA) q.2))

/-- The value of a composition of morphisms of presheaves of modules on a section. -/
private lemma app_apply_eq_of_comp_eq {R : Cᵒᵖ ⥤ RingCat.{w}}
    {X Y Z : _root_.PresheafOfModules.{w} R} {φ : X ⟶ Y} {ψ : Y ⟶ Z} {χ : X ⟶ Z}
    (h : φ ≫ ψ = χ) (U : Cᵒᵖ) (x : X.obj U) :
    ψ.app U (φ.app U x) = χ.app U x :=
  (CategoryTheory.comp_apply (PresheafOfModules.Hom.app φ U) (PresheafOfModules.Hom.app ψ U)
    x).symm.trans (CategoryTheory.congr_fun (congrArg (fun m ↦ PresheafOfModules.Hom.app m U) h) x)

/-- The morphism from the sheaf `F ⊗ G` of a pairing `q` sends `a ⊗ b` to `q(a, b)`. -/
lemma bilinearEquivTensorSheafHom_val_app_unit_tmul
    (q : { q : moduleSheaf (commRingSheaf J A hA) F ⨯ moduleSheaf (commRingSheaf J A hA) G ⟶
        moduleSheaf (commRingSheaf J A hA) N //
      IsBilinearPairing (commRingSheaf J A hA) q }) (U : Cᵒᵖ)
    (a : F.val.obj U) (b : G.val.obj U) :
    (bilinearEquivTensorSheafHom (hA := hA) q).val.app U
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).unit.app
            (_root_.PresheafOfModules.tensorObj F.val G.val)).app U
          (a ⊗ₜ[(A ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b)) =
      pairingApp (commRingSheaf J A hA) q.1 U a b :=
  (app_apply_eq_of_comp_eq
      (unit_comp_bilinearEquivTensorSheafHom_val (hA := hA) q) U _).trans
    (tensorHomOfPairing_app_tmul (hO := hA) q.2 U a b)

/-- The pairing of a morphism `t` from the sheaf `F ⊗ G` sends `(a, b)` to `t(a ⊗ b)`. -/
lemma pairingApp_bilinearEquivTensorSheafHom_symm
    (t : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).obj F).obj G ⟶
        N) (U : Cᵒᵖ)
    (a : F.val.obj U) (b : G.val.obj U) :
    pairingApp (commRingSheaf J A hA)
        ((bilinearEquivTensorSheafHom (hA := hA) (F := F) (G := G) (N := N)).symm t).1 U a b =
      t.val.app U
        (((DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction
          ⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) hA⟩).unit.app
            (_root_.PresheafOfModules.tensorObj F.val G.val)).app U
          (a ⊗ₜ[(A ⋙ forget₂ CommRingCat.{w} RingCat.{w}).obj U] b)) :=
  (pairingApp_pairingOfTensorHom (hO := hA)
      (tensorSheafHomEquivPresheafTensorHom (hA := hA) (F := F) (G := G) (N := N) t) U a b).trans
    (app_apply_eq_of_comp_eq
      (tensorSheafHomEquivPresheafTensorHom_apply (hA := hA) t).symm U _).symm

end TensorSheaf

section InverseImage

universe w' v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  (O : Sheaf K RingCat.{w'}) (F G : SheafOfModules.{w'} O)
  (N : SheafOfModules.{w} (inverseImageRingSheaf f O))

/-- The pairing `F × G ⟶ f_* N` of a pairing `q` on inverse images is the unit of `f⁻¹ ⊣ f_*`
followed by the direct image of `q`. -/
lemma inverseImageBilinearEquiv_apply_coe_eq_unit_comp
    (q : { q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F) ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G) ⟶
          moduleSheaf (inverseImageRingSheaf f O) N //
      IsBilinearPairing (inverseImageRingSheaf f O) q }) :
    (inverseImageBilinearEquiv f O F G N q).1 =
      f.adj.unit.app (moduleSheaf O F ⨯ moduleSheaf O G) ≫
        f.pushforward.map
          (prodComparison f.inverseImage (moduleSheaf O F) (moduleSheaf O G) ≫ q.1) :=
  f.adj.homEquiv_unit _ _ _

/-- The pairing `f⁻¹ F × f⁻¹ G ⟶ N` of a pairing `p` to `f_* N` is the inverse image of `p` followed
by the counit of `f⁻¹ ⊣ f_*`. -/
lemma inverseImageBilinearEquiv_symm_apply_coe_eq_comp_counit
    (p : { p : moduleSheaf O F ⨯ moduleSheaf O G ⟶
        moduleSheaf O ((directImageModules f O).obj N) // IsBilinearPairing O p }) :
    ((inverseImageBilinearEquiv f O F G N).symm p).1 =
      (PreservesLimitPair.iso f.inverseImage (moduleSheaf O F) (moduleSheaf O G)).inv ≫
        f.inverseImage.map p.1 ≫
          f.adj.counit.app (moduleSheaf (inverseImageRingSheaf f O) N) :=
  congrArg (fun m ↦ (PreservesLimitPair.iso f.inverseImage (moduleSheaf O F)
    (moduleSheaf O G)).inv ≫ m) (f.adj.homEquiv_counit _ _ _)

end InverseImage

end DCAG.SheafOfModules
