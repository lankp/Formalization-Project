/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkPullbackGerm.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkPullbackAtAPointPair

/-!
# The homomorphism of stalk rings of a pullback on germs

## References

* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.StalkInverseImage DCAG.Sheaves.StalkTransport

attribute [local instance] MorphismOfTopoi.preservesFiniteLimits

noncomputable section

universe w v u v' u' t

namespace DCAG

/-- The two germs of a section correspond. -/
theorem commRingPresheafFiberIso_hom_toPresheafFiber {C : Type t} [Category.{v} C]
    [LocallySmall.{w} C] {J : GrothendieckTopology C} (Φ : J.Point.{w})
    (O : Cᵒᵖ ⥤ CommRingCat.{w}) (U : C) (u : Φ.fiber.obj U) (s : O.obj (op U)) :
    (commRingPresheafFiberIso Φ O).hom.hom
        (Φ.toPresheafFiber U u (O ⋙ forget₂ CommRingCat.{w} RingCat.{w}) s) =
      Φ.toPresheafFiber U u O s :=
  ConcreteCategory.congr_hom
    (Φ.toPresheafFiber_presheafFiberCompIso_hom_app
      (F := forget₂ CommRingCat.{w} RingCat.{w}) U u O) s

end DCAG

namespace DCAG.Sheaves.StalkPullback

variable {X : AlgebraicGeometry.RingedTopos.{v, u, w}}
  {Y : AlgebraicGeometry.RingedTopos.{v', u', w}}
  [LocallySmall.{w} X.C] [LocallySmall.{w} Y.C]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y) (Φ : X.J.Point.{w}) (Ψ : Y.J.Point.{w})
  (e : Ψ.sheafFiber (A := Type w) ≅
    f.toToposHom.inverseImage ⋙ Φ.sheafFiber (A := Type w))

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})] [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The isomorphism `O'_Ψ ≅ (f⁻¹ O')_Φ` takes the germ of a section to that of its inverse image. -/
theorem commRingStalkEquiv_toPresheafFiber (V : Y.C) (v : Ψ.fiber.obj V)
    (s : Y.O.obj.obj (op V)) :
    commRingStalkEquiv f Φ Ψ e (Ψ.toPresheafFiber V v Y.O.obj s) =
      (DCAG.commRingPresheafFiberIso Φ (inverseImageStructure f)).hom.hom
        (ringStalkComparison Φ (inverseImageStructureRing f)
          (e.hom.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
            (Ψ.toPresheafFiber V v
              (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj s))) := by
  have hA : (DCAG.commRingPresheafFiberIso Ψ Y.O.obj).ringCatIsoToRingEquiv
        (ringStalkComparison Ψ (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
          (Ψ.toPresheafFiber V v
            (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj s)) =
      Ψ.toPresheafFiber V v Y.O.obj s := by
    refine Eq.trans (congrArg
      (fun z ↦ (DCAG.commRingPresheafFiberIso Ψ Y.O.obj).ringCatIsoToRingEquiv z)
      (ringStalkComparison_ringGerm Ψ (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) V v s)) ?_
    exact DCAG.commRingPresheafFiberIso_hom_toPresheafFiber Ψ Y.O.obj V v s
  refine Eq.trans (congrArg (fun z ↦
    (DCAG.commRingPresheafFiberIso Φ (inverseImageStructure f)).hom.hom
      (stalkRingEquiv f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) Φ Ψ e z))
    ((RingEquiv.symm_apply_eq _).2 hA.symm)) ?_
  exact congrArg (DCAG.commRingPresheafFiberIso Φ (inverseImageStructure f)).hom.hom
    (stalkRingMap_ringStalkComparison f.toToposHom
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) Φ Ψ e _)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})] [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The homomorphism `O'_Ψ → O_Φ` takes the germ of a section to that of its image under `f♯`. -/
theorem stalkRingMap_toPresheafFiber (V : Y.C) (v : Ψ.fiber.obj V) (s : Y.O.obj.obj (op V)) :
    stalkRingMap f Φ Ψ e (Ψ.toPresheafFiber V v Y.O.obj s) =
      (DCAG.commRingPresheafFiberIso Φ X.O.obj).hom.hom
        (ringStalkComparison Φ (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
          ((Φ.sheafFiber (A := Type w)).map
              ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage)
            (e.hom.app (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
              (Ψ.toPresheafFiber V v
                (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj s)))) := by
  refine Eq.trans (congrArg (fSharpStalk f Φ)
    (commRingStalkEquiv_toPresheafFiber f Φ Ψ e V v s)) ?_
  exact fSharpStalk_commRingPresheafFiberIso_ringStalkComparison f Φ _

end DCAG.Sheaves.StalkPullback
