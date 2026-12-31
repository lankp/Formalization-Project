/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Pullback
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlatComp
public import Preliminaries.CommutativeAlgebra.QuasiFinite.Descent
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Sheaf.TensorLocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.TensorRaisedSymmetry
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.MoreOnAlgebra.FaithfullyFlatDescent
public import Preliminaries.SetTheory.EssentiallySmallSchemes
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits
public import Preliminaries.Topology.Separation.IsolatedPoint

/-!
# Tensor products of sheaves of modules of finite type

## References

* [Stacks Project, Tag 03L6](https://stacks.math.columbia.edu/tag/03L6)
-/

public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory

universe u v w

namespace DCAG.SheafOfModules.TensorLocalProperties

section Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The isomorphism `M ⊗ O ≅ M`. -/
private noncomputable def tensorUnitIso (R : Sheaf J CommRingCat.{w})
    (M : _root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M).obj
        (_root_.SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf R))) ≅ M :=
  (DCAG.SheafOfModules.Tensor.sheafification R).mapIso (ρ_ M.val) ≪≫
    (asIso (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R).counit).app M

/-- The tensor product of the free sheaves on `I` and `K` is that on `I × K`. -/
private noncomputable def freeTensorIso (R : Sheaf J CommRingCat.{w}) (I K : Type w) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj (_root_.SheafOfModules.free
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R) I)).obj
              (_root_.SheafOfModules.free
          (R := DCAG.SheafOfModules.Tensor.ringSheaf R) K)) ≅
      _root_.SheafOfModules.free
        (R := DCAG.SheafOfModules.Tensor.ringSheaf R) (I × K) := by
  let Rsh := DCAG.SheafOfModules.Tensor.ringSheaf R
  let T := (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj
    (_root_.SheafOfModules.free (R := Rsh) I)
  let _ : PreservesColimitsOfSize.{w, w} T :=
    TensorColimits.tensorLeft_preservesColimits J R _
  let _ : PreservesColimitsOfShape (Discrete K) T :=
    (inferInstance : PreservesColimitsOfSize.{w, w} T).preservesColimitsOfShape
  let F := _root_.SheafOfModules.freeFunctor (R := Rsh)
  have hT : IsColimit (T.mapCocone (_root_.SheafOfModules.freeCofan (R := Rsh) K)) :=
    isColimitOfPreserves T (_root_.SheafOfModules.isColimitFreeCofan (R := Rsh) K)
  have hF : IsColimit (F.mapCocone (typeProdCocone I K)) :=
    isColimitOfPreserves F (isColimitTypeProdCocone I K)
  let η : Discrete.functor (fun _ : K ↦ _root_.SheafOfModules.unit Rsh) ⋙ T ≅
      Discrete.functor (fun _ : K ↦ I) ⋙ F :=
    Discrete.natIso fun _ ↦ tensorUnitIso R (_root_.SheafOfModules.free (R := Rsh) I)
  exact hT.coconePointsIsoOfNatIso hF η ≪≫ F.mapIso (Equiv.prodComm K I).toIso

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
private lemma tensorMap_epi (ring : Sheaf J CommRingCat.{w})
    {left leftTarget right rightTarget : _root_.SheafOfModules.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf ring)}
    (leftHom : left ⟶ leftTarget) (rightHom : right ⟶ rightTarget) [Epi leftHom] [Epi rightHom] :
    Epi (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} ring).map leftHom).app right ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} ring).obj leftTarget).map rightHom)
          := by
  have preserves_epi : ∀ (T : _root_.SheafOfModules.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf ring) ⥤
      _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf ring))
      [PreservesColimitsOfSize.{w, w} T] {a b : _root_.SheafOfModules.{w}
        (DCAG.SheafOfModules.Tensor.ringSheaf ring)} (h : a ⟶ b) [Epi h], Epi (T.map h) := by
    intro T _ a b h _
    have : PreservesColimitsOfSize.{0, 0} T := preservesColimitsOfSize_shrink _
    exact preserves_epi_of_preservesColimit T h
  have _ : PreservesColimitsOfSize.{w, w}
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} ring).flip.obj right) :=
    TensorRaised.tensorRightRaised_preservesColimits.{u, v, w, w} ring right
  have _ : PreservesColimitsOfSize.{w, w}
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} ring).obj leftTarget) :=
    TensorColimits.tensorLeft_preservesColimits J ring leftTarget
  have _ : Epi (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} ring).map leftHom).app
      right) :=
    preserves_epi ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} ring).flip.obj right)
      leftHom
  have _ := preserves_epi
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} ring).obj leftTarget) rightHom
  exact epi_comp _ _

/-- The tensor products of generators generate the tensor product. -/
private noncomputable def tensorGeneratingSections {R : Sheaf J CommRingCat.{w}}
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (s : F.GeneratingSections) (t : G.GeneratingSections) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj F).obj G).GeneratingSections
        := by
  let rightFree := _root_.SheafOfModules.free
    (R := DCAG.SheafOfModules.Tensor.ringSheaf R) t.I
  let tensorMap :=
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).map s.π).app rightFree ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj F).map t.π
  have tensorMapEpi : Epi tensorMap := tensorMap_epi R s.π t.π
  refine ⟨s.I × t.I,
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj F).obj G).freeHomEquiv
      ((freeTensorIso R s.I t.I).inv ≫ tensorMap), ?_⟩
  rw [Equiv.symm_apply_apply]
  exact epi_comp _ _

end Tensor

section Restrict

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The restrictions of generators generate. -/
private noncomputable def generatingSectionsRestrict {R : Sheaf J RingCat.{w}}
    {M : _root_.SheafOfModules.{w} R} {V U : C} (f : V ⟶ U)
    (s : (M.over U).GeneratingSections) : (M.over V).GeneratingSections :=
  letI : HasSheafify (J.over V) AddCommGrpCat.{w} :=
    AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  letI : PreservesColimitsOfSize.{w, w} (_root_.SheafOfModules.overMap R f) :=
    overMap_preservesColimits R f
  _root_.SheafOfModules.GeneratingSections.equivOfIso
    ((_root_.SheafOfModules.overFunctorMap R f).app M)
    (s.map (_root_.SheafOfModules.overMap R f)
      (_root_.SheafOfModules.overMapUnitIso f).symm)

end Restrict

section Slice

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- Sheaves of commutative rings on a localized site are sheaves of rings. -/
instance hasSheafCompose_over (U : C) :
    (J.over U).HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w}) :=
  letI : PreservesLimitsOfSize.{v, max u v} (forget₂ CommRingCat.{w} RingCat.{w}) :=
    AlgebraicGeometry.preservesLimitsOfSize_forget₂_commRingCat_ringCat
  hasSheafCompose_of_preservesLimitsOfSize (J.over U)

variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The tensor product commutes with restriction to an object. -/
noncomputable def tensorOverIso (O : Sheaf J CommRingCat.{w}) (U : C)
    (F G : _root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor (O.over U)).obj (F.over U)).obj (G.over U) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj F).obj G).over U := by
  let R := DCAG.SheafOfModules.Tensor.ringSheaf O
  let L := presheafRestriction R.obj U
  let pf := PresheafOfModules.pushforward₀OfCommRingCat.{w} (Over.forget U) O.obj
  letI : MonoidalCategory (PresheafOfModules.{w} (R.over U).obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := (Over.forget U).op ⋙ O.obj)
  let P := F.val ⊗ G.val
  let f := tensorSheafificationUnit (O.over U) ((F.over U).val ⊗ (G.over U).val)
  let g := L.map (tensorSheafificationUnit O P)
  let e : (F.over U).val ⊗ (G.over U).val ≅ L.obj P :=
    Functor.Monoidal.μIso pf F.val G.val
  have hfi : PresheafOfModules.IsLocallyInjective (J.over U) f :=
    isLocallyInjective_tensorSheafificationUnit (O.over U) _
  have hfs : PresheafOfModules.IsLocallySurjective (J.over U) f :=
    isLocallySurjective_tensorSheafificationUnit (O.over U) _
  have := isLocallyInjective_tensorSheafificationUnit O P
  have := isLocallySurjective_tensorSheafificationUnit O P
  have hgi : PresheafOfModules.IsLocallyInjective (J.over U) g :=
    isLocallyInjective_presheafRestriction_map U (tensorSheafificationUnit O P)
  have hgs : PresheafOfModules.IsLocallySurjective (J.over U) g :=
    isLocallySurjective_presheafRestriction_map U (tensorSheafificationUnit O P)
  exact isoOfIsLocallyBijective (hfi := hfi) (hfs := hfs) (hgi := hgi) (hgs := hgs)
    (R := R.over U) f g e

/-- Generators of `F|_U` and `G|_U` give generators of `(F ⊗ G)|_U`. -/
private noncomputable def tensorOverGeneratingSections (O : Sheaf J CommRingCat.{w}) (U : C)
    (F G : _root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf O))
    (s : (F.over U).GeneratingSections) (t : (G.over U).GeneratingSections) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor O).obj F).obj G).over U).GeneratingSections :=
  _root_.SheafOfModules.GeneratingSections.equivOfIso (tensorOverIso O U F G)
    (tensorGeneratingSections (R := O.over U) (F.over U) (G.over U) s t)

/-- The tensor product of two sheaves of modules of finite type is of finite type. -/
@[stacks 03L6 "finite_type", instance]
theorem tensorSheaf_isFiniteType (X : AlgebraicGeometry.RingedSite.{u, v, w})
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : X.C, HasWeakSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (F G : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    [_root_.SheafOfModules.IsFiniteType F] [_root_.SheafOfModules.IsFiniteType G] :
    _root_.SheafOfModules.IsFiniteType
      (((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj F).obj G) := by
  classical
  obtain ⟨qF, hqF⟩ := _root_.SheafOfModules.IsFiniteType.exists_localGeneratorsData F
  obtain ⟨qG, hqG⟩ := _root_.SheafOfModules.IsFiniteType.exists_localGeneratorsData G
  let I := Σ i : qF.I, Σ j : qG.I,
    {V : X.C // Nonempty ((V ⟶ qF.X i) × (V ⟶ qG.X j))}
  let Y (z : I) := z.2.2.1
  let gens (z : I) :=
    tensorOverGeneratingSections X.O (Y z) F G
      (generatingSectionsRestrict (Classical.choice z.2.2.2).1 (qF.generators z.1))
      (generatingSectionsRestrict (Classical.choice z.2.2.2).2 (qG.generators z.2.1))
  refine ⟨{ I := I, X := Y, generators := gens, coversTop := ?_ }, ⟨fun z ↦ ?_⟩⟩
  · intro W
    exact X.J.transitive (qF.coversTop W) (Sieve.ofObjects Y W) (by
      intro V f hf
      refine X.J.superset_covering ?_ (qG.coversTop V)
      intro Z g hg
      obtain ⟨i, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff qF.X f).mp hf
      obtain ⟨j, ⟨c⟩⟩ := (Sieve.mem_ofObjects_iff qG.X g).mp hg
      exact (Sieve.mem_ofObjects_iff Y (g ≫ f)).2 ⟨⟨i, j, Z, ⟨(g ≫ b, c)⟩⟩, ⟨𝟙 Z⟩⟩)
  · have _ : (qF.generators z.1).IsFiniteType := hqF.isFiniteType z.1
    have _ : (qG.generators z.2.1).IsFiniteType := hqG.isFiniteType z.2.1
    refine ⟨?_⟩
    change Finite ((qF.generators z.1).I × (qG.generators z.2.1).I)
    infer_instance

end Slice

end DCAG.SheafOfModules.TensorLocalProperties

end
