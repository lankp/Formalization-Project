/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackUnitValue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposUnitStructureMap
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.UnitsSheafInverseImage
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# The isomorphism `f^* O_D ≅ O_C` on sections
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite CategoryTheory.Sheaf AlgebraicGeometry
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe w w' v u v' u'

namespace CategoryTheory.Sheaf

section OneSection

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The global section of a morphism `h` from the unit sheaf is `h(1)`. -/
lemma unitTerminalHomEquiv_eq (R : Sheaf J RingCat.{w}) (M : SheafOfModules.{w} R)
    (h : SheafOfModules.unit R ⟶ M) :
    unitTerminalHomEquiv R M h = ringOneHom R ≫ (moduleSheafFunctor R).map h :=
  hom_ext_sections fun _ _ ↦ rfl

/-- The global section of the identity of the unit sheaf is `1`. -/
lemma unitTerminalHomEquiv_id_eq (R : Sheaf J RingCat.{w}) :
    unitTerminalHomEquiv R (SheafOfModules.unit R) (𝟙 _) = ringOneHom R :=
  (unitTerminalHomEquiv_eq R _ (𝟙 _)).trans
    ((congrArg (fun m ↦ ringOneHom R ≫ m)
      ((moduleSheafFunctor R).map_id _)).trans (Category.comp_id _))

end OneSection

end CategoryTheory.Sheaf

namespace MorphismOfTopoi

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  (g : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))

/-- The inverse image of the section `1` is `1`. -/
lemma inverseImageTerminalIso_inv_comp_map_ringOneHom (O : Sheaf K RingCat.{w'}) :
    (inverseImageTerminalIso g).inv ≫ g.inverseImage.map (Sheaf.ringOneHom O) =
      Sheaf.ringOneHom (inverseImageRingSheaf g O) := by
  have := g.preservesFiniteLimits
  have ht : (inverseImageTerminalIso g).inv ≫
      terminal.from (g.inverseImage.obj (⊤_ (Sheaf K (Type w')))) = 𝟙 _ :=
    terminal.hom_ext _ _
  rw [← DCAG.Sheaves.LocalRingedness.terminalFrom_comp_ringOneHom_pullback J
      g.inverseImage O]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun m ↦ m ≫ Sheaf.ringOneHom (pullbackRingSheaf J g.inverseImage O)) ht).trans
      (Category.id_comp _))

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The global section of the direct image of the adjoint of `m` at `1` is `m(1)`. -/
lemma pushforwardTerminalHomEquiv_ringOneHom_comp_homEquiv (O : Sheaf K RingCat.{w'})
    {E : Sheaf J (Type w)} (m : g.inverseImage.obj (Sheaf.ringSheaf O) ⟶ E) :
    g.pushforwardTerminalHomEquiv E (Sheaf.ringOneHom O ≫ g.adj.homEquiv _ _ m) =
      (inverseImageTerminalIso g).inv ≫ g.inverseImage.map (Sheaf.ringOneHom O) ≫ m :=
  congrArg (fun z ↦ (inverseImageTerminalIso g).inv ≫ z)
    ((g.adj.homEquiv_naturality_left_symm (Sheaf.ringOneHom O) (g.adj.homEquiv _ _ m)).trans
      (congrArg (fun z ↦ g.inverseImage.map (Sheaf.ringOneHom O) ≫ z)
        ((g.adj.homEquiv _ E).symm_apply_apply m)))

end MorphismOfTopoi

namespace DCAG.Sheaves.RingedToposModules

section ToposLevel

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (g : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
  (O : Sheaf K RingCat.{w'})

/-- The bijection of the adjunction `f⁻¹ ⊣ f_*` is `toposModulesHomEquiv`. -/
lemma inverseImageAdjDirectImageModules_homEquiv_eq
    (G : SheafOfModules.{w'} O) (F : SheafOfModules.{w} (inverseImageRingSheaf g O))
    (a : (inverseImageModules g O).obj G ⟶ F) :
    (inverseImageAdjDirectImageModules g O).homEquiv G F a = toposModulesHomEquiv g O G F a :=
  DFunLike.congr_fun (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) G) F) a

/-- The adjoint of a morphism of modules under `f⁻¹ ⊣ f_*` is that of the morphism of sheaves of
sets. -/
lemma moduleSheafFunctor_map_inverseImageAdjDirectImageModules_homEquiv
    {G : SheafOfModules.{w'} O} {F : SheafOfModules.{w} (inverseImageRingSheaf g O)}
    (a : (inverseImageModules g O).obj G ⟶ F) :
    (Sheaf.moduleSheafFunctor O).map ((inverseImageAdjDirectImageModules g O).homEquiv G F a) =
      g.adj.homEquiv _ _
        ((Sheaf.moduleSheafFunctor (inverseImageRingSheaf g O)).map a) :=
  (congrArg (Sheaf.moduleSheafFunctor O).map
      (inverseImageAdjDirectImageModules_homEquiv_eq g O G F a)).trans
    (moduleSheafFunctor_map_toposModulesHomEquiv g O a)

end ToposLevel

end DCAG.Sheaves.RingedToposModules

namespace DCAG.Sheaves.RingedToposModules

open DCAG.SheafOfModules.ChangeOfRings DCAG.Sheaves.FinitePresentation

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : RingedToposHom X Y)

/-- The adjunction of extension and restriction of scalars along `f♯`. -/
abbrev fSharpAdjunction :=
  f.extendRestrictScalarsFSharpAdjunction

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The adjoint of `f^* O_D ≅ O_C` under extension of scalars. -/
lemma fSharpAdjunction_homEquiv_pullbackModulesUnitIso_inv :
    (fSharpAdjunction f).homEquiv _ _ (pullbackModulesUnitIso f).inv =
      (inverseImageModulesUnitIso f).inv ≫
        unitToRestrictScalarsUnit f.fSharpInverseImage :=
  ((fSharpAdjunction f).homEquiv_naturality_left (inverseImageModulesUnitIso f).inv
      (extendScalarsFSharpUnitIso f).hom).trans
    (congrArg (fun m ↦ (inverseImageModulesUnitIso f).inv ≫ m)
      (homEquiv_unitComparison _ (fSharpAdjunction f)))

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The isomorphism of the inverse image of the unit sheaf with the unit sheaf is the identity on
sheaves of sets. -/
lemma moduleSheafFunctor_map_inverseImageModulesUnitIso_inv :
    (Sheaf.moduleSheafFunctor
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
        (inverseImageModulesUnitIso f).inv = 𝟙 _ :=
  (Sheaf.moduleSheafFunctor
    (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map_id _

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The adjoint of `f^* O_D ≅ O_C` under extension of scalars is `f♯` on the sheaves of sets. -/
lemma moduleSheafFunctor_map_fSharpAdjunction_homEquiv :
    (Sheaf.moduleSheafFunctor
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
        ((fSharpAdjunction f).homEquiv _ _ (pullbackModulesUnitIso f).inv) =
      (sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage :=
  (congrArg (Sheaf.moduleSheafFunctor
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
      (fSharpAdjunction_homEquiv_pullbackModulesUnitIso_inv f)).trans
    (((Sheaf.moduleSheafFunctor (inverseImageRingSheaf f.toToposHom
          (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map_comp _ _).trans
      ((congrArg (fun m ↦ m ≫ (Sheaf.moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
            (unitToRestrictScalarsUnit f.fSharpInverseImage))
          (moduleSheafFunctor_map_inverseImageModulesUnitIso_inv f)).trans
        ((Category.id_comp _).trans
          (moduleSheafFunctor_map_unitToRestrictScalarsUnit f.fSharpInverseImage))))

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The bijection of `f^* ⊣ f_*` is that of extension of scalars followed by that of `f⁻¹ ⊣ f_*`. -/
lemma pullbackAdjPushforwardModules_homEquiv_eq
    (k : f.pullbackModules.obj (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ⟶
      SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (pullbackAdjPushforwardModules f).homEquiv _ _ k =
      (inverseImageAdjDirectImageModules f.toToposHom
          (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).homEquiv _ _
        ((fSharpAdjunction f).homEquiv _ _ k) :=
  DFunLike.congr_fun (congrFun (congrFun (Adjunction.comp_homEquiv
    (inverseImageAdjDirectImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (fSharpAdjunction f)) _) _) k

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The adjoint of `f^* O_D ≅ O_C` under `f^* ⊣ f_*` is that of `f♯` on the sheaves of sets. -/
lemma moduleSheafFunctor_map_pullbackAdjPushforwardModules_homEquiv :
    (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
        ((pullbackAdjPushforwardModules f).homEquiv _ _ (pullbackModulesUnitIso f).inv) =
      f.toToposHom.adj.homEquiv _ _
        ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage) :=
  (congrArg (Sheaf.moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
      (pullbackAdjPushforwardModules_homEquiv_eq f (pullbackModulesUnitIso f).inv)).trans
    ((moduleSheafFunctor_map_inverseImageAdjDirectImageModules_homEquiv f.toToposHom
          (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) _).trans
      (congrArg (f.toToposHom.adj.homEquiv _ _)
        (moduleSheafFunctor_map_fSharpAdjunction_homEquiv f)))

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The global section of the adjoint of `f^* O_D ≅ O_C` is `1`. -/
lemma pushforwardModulesUnitHomEquiv_pullbackModulesUnitIso_inv :
    pushforwardModulesUnitHomEquiv f
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        ((pullbackAdjPushforwardModules f).homEquiv _ _ (pullbackModulesUnitIso f).inv) =
      Sheaf.ringOneHom (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  (congrArg (f.toToposHom.pushforwardTerminalHomEquiv
        (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))))
      ((unitTerminalHomEquiv_eq (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) _ _).trans
        (congrArg (fun z ↦ Sheaf.ringOneHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ≫ z)
          (moduleSheafFunctor_map_pullbackAdjPushforwardModules_homEquiv f)))).trans
    ((f.toToposHom.pushforwardTerminalHomEquiv_ringOneHom_comp_homEquiv
          (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) _).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun z ↦ z ≫ (sheafCompose X.J (forget RingCat.{w})).map
              f.fSharpInverseImage)
            (f.toToposHom.inverseImageTerminalIso_inv_comp_map_ringOneHom
              (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).trans
          (Sheaf.ringOneHom_comp_ringSheafMap f.fSharpInverseImage))))

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The two isomorphisms `f^* O_D ≅ O_C` agree. -/
theorem pullbackModulesObjUnitIso_eq :
    pullbackModulesObjUnitIso f = pullbackModulesUnitIso f := by
  have hco : (pullbackModulesObjUnitCorepresentableBy f).homEquiv
      ((pullbackModulesUnitIso f).inv) =
        𝟙 (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
    (Equiv.symm_apply_eq _).mpr
      ((pushforwardModulesUnitHomEquiv_pullbackModulesUnitIso_inv f).trans
        (unitTerminalHomEquiv_id_eq (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).symm)
  exact Iso.ext (((Iso.comp_inv_eq _).mp
    ((pullbackModulesObjUnitIso_hom_comp f _ _).trans hco)).trans (Category.id_comp _))

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The adjoint of `pullbackModulesObjUnitIso` under extension of scalars is `f♯` on the sheaves of
sets. -/
theorem moduleSheafFunctor_map_fSharpAdjunction_homEquiv_pullbackModulesObjUnitIso_inv :
    (Sheaf.moduleSheafFunctor
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
        ((fSharpAdjunction f).homEquiv _ _ (pullbackModulesObjUnitIso f).inv) =
      (sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImage :=
  (congrArg (fun e : SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ≅
        f.pullbackModules.obj (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ↦
      (Sheaf.moduleSheafFunctor
          (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
        ((fSharpAdjunction f).homEquiv _ _ e.inv)) (pullbackModulesObjUnitIso_eq f)).trans
    (moduleSheafFunctor_map_fSharpAdjunction_homEquiv f)

end DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.RingedToposHom

open DCAG.Sheaves.RingedToposModules (
  pullbackModulesObjUnitIso pullbackModulesObjUnitIso_hom_comp
  pullbackModulesObjUnitCorepresentableBy pushforwardModulesUnitHomEquiv
  fSharpAdjunction inverseImageAdjDirectImageModules inverseImageModules
  moduleSheafFunctor_map_inverseImageAdjDirectImageModules_homEquiv)

open DCAG.SheafOfModules.ChangeOfRings (unitToRestrictScalarsUnit
  moduleSheafFunctor_map_unitToRestrictScalarsUnit)

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- The adjoint of `f^* O_D ⟶ O_C` is `O_D ⟶ f_* O_C`. -/
lemma modulesHomEquiv_pullbackUnitStructureMap :
    (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules f.toModulesHom).homEquiv
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (pullbackUnitStructureMap f) =
      unitStructureMap f ≫
        (f.toModulesPushforwardIsoApp
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).inv :=
  (Iso.eq_comp_inv _).mpr
    ((Adjunction.homEquiv_ofNatIsoRight_apply _ _ _).symm.trans
      (homEquiv_pullbackUnitStructureMap f))

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The isomorphism of the two direct images respects global sections. -/
lemma pushforwardModulesUnitHomEquiv_comp_toModulesPushforwardIsoApp_inv
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (b : SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      (pushforwardModules f).obj N) :
    pushforwardModulesUnitHomEquiv f.toModulesHom N
        (b ≫ (f.toModulesPushforwardIsoApp N).inv) =
      f.toToposHom.pushforwardTerminalHomEquiv
          (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)
        (unitTerminalHomEquiv (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
          ((pushforwardModules f).obj N) b) :=
  rfl

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The global section of `O_D ⟶ f_* O_C` is the adjoint of `f♯` at `1`. -/
lemma unitTerminalHomEquiv_unitStructureMap :
    unitTerminalHomEquiv (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
        ((pushforwardModules f).obj
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
        (unitStructureMap f) =
      Sheaf.ringOneHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ≫
        f.toToposHom.adj.homEquiv _ _
          ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImageRing) :=
  (unitTerminalHomEquiv_eq (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) _
      (unitStructureMap f)).trans
    (congrArg (fun z ↦ Sheaf.ringOneHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ≫ z)
      ((moduleSheafFunctor_map_unitStructureMap f).trans (fSharpInverseImageRing_adjunct f)))

/-- The global section of the adjoint of `f^* O_D ⟶ O_C` is `1`. -/
lemma pushforwardModulesUnitHomEquiv_pullbackUnitStructureMap :
    pushforwardModulesUnitHomEquiv f.toModulesHom
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        ((DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules
          f.toModulesHom).homEquiv _ _ (pullbackUnitStructureMap f)) =
      Sheaf.ringOneHom (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  (congrArg (pushforwardModulesUnitHomEquiv f.toModulesHom
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
      (modulesHomEquiv_pullbackUnitStructureMap f)).trans
    ((pushforwardModulesUnitHomEquiv_comp_toModulesPushforwardIsoApp_inv f _
          (unitStructureMap f)).trans
      ((congrArg (f.toToposHom.pushforwardTerminalHomEquiv
            (Sheaf.moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
              (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))))
          (unitTerminalHomEquiv_unitStructureMap f)).trans
        ((f.toToposHom.pushforwardTerminalHomEquiv_ringOneHom_comp_homEquiv
              (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) _).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (fun z ↦ z ≫ (sheafCompose X.J (forget RingCat.{w})).map
                  f.fSharpInverseImageRing)
                (f.toToposHom.inverseImageTerminalIso_inv_comp_map_ringOneHom
                  (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).trans
              (Sheaf.ringOneHom_comp_ringSheafMap f.fSharpInverseImageRing))))))

/-- `pullbackModulesObjUnitIso` is the inverse of `f^* O_D ⟶ O_C`. -/
lemma pullbackModulesObjUnitIso_hom_comp_pullbackUnitStructureMap :
    (pullbackModulesObjUnitIso f.toModulesHom).hom ≫ pullbackUnitStructureMap f =
      𝟙 (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  (pullbackModulesObjUnitIso_hom_comp f.toModulesHom _ (pullbackUnitStructureMap f)).trans
    ((Equiv.symm_apply_eq _).mpr
      ((pushforwardModulesUnitHomEquiv_pullbackUnitStructureMap f).trans
        (unitTerminalHomEquiv_id_eq (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).symm))

/-- The morphism `f^* O_D ⟶ O_C` is an isomorphism. -/
instance isIso_pullbackUnitStructureMap : IsIso (pullbackUnitStructureMap f) :=
  have : IsIso ((pullbackModulesObjUnitIso f.toModulesHom).hom ≫
      pullbackUnitStructureMap f) :=
    (pullbackModulesObjUnitIso_hom_comp_pullbackUnitStructureMap f) ▸ inferInstance
  IsIso.of_isIso_comp_left (pullbackModulesObjUnitIso f.toModulesHom).hom
    (pullbackUnitStructureMap f)

end AlgebraicGeometry.RingedToposHom
