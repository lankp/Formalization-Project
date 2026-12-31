/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposEquivalencePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp

/-!
# Direct images of modules along an endomorphism isomorphic to the identity
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback
open DCAG.Sheaves.RingedToposModules

namespace DCAG.CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] {L : C ⥤ C} (e : 𝟭 C ≅ L)

/-- An isomorphism `𝟭 ≅ L` respects products. -/
lemma hom_app_comp_prodComparison (A B : C) :
    e.hom.app (A ⨯ B) ≫ prodComparison L A B = prod.map (e.hom.app A) (e.hom.app B) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prodComparison_fst, prod.map_fst]
    exact (e.hom.naturality (prod.fst : A ⨯ B ⟶ A)).symm
  · rw [Category.assoc, prodComparison_snd, prod.map_snd]
    exact (e.hom.naturality (prod.snd : A ⨯ B ⟶ B)).symm

/-- An isomorphism `𝟭 ≅ L` respects binary operations. -/
lemma binaryOp_comp_hom_app {A B D : C} (m : A ⨯ B ⟶ D) (m' : L.obj A ⨯ L.obj B ⟶ L.obj D)
    (hm : L.map m = prodComparison L A B ≫ m') :
    m ≫ e.hom.app D = prod.map (e.hom.app A) (e.hom.app B) ≫ m' := by
  rw [← hom_app_comp_prodComparison e A B, Category.assoc, ← hm]
  exact e.hom.naturality m

/-- The product of two morphisms is that of one factor followed by the other. -/
lemma prodMap_id_comp_prodMap_id {A A' B B' : C} (c : A ⟶ A') (t : B ⟶ B') :
    prod.map (𝟙 A) t ≫ prod.map c (𝟙 B') = prod.map c t := by
  rw [prod.map_map, Category.id_comp, Category.comp_id]

end DCAG.CategoryTheory

namespace DCAG.Sheaves.RingedToposModules

universe w v u

open CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  {R : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} R}
  (s : Sheaf.moduleSheaf R M ≅ Sheaf.moduleSheaf R N)

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The inverse of an additive isomorphism of sheaves of sets is additive. -/
lemma moduleAddHom_inv_comm
    (hadd : Sheaf.moduleAddHom R M ≫ s.hom = prod.map s.hom s.hom ≫ Sheaf.moduleAddHom R N) :
    Sheaf.moduleAddHom R N ≫ s.inv = prod.map s.inv s.inv ≫ Sheaf.moduleAddHom R M := by
  exact (CommSq.vert_inv (g := prod.mapIso s s) (h := s) ⟨hadd⟩).w

/-- The inverse of a linear isomorphism of sheaves of sets is linear. -/
lemma moduleSMulHom_inv_comm
    (hsmul : Sheaf.moduleSMulHom R M ≫ s.hom =
      prod.map (𝟙 (Sheaf.ringSheaf R)) s.hom ≫ Sheaf.moduleSMulHom R N) :
    Sheaf.moduleSMulHom R N ≫ s.inv =
      prod.map (𝟙 (Sheaf.ringSheaf R)) s.inv ≫ Sheaf.moduleSMulHom R M := by
  exact (CommSq.vert_inv (g := prod.mapIso (Iso.refl (Sheaf.ringSheaf R)) s) (h := s)
    ⟨hsmul⟩).w

/-- An additive and linear isomorphism of sheaves of sets, as one of sheaves of modules. -/
def isoOfSheafIso
    (hadd : Sheaf.moduleAddHom R M ≫ s.hom = prod.map s.hom s.hom ≫ Sheaf.moduleAddHom R N)
    (hsmul : Sheaf.moduleSMulHom R M ≫ s.hom =
      prod.map (𝟙 (Sheaf.ringSheaf R)) s.hom ≫ Sheaf.moduleSMulHom R N) :
    M ≅ N where
  hom := homEquivSubtype.symm ⟨s.hom, hadd, hsmul⟩
  inv := homEquivSubtype.symm
    ⟨s.inv, moduleAddHom_inv_comm s hadd, moduleSMulHom_inv_comm s hsmul⟩
  hom_inv_id := hom_ext_moduleSheafFunctor
    (((Sheaf.moduleSheafFunctor R).map_comp _ _).trans
      (s.hom_inv_id.trans ((Sheaf.moduleSheafFunctor R).map_id M).symm))
  inv_hom_id := hom_ext_moduleSheafFunctor
    (((Sheaf.moduleSheafFunctor R).map_comp _ _).trans
      (s.inv_hom_id.trans ((Sheaf.moduleSheafFunctor R).map_id N).symm))

/-- The isomorphism of sheaves of sets of `isoOfSheafIso s` is `s`. -/
@[simp]
lemma moduleSheafFunctor_map_isoOfSheafIso_hom (hadd) (hsmul) :
    (Sheaf.moduleSheafFunctor R).map (isoOfSheafIso s hadd hsmul).hom = s.hom := rfl

end DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

section SelfMorphism

variable {Y : RingedTopos.{v, u, w}}
  [Y.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The sheaves of sets of `M` and `k_* M` are isomorphic if `𝟭 ≅ k_*`. -/
def pushforwardModulesSheafIso (k : RingedToposHom Y Y)
    (e : 𝟭 Y.Topos ≅ k.toToposHom.pushforward)
    (M : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)) :
    Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M ≅
      Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
        ((pushforwardModules k).obj M) :=
  e.app (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M)

section

variable (k : RingedToposHom Y Y) (e : 𝟭 Y.Topos ≅ k.toToposHom.pushforward)
  (M : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))

/-- `pushforwardModulesSheafIso` is additive. -/
lemma moduleAddHom_comp_pushforwardModulesSheafIso_hom :
    Sheaf.moduleAddHom ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M ≫
        (pushforwardModulesSheafIso k e M).hom =
      prod.map (pushforwardModulesSheafIso k e M).hom
          (pushforwardModulesSheafIso k e M).hom ≫
        Sheaf.moduleAddHom ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
          ((pushforwardModules k).obj M) :=
  DCAG.CategoryTheory.binaryOp_comp_hom_app e _ _
    (moduleAdd_map_aux' Y.J k.toToposHom.pushforward
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M)

/-- The scalar action of `M`, followed by `pushforwardModulesSheafIso`. -/
private lemma moduleSMulHom_comp_eq_prodMap_comp :
    Sheaf.moduleSMulHom ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M ≫
        (pushforwardModulesSheafIso k e M).hom =
      prod.map
          (e.hom.app (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)))
          (pushforwardModulesSheafIso k e M).hom ≫
        Sheaf.moduleSMulHom
          (pullbackRingSheaf Y.J k.toToposHom.pushforward
            ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
          (pullbackModuleObj Y.J k.toToposHom.pushforward
            ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M) :=
  DCAG.CategoryTheory.binaryOp_comp_hom_app e _ _
    (moduleSMul_map_aux' Y.J k.toToposHom.pushforward
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M)

/-- `pushforwardModulesSheafIso` is linear. -/
lemma moduleSMulHom_comp_pushforwardModulesSheafIso_hom
    (he : Y.forgetRing.map k.fSharp = e.hom.app (Y.forgetRing.obj Y.O)) :
    Sheaf.moduleSMulHom ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M ≫
        (pushforwardModulesSheafIso k e M).hom =
      prod.map (𝟙 (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)))
          (pushforwardModulesSheafIso k e M).hom ≫
        Sheaf.moduleSMulHom ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
          ((pushforwardModules k).obj M) := by
  have h₂ : Sheaf.moduleSMulHom ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
        ((pushforwardModules k).obj M) =
      prod.map ((sheafCompose Y.J (forget RingCat.{w})).map k.structureRingMap)
            (𝟙 (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
              ((pushforwardModules k).obj M))) ≫
          Sheaf.moduleSMulHom
            (pullbackRingSheaf Y.J k.toToposHom.pushforward
              ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
            (pullbackModuleObj Y.J k.toToposHom.pushforward
              ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M) :=
    DCAG.Sheaves.RingedToposModules.moduleSMulHom_restrictScalars _ _
  have h₃ : (sheafCompose Y.J (forget RingCat.{w})).map k.structureRingMap =
      e.hom.app (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)) := he
  refine (moduleSMulHom_comp_eq_prodMap_comp k e M).trans ?_
  refine Eq.symm ((congrArg (fun m ↦ prod.map (𝟙 (Sheaf.ringSheaf
    ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)))
      (pushforwardModulesSheafIso k e M).hom ≫ m) h₂).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m ↦ m ≫ Sheaf.moduleSMulHom
    (pullbackRingSheaf Y.J k.toToposHom.pushforward
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
    (pullbackModuleObj Y.J k.toToposHom.pushforward
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M))
    (DCAG.CategoryTheory.prodMap_id_comp_prodMap_id _ _)).trans ?_
  exact congrArg (fun m ↦ prod.map m (pushforwardModulesSheafIso k e M).hom ≫
    Sheaf.moduleSMulHom
      (pullbackRingSheaf Y.J k.toToposHom.pushforward
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
      (pullbackModuleObj Y.J k.toToposHom.pushforward
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) M)) h₃

/-- The isomorphism `M ≅ k_* M` of sheaves of modules. -/
def pushforwardModulesIsoIdApp
    (he : Y.forgetRing.map k.fSharp = e.hom.app (Y.forgetRing.obj Y.O)) :
    M ≅ (pushforwardModules k).obj M :=
  DCAG.Sheaves.RingedToposModules.isoOfSheafIso (pushforwardModulesSheafIso k e M)
    (moduleAddHom_comp_pushforwardModulesSheafIso_hom k e M)
    (moduleSMulHom_comp_pushforwardModulesSheafIso_hom k e M he)

end

/-- The direct image `k_*` of sheaves of modules is isomorphic to the identity if that of sheaves of
sets is, compatibly with the ring sheaves. -/
def pushforwardModulesIsoId (k : RingedToposHom Y Y)
    (e : 𝟭 Y.Topos ≅ k.toToposHom.pushforward)
    (he : Y.forgetRing.map k.fSharp = e.hom.app (Y.forgetRing.obj Y.O)) :
    𝟭 (SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)) ≅
      pushforwardModules k :=
  NatIso.ofComponents (fun M ↦ pushforwardModulesIsoIdApp k e M he) fun {M N} α ↦
    DCAG.Sheaves.RingedToposModules.hom_ext_moduleSheafFunctor (by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        moduleSheafFunctor_map_pushforwardModules_map]
      exact e.hom.naturality
        ((Sheaf.moduleSheafFunctor
          ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).map α))

end SelfMorphism

end AlgebraicGeometry.RingedToposHom
