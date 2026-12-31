/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackCompMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Adjunction.ConjugateCompTransfer
public import Preliminaries.Categories.Adjunction.TransportEquivalence
public import Preliminaries.Categories.Adjunction.UniqueComp
public import Preliminaries.Categories.Monoidal.ConjugateOplax
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorNaturality
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackCoherence
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardCompMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardIsoSections
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism

/-!
# The isomorphism `(g ∘ f)^* ≅ f^* g^*` is monoidal

## References

* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace DCAG.CategoryTheory

variable {C₀ C₁ C₂ : Type*} [Category C₀] [Category C₁] [Category C₂]

/-- The conjugate of a transformation after a change of the right adjoints along isomorphisms. -/
theorem conjugateEquiv_comp_ofNatIsoRight {F : C₀ ⥤ C₁} {G G' : C₁ ⥤ C₀} {H : C₁ ⥤ C₂}
    {I I' : C₂ ⥤ C₁} {L : C₀ ⥤ C₂} {R R' : C₂ ⥤ C₀} (a : F ⊣ G) (b : H ⊣ I) (c : L ⊣ R)
    (j : G ≅ G') (i : I ≅ I') (k : R ≅ R') (α : L ⟶ F ⋙ H) :
    conjugateEquiv ((a.ofNatIsoRight j).comp (b.ofNatIsoRight i)) (c.ofNatIsoRight k) α =
      (Functor.isoWhiskerLeft I' j).inv ≫ (Functor.isoWhiskerRight i G).inv ≫
        conjugateEquiv (a.comp b) c α ≫ k.hom := by
  rw [Adjunction.comp_ofNatIsoRight_left, Adjunction.comp_ofNatIsoRight_right,
    conjugateEquiv_ofNatIsoRight_right, conjugateEquiv_ofNatIsoRight_left,
    conjugateEquiv_ofNatIsoRight_left]
  simp only [Category.assoc]

end DCAG.CategoryTheory

namespace AlgebraicGeometry.RingedToposHom

universe w v u v' u' v'' u''

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}} {Z : RingedTopos.{v'', u'', w}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [Z.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Z.J AddCommGrpCat.{w}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y) (g : RingedToposHom Y Z)

omit [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The inverse of the isomorphism of the two direct images is the identity on the sheaves of sets.
-/
lemma moduleSheafFunctor_map_toModulesPushforwardIso_inv_app_eq_id
    (M : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))) :
    (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J) Y.O))).map
      (f.toModulesPushforwardIso.inv.app M) =
      𝟙 (f.toToposHom.pushforward.obj
        (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)) M)) := rfl

/-- The isomorphism `g_* f_* ≅ (g ∘ f)_*`. -/
abbrev pushforwardModulesCompIsoToModulesHom :
    DCAG.Sheaves.RingedToposModules.pushforwardModules f.toModulesHom ⋙
        DCAG.Sheaves.RingedToposModules.pushforwardModules g.toModulesHom ≅
      DCAG.Sheaves.RingedToposModules.pushforwardModules (g.comp f).toModulesHom :=
  DCAG.Sheaves.RingedToposModules.pushforwardModulesCompIso f.toModulesHom g.toModulesHom
    (g.comp f).toModulesHom (Iso.refl _)
    ((Category.comp_id _).trans (comp_structureRingMap_underlying g f).symm)

/-- The sheaf of sets of `g_* f_* M`. -/
private abbrev pushforwardCompObj
    (M : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O))) :=
  g.toToposHom.pushforward.obj
    (f.toToposHom.pushforward.obj
      (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)) M))

omit [HasSheafify Z.J AddCommGrpCat.{w}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The isomorphisms `(g ∘ f)^* ≅ f^* g^*` and `g_* f_* ≅ (g ∘ f)_*` are conjugate. -/
theorem conjugateEquiv_pullbackModulesCompIso_hom_eq_pushforwardModulesCompIsoToModulesHom :
    conjugateEquiv
        ((DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules g.toModulesHom).comp
          (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules f.toModulesHom))
        (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules (g.comp f).toModulesHom)
        (pullbackModulesCompIso f g).hom =
      (pushforwardModulesCompIsoToModulesHom f g).hom := by
  have h := (conjugateEquiv_pullbackModulesCompIso_hom f g).symm.trans
    (DCAG.CategoryTheory.conjugateEquiv_comp_ofNatIsoRight
      (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules g.toModulesHom)
      (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules f.toModulesHom)
      (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules (g.comp f).toModulesHom)
      g.toModulesPushforwardIso f.toModulesPushforwardIso (g.comp f).toModulesPushforwardIso
      (pullbackModulesCompIso f g).hom)
  rw [← cancel_mono (g.comp f).toModulesPushforwardIso.hom,
    ← cancel_epi (Functor.isoWhiskerRight f.toModulesPushforwardIso
      (DCAG.Sheaves.RingedToposModules.pushforwardModules g.toModulesHom)).inv,
    ← cancel_epi (Functor.isoWhiskerLeft (pushforwardModules f) g.toModulesPushforwardIso).inv,
    ← h]
  refine NatTrans.ext (funext fun M ↦ ?_)
  refine DCAG.Sheaves.RingedToposModules.hom_ext_moduleSheafFunctor ?_
  have hP : (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O))).map
      ((pushforwardModulesCompIso f g).inv.app M) = 𝟙 (pushforwardCompObj f g M) := rfl
  have hW : (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O))).map
      ((DCAG.Sheaves.RingedToposModules.pushforwardModules g.toModulesHom).map
        (f.toModulesPushforwardIso.inv.app M)) = 𝟙 (pushforwardCompObj f g M) := by
    rw [DCAG.Sheaves.RingedToposModules.moduleSheafFunctor_map_pushforwardModules_map,
      moduleSheafFunctor_map_toModulesPushforwardIso_inv_app_eq_id]
    exact CategoryTheory.Functor.map_id g.toToposHom.pushforward
      (f.toToposHom.pushforward.obj
        (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J) X.O)) M))
  have hQ : (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Z.J) Z.O))).map
      ((pushforwardModulesCompIsoToModulesHom f g).hom.app M) = 𝟙 (pushforwardCompObj f g M) := rfl
  simp only [NatTrans.comp_app, Functor.map_comp, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app, hP, hW, hQ,
    moduleSheafFunctor_map_toModulesPushforwardIso_inv_app_eq_id,
    moduleSheafFunctor_map_toModulesPushforwardIso_hom_app_eq_id]
  exact Sheaf.hom_ext_sections fun _ _ ↦ rfl

section Monoidal

/-- The last of four morphisms may be replaced by an equal one. -/
private lemma comp₃_congr {C : Type*} [Category C] {P Q R S T : C}
    {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S} {t t' : S ⟶ T} (h : t = t') :
    a ≫ b ≫ c ≫ t = a ≫ b ≫ c ≫ t' := by
  rw [h]

/-- An isomorphism may be moved to the other side of an equation. -/
private lemma eq_comp_of_comp_eq_comp_of_hom_inv {C : Type*} [Category C] {P Q R S T : C}
    {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S} {d : P ⟶ T} {e : T ⟶ S} {e' : S ⟶ T}
    (h : a ≫ b ≫ c = d ≫ e) (he : e ≫ e' = 𝟙 _) : d = a ≫ b ≫ c ≫ e' := by
  rw [reassoc_of% h, he, Category.comp_id]

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf
  DCAG.SheafOfModules.RingedToposPullback.pullbackMonoidal

instance isMonoidal_conjugateEquiv_pullbackModulesCompIso_hom :
    NatTrans.IsMonoidal (conjugateEquiv
        ((DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules g.toModulesHom).comp
          (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules f.toModulesHom))
        (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules (g.comp f).toModulesHom)
        (pullbackModulesCompIso f g).hom) := by
  rw [conjugateEquiv_pullbackModulesCompIso_hom_eq_pushforwardModulesCompIsoToModulesHom]
  exact DCAG.Sheaves.RingedToposModules.isMonoidal_pushforwardModulesCompIso_hom _ _ _ _ _

/-- The isomorphism `(g ∘ f)^* ≅ f^* g^*` respects tensor products. -/
theorem pullbackModulesCompIso_hom_app_tensor_comp_δ
    (A B : _root_.SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf Z.O))) :
    (pullbackModulesCompIso f g).hom.app (A ⊗ B) ≫
        f.toModulesHom.pullbackModules.map
          (DCAG.SheafOfModules.RingedToposPullback.pullbackTensorComparison g.toModulesHom A B) ≫
        DCAG.SheafOfModules.RingedToposPullback.pullbackTensorComparison f.toModulesHom
          (g.toModulesHom.pullbackModules.obj A) (g.toModulesHom.pullbackModules.obj B) =
      DCAG.SheafOfModules.RingedToposPullback.pullbackTensorComparison (g.comp f).toModulesHom
          A B ≫
        ((pullbackModulesCompIso f g).hom.app A ⊗ₘ (pullbackModulesCompIso f g).hom.app B) := by
  have h := Adjunction.app_tensor_comp_δ_of_isMonoidal_conjugateEquiv
    ((DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules g.toModulesHom).comp
      (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules f.toModulesHom))
    (DCAG.Sheaves.RingedToposModules.pullbackAdjPushforwardModules (g.comp f).toModulesHom)
    (pullbackModulesCompIso f g).hom A B
  rwa [Functor.OplaxMonoidal.comp_δ] at h

/-- `pullbackTensorIso` for `g ∘ f` in terms of those for `f` and `g`. -/
theorem pullbackTensorIso_hom_app_comp
    (A B : _root_.SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf Z.O))) :
    (DCAG.SheafOfModules.pullbackTensorIso (g.comp f).toModulesHom).hom.app (A, B) =
      (pullbackModulesCompIso f g).hom.app
          ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor Z.O)).obj (A, B)) ≫
        f.toModulesHom.pullbackModules.map
          ((DCAG.SheafOfModules.pullbackTensorIso g.toModulesHom).hom.app (A, B)) ≫
        (DCAG.SheafOfModules.pullbackTensorIso f.toModulesHom).hom.app
          (g.toModulesHom.pullbackModules.obj A, g.toModulesHom.pullbackModules.obj B) ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor X.O).map
            ((pullbackModulesCompIso f g).inv.app A)).app
            (f.toModulesHom.pullbackModules.obj (g.toModulesHom.pullbackModules.obj B)) ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj
            ((g.comp f).toModulesHom.pullbackModules.obj A)).map
            ((pullbackModulesCompIso f g).inv.app B) := by
  have h := pullbackModulesCompIso_hom_app_tensor_comp_δ f g A B
  have hinv : ((pullbackModulesCompIso f g).hom.app A ⊗ₘ (pullbackModulesCompIso f g).hom.app B) ≫
      ((pullbackModulesCompIso f g).inv.app A ⊗ₘ (pullbackModulesCompIso f g).inv.app B) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app, tensorHom_id,
      id_whiskerRight]
  exact (eq_comp_of_comp_eq_comp_of_hom_inv h hinv).trans (comp₃_congr
    (DCAG.SheafOfModules.Strict.tensorHom_eq_tensorSheafBifunctor_map X.O _ _))

end Monoidal

end AlgebraicGeometry.RingedToposHom
