/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Colimit/HomComplexBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.CochainBaseChange
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ComplexDescent
import Preliminaries.MoreOnAlgebra.Perfect.Local
import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Representative
import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso

/-!
# Base change of Hom complexes

For a bounded above complex `P` of finite free modules and a bounded complex `F`, base change
commutes with the Hom complex of `P` and `F`. Its homology in degree zero is the group of morphisms
from `P` to `F` in the derived category, and base change of homology classes is that of morphisms.

A homomorphism of rings acts on complexes of modules over different rings; these are compared as
complexes of abelian groups.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open DCAG.TorAmplitude
open scoped TensorProduct

namespace PseudoCoherence

open DCAG.RelativelyPerfect (homCochainBaseChange homCochainBaseChange_bijective
    homCochainBaseChange_tmul homCochainExtendScalars homComplexBaseChange)
open CochainComplex (HomComplex HomComplexR)
open CochainComplex.HomComplex (Cochain Cocycle CohomologyClass)
open DCAG.HomComplex (TensorHomMap.precomp TensorHomMap.postcomp)

universe uI uJ uR uA uM

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CochainComplex.DerivedTensor.instIsLeftAdjointModuleCatExtensionScalars

section HomComplexBaseChange

universe u v w

open scoped ChangeOfRings

open scoped ModuleCat.Algebra

attribute [local instance] CochainComplex.HomComplex.Cochain.isScalarTower

/-- The isomorphism for a composition of extensions of scalars on `1 ⊗ (1 ⊗ m)`. -/
private lemma extendScalarsComp_inv_app_one_tmul
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (M : ModuleCat.{max u w} A) (m : M) :
    (ModuleCat.extendScalarsComp.{u, max u w} f g).inv.app M
      ((1 : C) ⊗ₜ[B, g] ((1 : B) ⊗ₜ[A, f] m)) =
        (1 : C) ⊗ₜ[A, g.comp f] m := by
  exact (congrArg _ (ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m).symm).trans
    (ConcreteCategory.congr_hom
      ((ModuleCat.extendScalarsComp.{u, max u w} f g).hom_inv_id_app M) _)

/-- The isomorphism for a composition of extensions of scalars on `1 ⊗ (b ⊗ m)`. -/
private lemma extendScalarsComp_inv_app_one_tmul_tmul
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (M : ModuleCat.{max u w} A) (b : B) (m : M) :
    (ModuleCat.extendScalarsComp.{u, max u w} f g).inv.app M
      ((1 : C) ⊗ₜ[B, g] (b ⊗ₜ[A, f] m)) = (g b) ⊗ₜ[A, g.comp f] m := by
  let := f.toAlgebra
  let := g.toAlgebra
  have hb : b ⊗ₜ[A, f] m = b • ((1 : B) ⊗ₜ[A, f] m) :=
    ((ModuleCat.ExtendScalars.smul_tmul f b 1 m).trans
      (congrArg (· ⊗ₜ[A, f] m) (mul_one b))).symm
  have ht : (1 : C) ⊗ₜ[B, g] (b ⊗ₜ[A, f] m) =
      g b • ((1 : C) ⊗ₜ[B, g] ((1 : B) ⊗ₜ[A, f] m)) :=
    (congrArg (fun y : (ModuleCat.extendScalars.{u, u, max u w} f).obj M ↦
      (1 : C) ⊗ₜ[B, g] y) hb).trans (TensorProduct.tmul_smul b (1 : C) _)
  refine (congrArg ((ModuleCat.extendScalarsComp.{u, max u w} f g).inv.app M) ht).trans ?_
  refine (map_smul ((ModuleCat.extendScalarsComp.{u, max u w} f g).inv.app M).hom (g b) _).trans ?_
  refine (congrArg (g b • ·) (extendScalarsComp_inv_app_one_tmul f g M m)).trans ?_
  exact (ModuleCat.ExtendScalars.smul_tmul (g.comp f) (g b) 1 m).trans
    (congrArg (· ⊗ₜ[A, g.comp f] m) (mul_one (g b)))

/-- The components of a cochain composed with morphisms of complexes on both sides. -/
private lemma homComplexPrePostcomp_v {R : Type u} [CommRing R]
    {P F P' F' : CochainComplex (ModuleCat.{v} R) ℤ}
    (a : P' ⟶ P) (b : F ⟶ F') (n : ℤ)
    (z : Cochain P F n) (p q : ℤ) (hpq : p + n = q) :
    (((TensorHomMap.precomp R P' P F a ≫ TensorHomMap.postcomp R
      P' F F' b).f n z).v p q hpq) =
      a.f p ≫ z.v p q hpq ≫ b.f q := by
  change (((Cochain.ofHom a).comp z (zero_add n)).comp
    (Cochain.ofHom b) (add_zero n)).v p q hpq = _
  simp only [Cochain.comp_zero_cochain_v,
    Cochain.zero_cochain_comp_v,
    Cochain.ofHom_v, Category.assoc]

/-- The base change of cochains along `f` and then along `g` is that along `g ∘ f`, on elements. -/
private lemma homCochainBaseChange_comp_apply
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (P F : CochainComplex (ModuleCat.{max u w} A) ℤ) (n p q : ℤ) (hpq : p + n = q)
    (z : Cochain P F n) (x : P.X p) :
    let Ef := (ModuleCat.extendScalars.{u, u, max u w} f).mapHomologicalComplex (.up ℤ)
    (ModuleCat.extendScalarsComp.{u, max u w} f g).inv.app (F.X q)
      (((homCochainBaseChange g (Ef.obj P) (Ef.obj F) n)
        ((1 : C) ⊗ₜ[B, g] (homCochainBaseChange f P F n ((1 : B) ⊗ₜ[A, f] z)))).v p q hpq
          ((ModuleCat.extendScalarsComp.{u, max u w} f g).hom.app (P.X p)
            ((1 : C) ⊗ₜ[A, g.comp f] x))) =
      ((homCochainBaseChange (g.comp f) P F n)
        ((ModuleCat.extendScalarsComp.{u, max u w} f g).inv.app
          ((HomComplexR A P F).X n)
          ((1 : C) ⊗ₜ[B, g] ((1 : B) ⊗ₜ[A, f] z)))).v p q hpq
            ((1 : C) ⊗ₜ[A, g.comp f] x) := by
  intro Ef
  refine (congrArg (fun y ↦ (ModuleCat.extendScalarsComp.{u, max u w} f g).inv.app (F.X q)
    (((homCochainBaseChange g (Ef.obj P) (Ef.obj F) n) ((1 : C) ⊗ₜ[B, g]
      (homCochainBaseChange f P F n ((1 : B) ⊗ₜ[A, f] z)))).v p q hpq y))
        (ModuleCat.extendScalarsComp_hom_app_one_tmul f g (P.X p) x)).trans ?_
  refine Eq.trans ?_ (congrArg (fun y : (ModuleCat.extendScalars.{u, u, max u w} (g.comp f)).obj
    ((HomComplexR A P F).X n) ↦ ((homCochainBaseChange (g.comp f) P F n) y).v p q hpq
      ((1 : C) ⊗ₜ[A, g.comp f] x)) (extendScalarsComp_inv_app_one_tmul f g
        ((HomComplexR A P F).X n) z)).symm
  have h₁ := homCochainBaseChange_tmul g (Ef.obj P) (Ef.obj F) n p q hpq
    (1 : C) (1 : C) (homCochainBaseChange f P F n ((1 : B) ⊗ₜ[A, f] z))
      ((1 : B) ⊗ₜ[A, f] x)
  have h₂ := (homCochainBaseChange_tmul f P F n p q hpq (1 : B) (1 : B) z x).trans
    (congrArg (· ⊗ₜ[A, f] (z.v p q hpq).hom x) (one_mul (1 : B)))
  have h₃ := (homCochainBaseChange_tmul (g.comp f) P F n p q hpq (1 : C) (1 : C) z x).trans
    (congrArg (· ⊗ₜ[A, g.comp f] (z.v p q hpq).hom x) (one_mul (1 : C)))
  refine (congrArg ((ModuleCat.extendScalarsComp.{u, max u w} f g).inv.app (F.X q))
    (h₁.trans (congrArg₂ (fun (c : C) (y : (Ef.obj F).X q) ↦ c ⊗ₜ[B, g] y)
      (one_mul 1) h₂))).trans ?_
  exact (extendScalarsComp_inv_app_one_tmul f g (F.X q) ((z.v p q hpq).hom x)).trans h₃.symm

/-- The base change of Hom complexes along `f` and then along `g` is that along `g ∘ f`. -/
private lemma homComplexBaseChange_comp
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (P F : CochainComplex (ModuleCat.{max u w} A) ℤ) :
    let Ef := (ModuleCat.extendScalars.{u, u, max u w} f).mapHomologicalComplex (.up ℤ)
    let Eg := (ModuleCat.extendScalars.{u, u, max u w} g).mapHomologicalComplex (.up ℤ)
    let Efg := (ModuleCat.extendScalars.{u, u, max u w} (g.comp f)).mapHomologicalComplex (.up ℤ)
    let e : Efg ≅ Ef ⋙ Eg := NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsComp.{u, max u w} f g) (.up ℤ)
    Eg.map (homComplexBaseChange f P F) ≫
      homComplexBaseChange g (Ef.obj P) (Ef.obj F) ≫
      TensorHomMap.precomp C (Efg.obj P) (Eg.obj (Ef.obj P)) (Eg.obj (Ef.obj F))
        (e.hom.app P) ≫
      TensorHomMap.postcomp C (Efg.obj P) (Eg.obj (Ef.obj F)) (Efg.obj F)
        (e.inv.app F) =
        e.inv.app (HomComplexR A P F) ≫ homComplexBaseChange (g.comp f) P F := by
  dsimp only
  refine HomologicalComplex.hom_ext _ _ fun n ↦
    ((ModuleCat.extendRestrictScalarsAdj.{max u w} g).homEquiv _ _).injective
      (ModuleCat.ExtendScalars.hom_ext fun z ↦ Cochain.ext _ _ fun p q hpq ↦ ?_)
  refine (homComplexPrePostcomp_v _ _ n _ p q hpq).trans
    (ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_)
  exact homCochainBaseChange_comp_apply f g P F n p q hpq z x

/-- The base change map of the Hom complex is an isomorphism for a complex `P` of finite free
modules and a bounded complex `F`. -/
lemma isIso_homComplexBaseChange
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) (a b : ℤ)
    [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)] :
    IsIso (homComplexBaseChange f P F) := by
  have (n : ℤ) : IsIso ((homComplexBaseChange f P F).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (homCochainBaseChange_bijective f P F a b n)
  exact
    HomologicalComplex.Hom.isIso_of_components _

end HomComplexBaseChange

section HomComplexHomology

universe u v w

attribute [local instance] CochainComplex.HomComplex.Cochain.isScalarTower
open scoped ModuleCat.Algebra ChangeOfRings
universe t

/-- The map of Hom complexes of an additive functor. -/
private def homComplexMap {C : Type u} {D : Type w}
    [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
    (Φ : C ⥤ D) [Φ.Additive] (P F : CochainComplex C ℤ) :
    HomComplex P F ⟶
      CochainComplex.HomComplex
        ((Φ.mapHomologicalComplex (.up ℤ)).obj P)
        ((Φ.mapHomologicalComplex (.up ℤ)).obj F) where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z ↦ z.map Φ
      map_zero' := Cochain.map_zero P F n Φ
      map_add' := fun z t ↦ Cochain.map_add z t Φ }
  comm' i j hij := by
    ext z
    exact CochainComplex.HomComplex.δ_map i j z Φ

/-- `homComplexMap` on the cochain of a morphism of complexes. -/
private lemma homComplexMap_ofHom {C : Type u} {D : Type w}
    [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
    (Φ : C ⥤ D) [Φ.Additive] {P F : CochainComplex C ℤ} (g : P ⟶ F) :
    (homComplexMap Φ P F).f 0 (Cochain.ofHom g) =
      Cochain.ofHom ((Φ.mapHomologicalComplex (.up ℤ)).map g) :=
  Cochain.map_ofHom P F g Φ

/-- The cochain of a morphism composed with morphisms on both sides. -/
private lemma homComplexPrePostcomp_ofHom {R : Type u} [CommRing R]
    {P F P' F' : CochainComplex (ModuleCat.{v} R) ℤ}
    (a : P' ⟶ P) (b : F ⟶ F') (g : P ⟶ F) :
    ((TensorHomMap.precomp R P' P F a ≫ TensorHomMap.postcomp R
      P' F F' b).f 0)
      (Cochain.ofHom g) =
        Cochain.ofHom (a ≫ g ≫ b) := by
  change ((Cochain.ofHom a).comp
    (Cochain.ofHom g) (zero_add 0)).comp
      (Cochain.ofHom b) (add_zero 0) = _
  simp only [← Cochain.ofHom_comp, Category.assoc]

/-- The map from a complex to its extension of scalars, as complexes of abelian groups. -/
private def extensionScalarsUnitComplex {A : Type u} {B : Type w}
    [CommRing A] [CommRing B] (f : A →+* B)
    {ι : Type t} {shape : ComplexShape ι}
    (E : HomologicalComplex (ModuleCat.{max w v} A) shape) :
    ((forget₂ (ModuleCat.{max w v} A) Ab).mapHomologicalComplex shape).obj E ⟶
      ((forget₂ (ModuleCat.{max w v} B) Ab).mapHomologicalComplex shape).obj
        (((ModuleCat.extendScalars.{u, w, max w v} f).mapHomologicalComplex shape).obj E) :=
  ((forget₂ (ModuleCat.{max w v} A) Ab).mapHomologicalComplex shape).map
    ((NatTrans.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj.{v} f).unit shape).app E)

/-- `extensionScalarsUnitComplex` is natural. -/
private lemma extensionScalarsUnitComplex_naturality {A : Type u} {B : Type w}
    [CommRing A] [CommRing B] (f : A →+* B)
    {ι : Type t} {shape : ComplexShape ι}
    {E E' : HomologicalComplex (ModuleCat.{max w v} A) shape} (φ : E ⟶ E') :
    ((forget₂ (ModuleCat.{max w v} A) Ab).mapHomologicalComplex shape).map φ ≫
        extensionScalarsUnitComplex f E' =
      extensionScalarsUnitComplex f E ≫
        ((forget₂ (ModuleCat.{max w v} B) Ab).mapHomologicalComplex shape).map
          (((ModuleCat.extendScalars.{u, w, max w v} f).mapHomologicalComplex shape).map φ) := by
  ext i x
  rfl

/-- The base change map of the Hom complex extends the map of Hom complexes of the extension of
scalars. -/
private lemma extensionScalarsUnitComplex_homComplexBaseChange {A : Type u} {B : Type w}
    [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{max w v} A) ℤ) :
    extensionScalarsUnitComplex f (HomComplexR A P F) ≫
      ((forget₂ (ModuleCat.{max w v} B) Ab).mapHomologicalComplex (.up ℤ)).map
        (homComplexBaseChange f P F) =
      homComplexMap (ModuleCat.extendScalars.{u, w, max w v} f) P F := by
  ext n z
  change homCochainBaseChange f P F n ((1 : B) ⊗ₜ[A, f] z) = z.map _
  let := f.toAlgebra
  change LinearMap.liftBaseChange B (homCochainExtendScalars f P F n)
    ((1 : B) ⊗ₜ[A] z) = _
  exact (LinearMap.liftBaseChange_tmul ..).trans (one_smul _ _)

private lemma comp_comp_map_comp_map {D E : Type*} [Category* D] [Category* E] (G : D ⥤ E)
    {X Y : E} {P Q R S : D} {a : X ⟶ Y} {u : X ⟶ G.obj P} {v : Y ⟶ G.obj Q} {h : P ⟶ Q}
    {k : Q ⟶ R} {l : R ⟶ S} {m : P ⟶ S} (hn : a ≫ v = u ≫ G.map h) (hc : h ≫ k ≫ l = m) :
    a ≫ (v ≫ G.map k) ≫ G.map l = u ≫ G.map m := by
  rw [← hc, Category.assoc, reassoc_of% hn, G.map_comp, G.map_comp]

/-- `homComplexBaseChange_comp` for complexes of abelian groups. -/
private lemma homComplexBaseChange_naturality_underlying
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (P F : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    let Ef := (ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)
    let Eg := (ModuleCat.extendScalars.{u, u, max u v} g).mapHomologicalComplex (.up ℤ)
    let Efg := (ModuleCat.extendScalars.{u, u, max u v} (g.comp f)).mapHomologicalComplex (.up ℤ)
    let e : Efg ≅ Ef ⋙ Eg := NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsComp.{u, max u v} f g) (.up ℤ)
    let UB := (forget₂ (ModuleCat.{max u v} B) Ab).mapHomologicalComplex (.up ℤ)
    let UC := (forget₂ (ModuleCat.{max u v} C) Ab).mapHomologicalComplex (.up ℤ)
    UB.map (homComplexBaseChange f P F) ≫
      homComplexMap (ModuleCat.extendScalars.{u, u, max u v} g) (Ef.obj P) (Ef.obj F) ≫
      UC.map (TensorHomMap.precomp C (Efg.obj P) (Eg.obj (Ef.obj P)) (Eg.obj
        (Ef.obj F)) (e.hom.app
        P) ≫
        TensorHomMap.postcomp C (Efg.obj P) (Eg.obj (Ef.obj F)) (Efg.obj F)
          (e.inv.app F)) =
      extensionScalarsUnitComplex g (Ef.obj (HomComplexR A P F)) ≫
        UC.map (e.inv.app (HomComplexR A P F) ≫
          homComplexBaseChange (g.comp f) P F) := by
  dsimp only
  rw [← extensionScalarsUnitComplex_homComplexBaseChange]
  exact comp_comp_map_comp_map ((forget₂ (ModuleCat.{max u v} C) Ab).mapHomologicalComplex (.up ℤ))
    (extensionScalarsUnitComplex_naturality g (homComplexBaseChange f P F))
    (homComplexBaseChange_comp f g P F)

universe s

/-- The map in homology of a morphism of complexes of abelian groups between complexes of modules
over different rings. -/
private def homologyForgetMap
    {R : Type u} {S : Type w} [Ring R] [Ring S]
    {ι : Type t} {shape : ComplexShape ι}
    {E : HomologicalComplex (ModuleCat.{v} R) shape}
    {F : HomologicalComplex (ModuleCat.{v} S) shape}
    (ψ : ((forget₂ (ModuleCat.{v} R) Ab).mapHomologicalComplex shape).obj E ⟶
      ((forget₂ (ModuleCat.{v} S) Ab).mapHomologicalComplex shape).obj F)
    (i : ι) :
    (forget₂ (ModuleCat.{v} R) Ab).obj (E.homology i) ⟶
      (forget₂ (ModuleCat.{v} S) Ab).obj (F.homology i) :=
  ((E.sc i).mapHomologyIso (forget₂ (ModuleCat.{v} R) Ab)).inv ≫
    HomologicalComplex.homologyMap ψ i ≫
      ((F.sc i).mapHomologyIso (forget₂ (ModuleCat.{v} S) Ab)).hom

private lemma inv_comp_comp_comp_hom {D : Type*} [Category* D] {X Y Z X' Y' Z' : D} (e₁ : X' ≅ X)
    (e₂ : Y' ≅ Y) (e₃ : Z' ≅ Z) (x : X' ⟶ Y') (y : Y' ⟶ Z') :
    e₁.inv ≫ (x ≫ y) ≫ e₃.hom = (e₁.inv ≫ x ≫ e₂.hom) ≫ e₂.inv ≫ y ≫ e₃.hom := by simp

/-- `homologyForgetMap` is functorial. -/
private lemma homologyForgetMap_comp
    {R : Type u} {S : Type w} {T : Type s} [Ring R] [Ring S] [Ring T]
    {ι : Type t} {shape : ComplexShape ι}
    {E : HomologicalComplex (ModuleCat.{v} R) shape}
    {F : HomologicalComplex (ModuleCat.{v} S) shape}
    {G : HomologicalComplex (ModuleCat.{v} T) shape}
    (ψ : ((forget₂ (ModuleCat.{v} R) Ab).mapHomologicalComplex shape).obj E ⟶
      ((forget₂ (ModuleCat.{v} S) Ab).mapHomologicalComplex shape).obj F)
    (χ : ((forget₂ (ModuleCat.{v} S) Ab).mapHomologicalComplex shape).obj F ⟶
      ((forget₂ (ModuleCat.{v} T) Ab).mapHomologicalComplex shape).obj G)
    (i : ι) :
    homologyForgetMap (ψ ≫ χ) i = homologyForgetMap ψ i ≫ homologyForgetMap χ i := by
  refine (_ ≫= (HomologicalComplex.homologyMap_comp ψ χ i =≫ _)).trans ?_
  exact inv_comp_comp_comp_hom _ _ _ _ _

/-- `homologyForgetMap` of a morphism of complexes of modules is its map in homology. -/
private lemma homologyForgetMap_map
    {R : Type u} [Ring R] {ι : Type t} {shape : ComplexShape ι}
    {E F : HomologicalComplex (ModuleCat.{v} R) shape} (φ : E ⟶ F) (i : ι) :
    homologyForgetMap
      (((forget₂ (ModuleCat.{v} R) Ab).mapHomologicalComplex shape).map φ) i =
        (forget₂ (ModuleCat.{v} R) Ab).map (HomologicalComplex.homologyMap φ i) := by
  have h := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) shape i).map φ)
    (forget₂ (ModuleCat.{v} R) Ab)
  dsimp only [homologyForgetMap]
  change (forget₂ (ModuleCat.{v} R) Ab).map (HomologicalComplex.homologyMap φ i) ≫
      ((F.sc i).mapHomologyIso (forget₂ (ModuleCat.{v} R) Ab)).inv =
    ((E.sc i).mapHomologyIso (forget₂ (ModuleCat.{v} R) Ab)).inv ≫
      HomologicalComplex.homologyMap
        (((forget₂ (ModuleCat.{v} R) Ab).mapHomologicalComplex shape).map φ) i at h
  exact ((Category.assoc _ _ _).symm.trans (h.symm =≫ _)).trans
    ((Category.assoc _ _ _).trans ((_ ≫= Iso.inv_hom_id _).trans (Category.comp_id _)))

/-- `homologyForgetMap` of a commutative square. -/
private lemma homologyForgetMap_naturality
    {R : Type u} {S : Type w} [Ring R] [Ring S]
    {ι : Type t} {shape : ComplexShape ι}
    {E E' : HomologicalComplex (ModuleCat.{v} R) shape}
    {F F' : HomologicalComplex (ModuleCat.{v} S) shape}
    (φ : E ⟶ E') (ψ : F ⟶ F')
    (α : ((forget₂ (ModuleCat.{v} R) Ab).mapHomologicalComplex shape).obj E ⟶
      ((forget₂ (ModuleCat.{v} S) Ab).mapHomologicalComplex shape).obj F)
    (β : ((forget₂ (ModuleCat.{v} R) Ab).mapHomologicalComplex shape).obj E' ⟶
      ((forget₂ (ModuleCat.{v} S) Ab).mapHomologicalComplex shape).obj F')
    (h : ((forget₂ (ModuleCat.{v} R) Ab).mapHomologicalComplex shape).map φ ≫ β =
      α ≫ ((forget₂ (ModuleCat.{v} S) Ab).mapHomologicalComplex shape).map ψ)
    (i : ι) :
    (forget₂ (ModuleCat.{v} R) Ab).map (HomologicalComplex.homologyMap φ i) ≫
        homologyForgetMap β i =
      homologyForgetMap α i ≫
        (forget₂ (ModuleCat.{v} S) Ab).map (HomologicalComplex.homologyMap ψ i) := by
  have hh := congrArg (fun η ↦ homologyForgetMap (E := E) (F := F') η i) h
  simpa only [homologyForgetMap_comp, homologyForgetMap_map] using hh

/-- `homologyForgetMap` of an isomorphism is an isomorphism. -/
private lemma isIso_homologyForgetMap
    {R : Type u} {S : Type w} [Ring R] [Ring S]
    {ι : Type t} {shape : ComplexShape ι}
    {E : HomologicalComplex (ModuleCat.{v} R) shape}
    {F : HomologicalComplex (ModuleCat.{v} S) shape}
    (ψ : ((forget₂ (ModuleCat.{v} R) Ab).mapHomologicalComplex shape).obj E ⟶
      ((forget₂ (ModuleCat.{v} S) Ab).mapHomologicalComplex shape).obj F)
    [IsIso ψ] (i : ι) : IsIso (homologyForgetMap ψ i) := by
  have : IsIso (HomologicalComplex.homologyMap ψ i) := inferInstance
  exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso' this (Iso.isIso_hom _))

/-- The map in homology on the class of a cycle. -/
private lemma homologyMap_cyclesMk {R : Type u} [Ring R]
    {S T : ShortComplex (ModuleCat.{v} R)} (f : S ⟶ T)
    (x : S.X₂) (hx : S.g x = 0) (hy : T.g (f.τ₂ x) = 0) :
    ShortComplex.homologyMap f (S.homologyπ (S.cyclesMk x hx)) =
      T.homologyπ (T.cyclesMk (f.τ₂ x) hy) := by
  have hcy : ShortComplex.cyclesMap f (S.cyclesMk x hx) = T.cyclesMk (f.τ₂ x) hy := by
    apply (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
    have h := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i f) (S.cyclesMk x hx)
    simpa only [ConcreteCategory.comp_apply, show S.iCycles (S.cyclesMk x hx) =
      x from S.i_cyclesMk x hx,
      show T.iCycles (T.cyclesMk (f.τ₂ x) hy) = f.τ₂ x from T.i_cyclesMk _ _] using h
  have h := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality f)
    (S.cyclesMk x hx)
  simpa only [ConcreteCategory.comp_apply, hcy] using h

/-- Every homology class is that of a cycle. -/
private lemma homologyClass_surjective {R : Type u} [Ring R]
    (S : ShortComplex (ModuleCat.{v} R)) (z : S.homology) :
    ∃ (x : S.X₂) (hx : S.g x = 0), S.homologyπ (S.cyclesMk x hx) = z := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance z
  have hy : S.g (S.iCycles y) = 0 :=
    ConcreteCategory.congr_hom S.iCycles_g y
  refine ⟨S.iCycles y, hy, congrArg S.homologyπ ?_⟩
  apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
  exact S.i_cyclesMk _ _

/-- The inclusion of the homology into the opcycles on the class of a cycle. -/
private lemma homologyι_homologyClass {R : Type u} [Ring R]
    (S : ShortComplex (ModuleCat.{v} R)) (x : S.X₂) (hx : S.g x = 0) :
    S.homologyι (S.homologyπ (S.cyclesMk x hx)) = S.pOpcycles x := by
  have h := ConcreteCategory.congr_hom S.homology_π_ι (S.cyclesMk x hx)
  simpa only [ConcreteCategory.comp_apply,
    show S.iCycles (S.cyclesMk x hx) = x from S.i_cyclesMk x hx] using h

/-- Two cycles have the same class if and only if they differ by a boundary. -/
private lemma homologyClass_eq_iff {R : Type u} [Ring R]
    (S : ShortComplex (ModuleCat.{v} R)) (x y : S.X₂)
    (hx : S.g x = 0) (hy : S.g y = 0) :
    S.homologyπ (S.cyclesMk x hx) = S.homologyπ (S.cyclesMk y hy) ↔
      ∃ z : S.X₁, S.f z = x - y := by
  rw [← ((ModuleCat.mono_iff_injective S.homologyι).mp inferInstance).eq_iff,
    homologyι_homologyClass, homologyι_homologyClass]
  exact S.moduleCat_pOpcycles_eq_iff _ _

/-- A morphism of short complexes maps cycles to cycles. -/
private lemma shortComplex_map_cycle {R : Type u} [Ring R]
    {S T : ShortComplex (ModuleCat.{v} R)} (f : S ⟶ T)
    (x : S.X₂) (hx : S.g x = 0) : T.g (f.τ₂ x) = 0 := by
  simpa only [ConcreteCategory.comp_apply, hx, map_zero] using
    ConcreteCategory.congr_hom f.comm₂₃ x

/-- `homologyMap_cyclesMk` for a cycle that is equal to the image. -/
private lemma homologyMap_cyclesMk_of_eq {R : Type u} [Ring R]
    {S T : ShortComplex (ModuleCat.{v} R)} (f : S ⟶ T)
    (x : S.X₂) (hx : S.g x = 0) (y : T.X₂) (hy : T.g y = 0)
    (hxy : f.τ₂ x = y) :
    ShortComplex.homologyMap f (S.homologyπ (S.cyclesMk x hx)) =
      T.homologyπ (T.cyclesMk y hy) := by
  subst y
  exact homologyMap_cyclesMk f x hx hy

/-- If the terms of `c` are filtered colimits, every homology class of `c` comes from some `F i`. -/
private lemma exists_homologyMap_eq_of_isColimit_terms
    {R : Type u} [Ring R] {I : Type uI} [Category.{uJ} I] [IsFilteredOrEmpty I]
    {F : I ⥤ ShortComplex (ModuleCat.{v} R)} (c : Cocone F)
    (h₂ : IsColimit ((ShortComplex.π₂ ⋙ forget (ModuleCat.{v} R)).mapCocone c))
    (h₃ : IsColimit ((ShortComplex.π₃ ⋙ forget (ModuleCat.{v} R)).mapCocone c)) (x : c.pt.homology)
      :
    ∃ (i : I) (y : (F.obj i).homology), x = ShortComplex.homologyMap (c.ι.app i) y := by
  obtain ⟨y, hy, hxy⟩ := homologyClass_surjective c.pt x
  obtain ⟨i, yi, hi⟩ := Types.jointly_surjective _ h₂ y
  change (c.ι.app i).τ₂ yi = y at hi
  have hz : (c.ι.app i).τ₃ ((F.obj i).g yi) = (c.ι.app i).τ₃ 0 := by
    have ht := ConcreteCategory.congr_hom (c.ι.app i).comm₂₃ yi
    change c.pt.g ((c.ι.app i).τ₂ yi) = (c.ι.app i).τ₃ ((F.obj i).g yi) at ht
    simpa only [hi, hy, map_zero] using ht.symm
  obtain ⟨j, f, hf⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' h₃ ((F.obj i).g yi) (0 : (F.obj i).X₃)).mp hz
  change (F.map f).τ₃ ((F.obj i).g yi) = (F.map f).τ₃ 0 at hf
  let z := (F.map f).τ₂ yi
  have hz : (F.obj j).g z = 0 := by
    have ht := ConcreteCategory.congr_hom (F.map f).comm₂₃ yi
    exact ht.trans (hf.trans (map_zero _))
  have hz' : (c.ι.app j).τ₂ z = y := by
    have ht := congrArg (fun t : F.obj i ⟶ c.pt ↦ t.τ₂ yi) (c.w f)
    exact ht.trans hi
  refine ⟨j, (F.obj j).homologyπ ((F.obj j).cyclesMk z hz), ?_⟩
  exact (homologyMap_cyclesMk_of_eq (c.ι.app j) z hz y hy hz').trans hxy |>.symm

/-- If the terms of `c` are filtered colimits, two homology classes of `F i` that agree in `c` agree
in some `F j`. -/
private lemma exists_homologyMap_map_eq_of_isColimit_terms
    {R : Type u} [Ring R] {I : Type uI} [Category.{uJ} I] [IsFilteredOrEmpty I]
    {F : I ⥤ ShortComplex (ModuleCat.{v} R)} (c : Cocone F)
    (h₁ : IsColimit ((ShortComplex.π₁ ⋙ forget (ModuleCat.{v} R)).mapCocone c))
    (h₂ : IsColimit ((ShortComplex.π₂ ⋙ forget (ModuleCat.{v} R)).mapCocone c))
    (i : I) (x y : (F.obj i).homology)
    (hxy : ShortComplex.homologyMap (c.ι.app i) x = ShortComplex.homologyMap (c.ι.app i) y) :
    ∃ (j : I) (f : i ⟶ j),
      ShortComplex.homologyMap (F.map f) x = ShortComplex.homologyMap (F.map f) y := by
  obtain ⟨a, ha, rfl⟩ := homologyClass_surjective (F.obj i) x
  obtain ⟨b, hb, rfl⟩ := homologyClass_surjective (F.obj i) y
  change ShortComplex.homologyMap (c.ι.app i) _ =
    ShortComplex.homologyMap (c.ι.app i) _ at hxy
  rw [homologyMap_cyclesMk (c.ι.app i) a ha (shortComplex_map_cycle _ a ha),
    homologyMap_cyclesMk (c.ι.app i) b hb (shortComplex_map_cycle _ b hb)] at hxy
  obtain ⟨z, hz⟩ := (homologyClass_eq_iff c.pt _ _ _ _).mp hxy
  obtain ⟨j, zj, hj⟩ := Types.jointly_surjective _ h₁ z
  change (c.ι.app j).τ₁ zj = z at hj
  have he : (c.ι.app i).τ₂ (a - b) = (c.ι.app j).τ₂ ((F.obj j).f zj) := by
    rw [map_sub, ← hz]
    exact (congrArg c.pt.f hj).symm.trans
      (ConcreteCategory.congr_hom (c.ι.app j).comm₁₂ zj)
  obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ h₂).mp he
  change (F.map f).τ₂ (a - b) = (F.map g).τ₂ ((F.obj j).f zj) at hfg
  refine ⟨k, f, ?_⟩
  rw [homologyMap_cyclesMk (F.map f) a ha (shortComplex_map_cycle _ a ha),
    homologyMap_cyclesMk (F.map f) b hb (shortComplex_map_cycle _ b hb)]
  apply (homologyClass_eq_iff (F.obj k) _ _ _ _).mpr
  refine ⟨(F.map g).τ₁ zj, ?_⟩
  have ht := ConcreteCategory.congr_hom (F.map g).comm₁₂ zj
  exact ht.trans (hfg.symm.trans (map_sub _ _ _))

/-- Homology of short complexes of modules commutes with filtered colimits. -/
private def isColimitHomologyOfIsColimitTerms
    {R : Type u} [Ring R] {I : Type uI} [Category.{uJ} I] [IsFilteredOrEmpty I]
    {F : I ⥤ ShortComplex (ModuleCat.{v} R)} (c : Cocone F)
    (h₁ : IsColimit ((ShortComplex.π₁ ⋙ forget (ModuleCat.{v} R)).mapCocone c))
    (h₂ : IsColimit ((ShortComplex.π₂ ⋙ forget (ModuleCat.{v} R)).mapCocone c))
    (h₃ : IsColimit ((ShortComplex.π₃ ⋙ forget (ModuleCat.{v} R)).mapCocone c)) :
    IsColimit ((ShortComplex.homologyFunctor (ModuleCat.{v} R) ⋙
      forget (ModuleCat.{v} R)).mapCocone c) :=
  Types.FilteredColimit.isColimitOf' _ _ (exists_homologyMap_eq_of_isColimit_terms c h₂ h₃)
    (exists_homologyMap_map_eq_of_isColimit_terms c h₁ h₂)

/-- The isomorphism of the homology with that of a left homology data, on the class of a cycle. -/
private lemma homologyIso_cyclesMk (S : ShortComplex Ab.{v})
    (h : S.LeftHomologyData) (y : h.K) (x : S.X₂) (hx : S.g x = 0)
    (hy : h.i y = x) :
    h.homologyIso.hom (S.homologyπ (S.abCyclesIso.inv ⟨x, hx⟩)) = h.π y := by
  have hcy : h.cyclesIso.hom (S.abCyclesIso.inv ⟨x, hx⟩) = y := by
    apply (AddCommGrpCat.mono_iff_injective h.i).mp inferInstance
    have hi := ConcreteCategory.congr_hom h.cyclesIso_hom_comp_i (S.abCyclesIso.inv ⟨x, hx⟩)
    exact hi.trans ((S.abCyclesIso_inv_apply_iCycles ⟨x, hx⟩).trans hy.symm)
  have hi := ConcreteCategory.congr_hom (h.homologyπ_comp_homologyIso_hom S)
    (S.abCyclesIso.inv ⟨x, hx⟩)
  simpa only [ConcreteCategory.comp_apply, hcy] using hi

/-- The isomorphism of the homology with that of the underlying abelian groups, on the class of a
cycle. -/
private lemma mapHomologyIso_cyclesMk {R : Type u} [Ring R]
    (S : ShortComplex (ModuleCat.{v} R)) (x : S.X₂) (hx : S.g x = 0) :
    (S.mapHomologyIso (forget₂ (ModuleCat.{v} R) Ab)).inv
        (S.homologyπ (S.cyclesMk x hx)) =
      (S.map (forget₂ (ModuleCat.{v} R) Ab)).homologyπ
        ((S.map (forget₂ (ModuleCat.{v} R) Ab)).abCyclesIso.inv ⟨x, hx⟩) := by
  let U := forget₂ (ModuleCat.{v} R) Ab
  let h := S.homologyData.left
  let k := h.map U
  rw [h.mapHomologyIso_eq U]
  change k.homologyIso.inv (h.homologyIso.hom (S.homologyπ (S.cyclesMk x hx))) = _
  have hh := ConcreteCategory.congr_hom (h.homologyπ_comp_homologyIso_hom S)
    (S.cyclesMk x hx)
  change h.homologyIso.hom (S.homologyπ (S.cyclesMk x hx)) =
    h.π (h.cyclesIso.hom (S.cyclesMk x hx)) at hh
  rw [hh]
  apply (ConcreteCategory.bijective_of_isIso k.homologyIso.hom).1
  have hcancel := ConcreteCategory.congr_hom k.homologyIso.inv_hom_id
    (h.π (h.cyclesIso.hom (S.cyclesMk x hx)))
  change k.homologyIso.hom (k.homologyIso.inv _) = _ at hcancel
  rw [hcancel]
  symm
  apply homologyIso_cyclesMk
  have hi := ConcreteCategory.congr_hom h.cyclesIso_hom_comp_i (S.cyclesMk x hx)
  exact hi.trans (S.i_cyclesMk x hx)

/-- The complex of abelian groups of the Hom complex of modules is the Hom complex. -/
private def homComplexRForgetIso {A : Type u} [CommRing A]
    (P F : CochainComplex (ModuleCat.{v} A) ℤ) :
    ((forget₂ (ModuleCat.{v} A) AddCommGrpCat).mapHomologicalComplex (.up ℤ)).obj
      (HomComplexR A P F) ≅ HomComplex P F :=
  Iso.refl _

/-- The homology of the Hom complex is the group of cohomology classes. -/
private def homComplexRHomologyAddEquiv {A : Type u} [CommRing A]
    (P F : CochainComplex (ModuleCat.{v} A) ℤ) (n : ℤ) :
    (HomComplexR A P F).homology n ≃+
      CohomologyClass P F n := by
  let e := ((HomComplexR A P F).sc n).mapHomologyIso
    (forget₂ (ModuleCat.{v} A) AddCommGrpCat)
  exact (e.symm ≪≫ (HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) n).mapIso
      (homComplexRForgetIso P F)).addCommGroupIsoToAddEquiv.trans
    (CochainComplex.HomComplex.homologyAddEquiv P F n)

/-- The morphism to the shift by zero of the cocycle of a morphism is that morphism. -/
private lemma equivHomShift_ofHom_comp_zero
    {C : Type u} [Category.{v} C] [Preadditive C]
    {P F : CochainComplex C ℤ} (g : P ⟶ F) :
    Cocycle.equivHomShift.symm
        (Cocycle.ofHom g) ≫
      (shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app F = g := by
  ext p
  simp [Cocycle.equivHomShift_symm_apply,
    Cocycle.homOf,
    Cochain.rightShift_v,
    CochainComplex.shiftFunctorZero_hom_app_f]

/-- For a K-projective complex `P`, the cohomology classes of degree zero from `P` to `F` are the
morphisms in the derived category. -/
private lemma qh_map_homAddEquiv_bijective {A : Type u} [CommRing A]
    (P F : CochainComplex (ModuleCat.{v} A) ℤ) [P.IsKProjective] :
    Function.Bijective (fun z : CohomologyClass P F 0 ↦
      DerivedCategory.Qh.map (CohomologyClass.homAddEquiv z)) :=
  (CochainComplex.IsKProjective.Qh_map_bijective P _).comp CohomologyClass.homAddEquiv.bijective

/-- For a K-projective complex `P`, the homology of the Hom complex in degree zero is the group of
morphisms from `P` to `F` in the derived category. -/
private def homComplexRHomologyEquivDerivedHom {A : Type u} [CommRing A]
    (P F : CochainComplex (ModuleCat.{v} A) ℤ)
    [P.IsKProjective] :
    (HomComplexR A P F).homology 0 ≃
      (DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj F) :=
  (homComplexRHomologyAddEquiv P F 0).toEquiv.trans <|
    (Equiv.ofBijective _ (qh_map_homAddEquiv_bijective P F)).trans <|
      Iso.homCongr ((DerivedCategory.quotientCompQhIso (ModuleCat.{v} A)).app P)
        (((DerivedCategory.quotientCompQhIso (ModuleCat.{v} A)).app (F⟦(0 : ℤ)⟧)) ≪≫
          DerivedCategory.Q.mapIso ((shiftFunctorZero (CochainComplex (ModuleCat.{v} A) ℤ) ℤ).app
            F))

/-- `homComplexRHomologyAddEquiv` on the class of a cocycle. -/
private lemma homComplexRHomologyAddEquiv_cyclesMk {A : Type u} [CommRing A]
    (P F : CochainComplex (ModuleCat.{v} A) ℤ) (n : ℤ)
    (z : Cocycle P F n) :
    homComplexRHomologyAddEquiv P F n
      ((HomComplexR A P F).homologyπ n
        (((HomComplexR A P F).sc n).cyclesMk z.val
          (Cocycle.δ_eq_zero z _))) =
      CohomologyClass.mk z := by
  refine (congrArg (CochainComplex.HomComplex.homologyAddEquiv P F n)
    ((ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id
      (HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) n) _) _).trans
        (mapHomologyIso_cyclesMk _ _ _))).trans ?_
  exact homologyIso_cyclesMk _ (CochainComplex.HomComplex.leftHomologyData P F n)
    z z.val _ rfl

/-- `homComplexRHomologyEquivDerivedHom` maps the class of a morphism of complexes to that morphism.
-/
private lemma homComplexRHomologyEquivDerivedHom_ofHom {A : Type u} [CommRing A]
    (P F : CochainComplex (ModuleCat.{v} A) ℤ)
    [P.IsKProjective]
    (g : P ⟶ F) :
    homComplexRHomologyEquivDerivedHom P F
      ((HomComplexR A P F).homologyπ 0
        (((HomComplexR A P F).sc 0).cyclesMk
          (Cochain.ofHom g)
          (CochainComplex.HomComplex.δ_ofHom g))) = DerivedCategory.Q.map g := by
  change (Iso.homCongr _ _)
    (DerivedCategory.Qh.map (CohomologyClass.homAddEquiv
      (homComplexRHomologyAddEquiv P F 0 _))) = _
  refine (congrArg
    (fun y ↦ Iso.homCongr _ _ (DerivedCategory.Qh.map (CohomologyClass.homAddEquiv y)))
    (homComplexRHomologyAddEquiv_cyclesMk P F 0 (Cocycle.ofHom g))).trans ?_
  change (DerivedCategory.quotientCompQhIso (ModuleCat.{v} A)).inv.app P ≫
    ((HomotopyCategory.quotient (ModuleCat.{v} A) (.up ℤ)) ⋙ DerivedCategory.Qh).map
      (Cocycle.equivHomShift.symm
        (Cocycle.ofHom g)) ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{v} A)).hom.app (F⟦(0 : ℤ)⟧) ≫
        DerivedCategory.Q.map ((shiftFunctorZero (CochainComplex (ModuleCat.{v} A) ℤ) ℤ).hom.app F)
          = _
  rw [(DerivedCategory.quotientCompQhIso (ModuleCat.{v} A)).hom.naturality_assoc]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp, equivHomShift_ofHom_comp_zero]

/-- The map in homology of complexes of abelian groups on the class of a cycle. -/
private lemma homologyMap_abCyclesIso {S T : ShortComplex Ab.{v}}
    (f : S ⟶ T) (x : S.X₂) (hx : S.g x = 0)
    (y : T.X₂) (hy : T.g y = 0) (hxy : f.τ₂ x = y) :
    ShortComplex.homologyMap f (S.homologyπ (S.abCyclesIso.inv ⟨x, hx⟩)) =
      T.homologyπ (T.abCyclesIso.inv ⟨y, hy⟩) := by
  have hcy : ShortComplex.cyclesMap f (S.abCyclesIso.inv ⟨x, hx⟩) =
      T.abCyclesIso.inv ⟨y, hy⟩ := by
    apply (AddCommGrpCat.mono_iff_injective T.iCycles).mp inferInstance
    calc
      _ = f.τ₂ (S.iCycles (S.abCyclesIso.inv ⟨x, hx⟩)) :=
        ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i f) _
      _ = y := by rw [S.abCyclesIso_inv_apply_iCycles, hxy]
      _ = _ := (T.abCyclesIso_inv_apply_iCycles ⟨y, hy⟩).symm
  have h := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality f)
    (S.abCyclesIso.inv ⟨x, hx⟩)
  simpa only [ConcreteCategory.comp_apply, hcy] using h

/-- Every homology class of the Hom complex in degree zero is that of a morphism of complexes. -/
private lemma exists_homComplexR_homologyClass_ofHom {A : Type u} [CommRing A]
    (P F : CochainComplex (ModuleCat.{v} A) ℤ)
    (x : (HomComplexR A P F).homology 0) :
    ∃ g : P ⟶ F,
      (HomComplexR A P F).homologyπ 0
        (((HomComplexR A P F).sc 0).cyclesMk
          (Cochain.ofHom g)
          (CochainComplex.HomComplex.δ_ofHom g)) = x := by
  obtain ⟨z, hz⟩ := CohomologyClass.mk_surjective
    (homComplexRHomologyAddEquiv P F 0 x)
  refine ⟨z.homOf, (homComplexRHomologyAddEquiv P F 0).injective ?_⟩
  refine (homComplexRHomologyAddEquiv_cyclesMk P F 0 (Cocycle.ofHom z.homOf)).trans ?_
  rwa [Cocycle.ofHom_homOf_eq_self]

/-- If a map of Hom complexes and a map `T` of morphisms in the derived category agree on the
morphisms of complexes, then they agree on homology. -/
private lemma homComplexRHomologyEquivDerivedHom_naturality
    {A : Type u} {B : Type w} [CommRing A] [CommRing B]
    (P F : CochainComplex (ModuleCat.{v} A) ℤ)
    (P' F' : CochainComplex (ModuleCat.{v} B) ℤ)
    [P.IsKProjective]
    [P'.IsKProjective]
    (ψ : HomComplex P F ⟶ HomComplex P' F')
    (T : (DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj F) →
      (DerivedCategory.Q.obj P' ⟶ DerivedCategory.Q.obj F'))
    (hψ : ∀ g : P ⟶ F, ∃ g' : P' ⟶ F',
      ψ.f 0 (Cochain.ofHom g) =
        Cochain.ofHom g' ∧
      T (DerivedCategory.Q.map g) = DerivedCategory.Q.map g')
    (x : (HomComplexR A P F).homology 0) :
    homComplexRHomologyEquivDerivedHom P' F'
      ((((HomComplexR B P' F').sc 0).mapHomologyIso
        (forget₂ (ModuleCat.{v} B) Ab)).hom
          (HomologicalComplex.homologyMap ψ 0
            ((((HomComplexR A P F).sc 0).mapHomologyIso
              (forget₂ (ModuleCat.{v} A) Ab)).inv x))) =
      T (homComplexRHomologyEquivDerivedHom P F x) := by
  obtain ⟨g, rfl⟩ := exists_homComplexR_homologyClass_ofHom P F x
  obtain ⟨g', hg', hT⟩ := hψ g
  rw [homComplexRHomologyEquivDerivedHom_ofHom, hT]
  let K := fun y ↦ homComplexRHomologyEquivDerivedHom P' F'
    ((((HomComplexR B P' F').sc 0).mapHomologyIso (forget₂ (ModuleCat.{v} B) Ab)).hom y)
  refine (congrArg (fun y ↦ K (HomologicalComplex.homologyMap ψ 0 y))
    (mapHomologyIso_cyclesMk _ _ _)).trans ?_
  have hh := homologyMap_abCyclesIso
    ((HomologicalComplex.shortComplexFunctor Ab (.up ℤ) 0).map ψ)
    (Cochain.ofHom g)
    (CochainComplex.HomComplex.δ_ofHom g)
    (Cochain.ofHom g')
    (CochainComplex.HomComplex.δ_ofHom g') hg'
  refine (congrArg K hh).trans ?_
  refine (congrArg K (mapHomologyIso_cyclesMk ((HomComplexR B P' F').sc 0) (Cochain.ofHom g')
    (CochainComplex.HomComplex.δ_ofHom g')).symm).trans ?_
  have hc := ConcreteCategory.congr_hom
    (((HomComplexR B P' F').sc 0).mapHomologyIso
      (forget₂ (ModuleCat.{v} B) Ab)).inv_hom_id
    ((HomComplexR B P' F').homologyπ 0
      (((HomComplexR B P' F').sc 0).cyclesMk
        (Cochain.ofHom g')
        (CochainComplex.HomComplex.δ_ofHom g')))
  exact (congrArg (homComplexRHomologyEquivDerivedHom P' F') hc).trans
    (homComplexRHomologyEquivDerivedHom_ofHom P' F' g')

end HomComplexHomology

end PseudoCoherence
