/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Colimit/HomComplexColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexQuasiIso
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.HomComplexBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Representative
import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ComplexDescent
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.HomComplexBaseChange

/-!
# Morphisms between extensions of scalars over a filtered colimit of rings

Let `K` be pseudo-coherent and `L` of finite Tor dimension over `R` in the derived category of a
flat `R`-algebra `A`. The functor from `A`-algebras to sets of `PseudoCoherence.derivedHomFunctor`,
the morphisms between the extensions of scalars of `K` and `L`, preserves the filtered colimits over
which `L` is computed by its extension of scalars. `K` is represented by a bounded above complex `P`
of finite free modules and `L` by a bounded complex `F` of modules flat over `R`; the morphisms are
the homology of the tensor product of the Hom complex of `P` and `F`.

## References

* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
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

section HomComplexHomology

universe u v w

attribute [local instance] CochainComplex.HomComplex.Cochain.isScalarTower
open scoped ModuleCat.Algebra ChangeOfRings
universe t

universe s

/-- `homComplexRHomologyEquivDerivedHom_naturality` for objects isomorphic to the images of the
complexes. -/
private lemma homComplexRHomologyEquivDerivedHom_naturality_congr
    {A : Type u} {B : Type w} [CommRing A] [CommRing B]
    (P F : CochainComplex (ModuleCat.{v} A) ℤ)
    (P' F' : CochainComplex (ModuleCat.{v} B) ℤ)
    [P.IsKProjective]
    [P'.IsKProjective]
    {X Y : DerivedCategory (ModuleCat.{v} A)}
    {X' Y' : DerivedCategory (ModuleCat.{v} B)}
    (α : X ≅ DerivedCategory.Q.obj P) (β : Y ≅ DerivedCategory.Q.obj F)
    (α' : X' ≅ DerivedCategory.Q.obj P') (β' : Y' ≅ DerivedCategory.Q.obj F')
    (ψ : HomComplex P F ⟶ HomComplex P' F')
    (T : (X ⟶ Y) → (X' ⟶ Y'))
    (hψ : ∀ g : P ⟶ F, ∃ g' : P' ⟶ F',
      ψ.f 0 (Cochain.ofHom g) =
        Cochain.ofHom g' ∧
      T (α.hom ≫ DerivedCategory.Q.map g ≫ β.inv) =
        α'.hom ≫ DerivedCategory.Q.map g' ≫ β'.inv)
    (x : (HomComplexR A P F).homology 0) :
    Iso.homCongr α'.symm β'.symm
      (homComplexRHomologyEquivDerivedHom P' F'
        (homologyForgetMap (E := HomComplexR A P F)
          (F := HomComplexR B P' F') ψ 0 x)) =
      T (Iso.homCongr α.symm β.symm (homComplexRHomologyEquivDerivedHom P F x)) := by
  let T' := fun g ↦ Iso.homCongr α' β' (T (Iso.homCongr α.symm β.symm g))
  have hp : ∀ g : P ⟶ F, ∃ g' : P' ⟶ F',
      ψ.f 0 (Cochain.ofHom g) =
        Cochain.ofHom g' ∧
      T' (DerivedCategory.Q.map g) = DerivedCategory.Q.map g' := by
    intro g
    obtain ⟨g', hg', hT⟩ := hψ g
    refine ⟨g', hg', ?_⟩
    dsimp [T', Iso.homCongr]
    rw [hT]
    simp [Category.assoc]
  have hh := homComplexRHomologyEquivDerivedHom_naturality P F P' F' ψ T' hp x
  exact (congrArg (Iso.homCongr α'.symm β'.symm) hh).trans (by simp [T', Iso.homCongr])

/-- The extension of scalars of a bounded above complex of free modules is K-projective. -/
private lemma isKProjective_extendScalars_obj {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) (P : CochainComplex (ModuleCat.{w} A) ℤ) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i, Module.Free A (P.X i)] :
    CochainComplex.IsKProjective
      (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj P) := by
  let := f.toAlgebra
  have (i : ℤ) : Module.Free B
      ((((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj P).X i) := by
    change Module.Free B (B ⊗[A] (P.X i))
    infer_instance
  have (i : ℤ) : Projective
      ((((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj P).X i) :=
    inferInstance
  exact CochainComplex.isKProjective_of_projective _ d

/-- The homology in degree zero of the base change of the Hom complex of `P` and `F` is the group of
morphisms between their extensions of scalars. -/
private def homComplexBaseChangeHomologyEquivDerivedHom
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) (a b d : ℤ)
    [P.IsStrictlyLE d] [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)] :
    (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj
      (HomComplexR A P F)).homology 0 ≃
      (DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj P) ⟶
      DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj F)) := by
  let := f.toAlgebra
  let Ext := (ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)
  have := isKProjective_extendScalars_obj f P d
  have := isIso_homComplexBaseChange f P F a b
  exact (ConcreteCategory.bijective_of_isIso
      ((HomologicalComplex.homologyFunctor (ModuleCat.{max v w} B) (.up ℤ) 0).map
        (homComplexBaseChange f P F))
      |> Equiv.ofBijective _).trans
    (homComplexRHomologyEquivDerivedHom (Ext.obj P) (Ext.obj F))

/-- `homComplexBaseChangeHomologyEquivDerivedHom` for a derived functor that is computed on `P` and
`F` by the extension of scalars. -/
private def homComplexBaseChangeHomologyEquivLeftDerivedHom
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{w} A) ℤ) (a b d : ℤ)
    [P.IsStrictlyLE d] [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)]
    (L : DerivedCategory (ModuleCat.{w} A) ⥤
      DerivedCategory (ModuleCat.{max v w} B))
    (α : DerivedCategory.Q ⋙ L ⟶
      (ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (hP : IsIso (α.app P)) (hF : IsIso (α.app F)) :
    (((ModuleCat.extendScalars.{u, v, w} f).mapHomologicalComplex (.up ℤ)).obj
      (HomComplexR A P F)).homology 0 ≃
      (L.obj (DerivedCategory.Q.obj P) ⟶ L.obj (DerivedCategory.Q.obj F)) :=
  (homComplexBaseChangeHomologyEquivDerivedHom f P F a b d).trans
    (Iso.homCongr (asIso (α.app P)).symm (asIso (α.app F)).symm)

/-- The functor `S ↦ S ⊗ E` from `R`-algebras to complexes of `R`-modules. -/
private def tensorComplexFunctor {R : Type u} [CommRing R]
    {ι : Type t} {shape : ComplexShape ι}
    (E : HomologicalComplex (ModuleCat.{v} R) shape) :
    CommAlgCat.{w} R ⥤ HomologicalComplex (ModuleCat.{max w v} R) shape where
  obj S :=
    { X := fun i ↦ (tensorModuleFunctor (E.X i)).obj S
      d := fun i j ↦ ModuleCat.ofHom ((E.d i j).hom.lTensor S)
      shape := by
        intro i j hij
        rw [E.shape i j hij]
        apply ModuleCat.hom_ext
        exact LinearMap.lTensor_zero S
      d_comp_d' := by
        intro i j k hij hjk
        apply ModuleCat.hom_ext
        have h := congrArg (fun a ↦ a.hom.lTensor S) (E.d_comp_d i j k)
        rwa [ModuleCat.hom_comp, LinearMap.lTensor_comp, ModuleCat.hom_zero,
          LinearMap.lTensor_zero] at h }
  map f :=
    { f := fun i ↦ (tensorModuleFunctor (E.X i)).map f
      comm' := by
        intro i j hij
        apply ModuleCat.hom_ext
        apply TensorProduct.ext
        ext s x
        rfl }
  map_id S := HomologicalComplex.hom_ext _ _ fun i ↦ (tensorModuleFunctor (E.X i)).map_id S
  map_comp f g :=
    HomologicalComplex.hom_ext _ _ fun i ↦ (tensorModuleFunctor (E.X i)).map_comp f g

/-- The complex `B ⊗ E` is the extension of scalars of `E`, as complexes of abelian groups. -/
private def tensorComplexForgetIso {A : Type u} [CommRing A]
    {ι : Type t} {shape : ComplexShape ι}
    (B : Under (CommRingCat.of A)) (E : HomologicalComplex (ModuleCat.{v} A) shape) :
    ((forget₂ (ModuleCat.{max u v} A) Ab).mapHomologicalComplex shape).obj
      ((tensorComplexFunctor E).obj ((commAlgCatEquivUnder (CommRingCat.of A)).inverse.obj B)) ≅
    ((forget₂ (ModuleCat.{max u v} B.right) Ab).mapHomologicalComplex shape).obj
      (((ModuleCat.extendScalars.{u, u, v} B.hom.hom).mapHomologicalComplex shape).obj E) :=
  Iso.refl _

/-- The homology of `B ⊗ E` is that of the extension of scalars of `E`. -/
private def tensorComplexHomologyEquiv {A : Type u} [CommRing A]
    {ι : Type t} {shape : ComplexShape ι}
    (B : Under (CommRingCat.of A))
    (E : HomologicalComplex (ModuleCat.{v} A) shape) (i : ι) :
    ((tensorComplexFunctor E).obj
      ((commAlgCatEquivUnder (CommRingCat.of A)).inverse.obj B)).homology i ≃
    (((ModuleCat.extendScalars.{u, u, v} B.hom.hom).mapHomologicalComplex shape).obj E).homology i
      := by
  have := isIso_homologyForgetMap (tensorComplexForgetIso B E).hom i
  exact Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
    (homologyForgetMap (tensorComplexForgetIso B E).hom i))

/-- A cocone of sets with bijections to a filtered colimit is a colimit. -/
private def isColimitOfTypeEquiv
    {I : Type w} [Category.{t} I] [IsFilteredOrEmpty I]
    {F : I ⥤ Type u} {G : I ⥤ Type v}
    (s : Cocone F) (c : Cocone G) (hs : IsColimit s)
    (e : ∀ i, F.obj i ≃ G.obj i) (ept : s.pt ≃ c.pt)
    (hmap : ∀ {i j} (f : i ⟶ j) (x : F.obj i), e j (F.map f x) = G.map f (e i x))
    (hleg : ∀ i (x : F.obj i), ept (s.ι.app i x) = c.ι.app i (e i x)) : IsColimit c := by
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨i, y, hy⟩ := Types.jointly_surjective _ hs (ept.symm x)
    refine ⟨i, e i y, ?_⟩
    rw [← hleg, hy, Equiv.apply_symm_apply]
  · intro i x y hxy
    have he : s.ι.app i ((e i).symm x) = s.ι.app i ((e i).symm y) := by
      apply ept.injective
      simpa only [hleg, Equiv.apply_symm_apply] using hxy
    obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hs _ _).mp he
    refine ⟨j, f, ?_⟩
    simpa only [hmap, Equiv.apply_symm_apply] using congrArg (e j) hf

/-- The homology of `S ⊗ E` commutes with filtered colimits in the algebra `S`. -/
private def isColimitTensorComplexHomology
    {R : Type u} [CommRing R]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    {F : I ⥤ CommAlgCat.{w} R} {c : Cocone F}
    (hc : IsColimit ((forget (CommAlgCat.{w} R)).mapCocone c))
    {ι : Type t} {shape : ComplexShape ι}
    (E : HomologicalComplex (ModuleCat.{v} R) shape) (i : ι) :
    IsColimit ((tensorComplexFunctor E ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{max w v} R) shape i ⋙
      forget _).mapCocone c) :=
  isColimitHomologyOfIsColimitTerms
    ((tensorComplexFunctor E ⋙ HomologicalComplex.shortComplexFunctor _ shape i).mapCocone c)
    (isColimitTensorModuleFunctor hc (E.X (shape.prev i)))
    (isColimitTensorModuleFunctor hc (E.X i))
    (isColimitTensorModuleFunctor hc (E.X (shape.next i)))

/-- The map `B ⊗ E → C ⊗ E` in terms of extensions of scalars. -/
private lemma tensorComplexFunctor_map_comp
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (E : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    letI := f.toAlgebra
    letI := (g.comp f).toAlgebra
    let q : B →ₐ[A] C := { __ := g, commutes' := fun _ ↦ rfl }
    let Ef := (ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)
    let Eg := (ModuleCat.extendScalars.{u, u, max u v} g).mapHomologicalComplex (.up ℤ)
    let Efg := (ModuleCat.extendScalars.{u, u, max u v} (g.comp f)).mapHomologicalComplex (.up ℤ)
    let e : Efg ≅ Ef ⋙ Eg := NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsComp.{u, max u v} f g) (.up ℤ)
    ((forget₂ (ModuleCat.{max u v} A) Ab).mapHomologicalComplex (.up ℤ)).map
      ((tensorComplexFunctor E).map (CommAlgCat.ofHom q)) =
      extensionScalarsUnitComplex g (Ef.obj E) ≫
        ((forget₂ (ModuleCat.{max u v} C) Ab).mapHomologicalComplex (.up ℤ)).map (e.inv.app E) := by
  dsimp only
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  ext n z
  change B ⊗[A] (E.X n) at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  | tmul b m =>
    change g b ⊗ₜ[A, g.comp f] m =
      (ModuleCat.extendScalarsComp.{u, max u v} f g).inv.app (E.X n)
        ((1 : C) ⊗ₜ[B, g] (b ⊗ₜ[A, f] m))
    exact (extendScalarsComp_inv_app_one_tmul_tmul f g (E.X n) b m).symm

/-- The base change map of the Hom complex is natural on homology in degree zero. -/
private lemma homComplexBaseChange_homology_naturality
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (P F : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    let Ef := (ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)
    let Eg := (ModuleCat.extendScalars.{u, u, max u v} g).mapHomologicalComplex (.up ℤ)
    let Efg := (ModuleCat.extendScalars.{u, u, max u v} (g.comp f)).mapHomologicalComplex (.up ℤ)
    let e : Efg ≅ Ef ⋙ Eg := NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsComp.{u, max u v} f g) (.up ℤ)
    let _UB := (forget₂ (ModuleCat.{max u v} B) Ab).mapHomologicalComplex (.up ℤ)
    let UC := (forget₂ (ModuleCat.{max u v} C) Ab).mapHomologicalComplex (.up ℤ)
    let τ := extensionScalarsUnitComplex g (Ef.obj (HomComplexR A P F)) ≫
      UC.map (e.inv.app (HomComplexR A P F))
    let ψ := homComplexMap (ModuleCat.extendScalars.{u, u, max u v} g) (Ef.obj P) (Ef.obj F) ≫
      UC.map (TensorHomMap.precomp C (Efg.obj P) (Eg.obj (Ef.obj P)) (Eg.obj
        (Ef.obj F)) (e.hom.app
        P) ≫
        TensorHomMap.postcomp C (Efg.obj P) (Eg.obj (Ef.obj F)) (Efg.obj F)
          (e.inv.app F))
    (forget₂ (ModuleCat.{max u v} B) Ab).map
        (HomologicalComplex.homologyMap (homComplexBaseChange f P F) 0) ≫
      homologyForgetMap (E := HomComplexR B (Ef.obj P) (Ef.obj F))
        (F := HomComplexR C (Efg.obj P) (Efg.obj F)) ψ 0 =
      homologyForgetMap (E := Ef.obj (HomComplexR A P F))
        (F := Efg.obj (HomComplexR A P F)) τ 0 ≫
          (forget₂ (ModuleCat.{max u v} C) Ab).map
        (HomologicalComplex.homologyMap (homComplexBaseChange (g.comp f) P F) 0) := by
  dsimp only
  apply homologyForgetMap_naturality
  exact (homComplexBaseChange_naturality_underlying f g P F).trans
    ((_ ≫= Functor.map_comp _ _ _).trans (Category.assoc _ _ _).symm)

/-- `tensorComplexHomologyEquiv` is natural in the algebra. -/
private lemma tensorComplexHomologyEquiv_comp
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (E : CochainComplex (ModuleCat.{max u v} A) ℤ) (i : ℤ) :
    letI := f.toAlgebra
    letI := (g.comp f).toAlgebra
    let q : B →ₐ[A] C := { __ := g, commutes' := fun _ ↦ rfl }
    let EB := (tensorComplexFunctor E).obj (CommAlgCat.of A B)
    let _EC := (tensorComplexFunctor E).obj (CommAlgCat.of A C)
    let Ef := (ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)
    let Eg := (ModuleCat.extendScalars.{u, u, max u v} g).mapHomologicalComplex (.up ℤ)
    let Efg := (ModuleCat.extendScalars.{u, u, max u v} (g.comp f)).mapHomologicalComplex (.up ℤ)
    let e : Efg ≅ Ef ⋙ Eg := NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsComp.{u, max u v} f g) (.up ℤ)
    let UC := (forget₂ (ModuleCat.{max u v} C) Ab).mapHomologicalComplex (.up ℤ)
    let τ := extensionScalarsUnitComplex g (Ef.obj E) ≫ UC.map (e.inv.app E)
    ∀ x : EB.homology i,
      tensorComplexHomologyEquiv (Under.mk (CommRingCat.ofHom (g.comp f))) E i
          (HomologicalComplex.homologyMap ((tensorComplexFunctor E).map (CommAlgCat.ofHom q)) i x) =
        homologyForgetMap (E := Ef.obj E) (F := Efg.obj E) τ i
          (tensorComplexHomologyEquiv (Under.mk (CommRingCat.ofHom f)) E i x) := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  intro q EB EC Ef Eg Efg e UC τ x
  let eB := tensorComplexForgetIso (Under.mk (CommRingCat.ofHom f)) E
  let eC := tensorComplexForgetIso (Under.mk (CommRingCat.ofHom (g.comp f))) E
  let UA := (forget₂ (ModuleCat.{max u v} A) Ab).mapHomologicalComplex (.up ℤ)
  let φ : EB ⟶ EC := (tensorComplexFunctor E).map (CommAlgCat.ofHom q)
  have hs : eB.hom ≫ τ = UA.map φ ≫ eC.hom := by
    change 𝟙 _ ≫ τ = UA.map φ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact (tensorComplexFunctor_map_comp f g E).symm
  have hh := (homologyForgetMap_comp (E := EB) (F := Ef.obj E) (G := Efg.obj E)
    eB.hom τ i).symm.trans ((congrArg (fun η ↦ homologyForgetMap (E := EB) (F := Efg.obj E) η i)
      hs).trans ((homologyForgetMap_comp (E := EB) (F := EC) (G := Efg.obj E)
        (UA.map φ) eC.hom i).trans
        (homologyForgetMap_map φ i =≫ _)))
  exact (ConcreteCategory.congr_hom hh x).symm

/-- The homology in degree zero of the tensor product of the Hom complex of `P` and `F` with `B` is
the group of morphisms between their derived extensions of scalars. -/
private def tensorHomComplexHomologyEquivDerivedHom
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{max u v} A) ℤ) (a b d : ℤ)
    [P.IsStrictlyLE d] [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)]
    (hP : IsIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P))
    (hF : IsIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app F)) :
    ((tensorComplexFunctor (HomComplexR A P F)).obj
      ((commAlgCatEquivUnder (CommRingCat.of A)).inverse.obj
        (Under.mk (CommRingCat.ofHom f)))).homology 0 ≃
      ((totalDerivedExtensionScalars.{u, u, v} f).functor.obj (DerivedCategory.Q.obj P) ⟶
       (totalDerivedExtensionScalars.{u, u, v} f).functor.obj (DerivedCategory.Q.obj F)) :=
  (tensorComplexHomologyEquiv (Under.mk (CommRingCat.ofHom f))
    (HomComplexR A P F) 0).trans
      (homComplexBaseChangeHomologyEquivLeftDerivedHom f P F a b d
        (totalDerivedExtensionScalars.{u, u, v} f).functor
        (totalDerivedExtensionScalars.{u, u, v} f).comparison hP hF)

section RepresentativeIsomorphisms
universe u₁ u₂ u₃ v₁ v₂ v₃
/-- The conjugation of morphisms by isomorphisms commutes with a composition of functors. -/
private lemma homCongr_map_naturality
    {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) (α : F ⋙ G ≅ H)
    {X Y X' Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') (f : F.obj X ⟶ F.obj Y) :
    Iso.homCongr (α.app X') (α.app Y')
        (G.map (Iso.homCongr (F.mapIso eX) (F.mapIso eY) f)) =
      Iso.homCongr (H.mapIso eX) (H.mapIso eY)
        (Iso.homCongr (α.app X) (α.app Y) (G.map f)) := by
  simp only [Iso.homCongr_apply, Functor.mapIso_inv, Functor.mapIso_hom,
    Functor.map_comp, Iso.app_inv, Iso.app_hom, Category.assoc]
  have hx := α.inv.naturality eX.inv
  have hy := α.hom.naturality eY.hom
  dsimp only [Functor.comp_map] at hx hy
  rw [← reassoc_of% hx, hy]

end RepresentativeIsomorphisms

section ScalarTowerNaturality

/-- `homComplexBaseChangeHomologyEquivLeftDerivedHom` is natural in the ring. -/
private lemma homComplexBaseChangeHomologyEquivLeftDerivedHom_comp
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (P F : CochainComplex (ModuleCat.{max u v} A) ℤ) (a b d : ℤ)
    [P.IsStrictlyLE d] [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)]
    (hP : IsIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P))
    (hF : IsIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app F))
    (hP' : IsIso ((totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P))
    (hF' : IsIso ((totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app F))
    (x : (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj
      (HomComplexR A P F)).homology 0) :
    let Ef := (ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)
    let Eg := (ModuleCat.extendScalars.{u, u, max u v} g).mapHomologicalComplex (.up ℤ)
    let Efg := (ModuleCat.extendScalars.{u, u, max u v} (g.comp f)).mapHomologicalComplex (.up ℤ)
    let e : Efg ≅ Ef ⋙ Eg := NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsComp.{u, max u v} f g) (.up ℤ)
    let UC := (forget₂ (ModuleCat.{max u v} C) Ab).mapHomologicalComplex (.up ℤ)
    let τ := extensionScalarsUnitComplex g (Ef.obj (HomComplexR A P F)) ≫
      UC.map (e.inv.app (HomComplexR A P F))
    homComplexBaseChangeHomologyEquivLeftDerivedHom (g.comp f) P F a b d
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison hP' hF'
        (homologyForgetMap (E := Ef.obj (HomComplexR A P F))
        (F := Efg.obj (HomComplexR A P F)) τ 0 x) =
      derivedHomBaseChange f g
        (homComplexBaseChangeHomologyEquivLeftDerivedHom f P F a b d
          (totalDerivedExtensionScalars.{u, u, v} f).functor
          (totalDerivedExtensionScalars.{u, u, v} f).comparison hP hF x) := by
  intro Ef Eg Efg e UC τ
  have := isKProjective_extendScalars_obj f P d
  have := isKProjective_extendScalars_obj (g.comp f) P d
  have hx := ConcreteCategory.congr_hom (homComplexBaseChange_homology_naturality f g P F) x
  refine (congrArg (fun y ↦ Iso.homCongr
    (asIso ((totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P)).symm
    (asIso ((totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app F)).symm
      (homComplexRHomologyEquivDerivedHom (Efg.obj P) (Efg.obj F) y)) hx.symm).trans ?_
  refine homComplexRHomologyEquivDerivedHom_naturality_congr
    (Ef.obj P) (Ef.obj F) (Efg.obj P) (Efg.obj F)
    (asIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P) :)
    (asIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app F) :) _ _ _ _
    (fun z ↦ ⟨e.hom.app P ≫ Eg.map z ≫ e.inv.app F, ?_, ?_⟩) _
  · exact (congrArg _ (homComplexMap_ofHom _ z)).trans
      (homComplexPrePostcomp_ofHom (e.hom.app P) (e.inv.app F) (Eg.map z))
  · exact (derivedHomBaseChange_ofHom f g P F z).trans (_ ≫=
      ((DerivedCategory.Q.map_comp_assoc _ _ _).trans
        (_ ≫= DerivedCategory.Q.map_comp_assoc _ _ _)).symm)

private lemma tensorHomComplexHomologyEquivDerivedHom_apply
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{max u v} A) ℤ) (a b d : ℤ)
    [P.IsStrictlyLE d] [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)]
    (hP : IsIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P))
    (hF : IsIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app F))
    (x : ((tensorComplexFunctor (HomComplexR A P F)).obj
      ((commAlgCatEquivUnder (CommRingCat.of A)).inverse.obj
        (Under.mk (CommRingCat.ofHom f)))).homology 0) :
    tensorHomComplexHomologyEquivDerivedHom f P F a b d hP hF x =
      homComplexBaseChangeHomologyEquivLeftDerivedHom f P F a b d
        (totalDerivedExtensionScalars.{u, u, v} f).functor
        (totalDerivedExtensionScalars.{u, u, v} f).comparison hP hF
          (tensorComplexHomologyEquiv (Under.mk (CommRingCat.ofHom f))
            (HomComplexR A P F) 0 x) := rfl

/-- `tensorHomComplexHomologyEquivDerivedHom` is natural in the algebra. -/
private lemma tensorHomComplexHomologyEquivDerivedHom_naturality
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (f' : A →+* C) (h : g.comp f = f')
    (P F : CochainComplex (ModuleCat.{max u v} A) ℤ) (a b d : ℤ)
    [P.IsStrictlyLE d] [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)]
    (hP : IsIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P))
    (hF : IsIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app F))
    (hP' : IsIso ((totalDerivedExtensionScalars.{u, u, v} f').comparison.app P))
    (hF' : IsIso ((totalDerivedExtensionScalars.{u, u, v} f').comparison.app F)) :
    letI := f.toAlgebra
    letI := f'.toAlgebra
    let q : B →ₐ[A] C := { __ := g, commutes' := fun x ↦ congrArg (fun k : A →+* C ↦ k x) h }
    ∀ x : ((tensorComplexFunctor (HomComplexR A P F)).obj
        (CommAlgCat.of A B)).homology 0,
      tensorHomComplexHomologyEquivDerivedHom f' P F a b d hP' hF'
        (HomologicalComplex.homologyMap
          ((tensorComplexFunctor (HomComplexR A P F)).map (CommAlgCat.ofHom q)) 0 x)
            =
      derivedHomBaseChangeAlong f g f' h
        (tensorHomComplexHomologyEquivDerivedHom f P F a b d hP hF x) := by
  subst f'
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  intro q x
  rw [derivedHomBaseChangeAlong_rfl]
  refine (tensorHomComplexHomologyEquivDerivedHom_apply (g.comp f) P F a b d hP' hF' _).trans ?_
  have h₁ := congrArg (homComplexBaseChangeHomologyEquivLeftDerivedHom (g.comp f) P F a b d
    (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor
    (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison hP' hF')
      (tensorComplexHomologyEquiv_comp f g (HomComplexR A P F) 0 x)
  have h₂ := homComplexBaseChangeHomologyEquivLeftDerivedHom_comp f g P F a b d hP hF hP' hF'
    (tensorComplexHomologyEquiv (Under.mk (CommRingCat.ofHom f)) (HomComplexR A P F) 0 x)
  refine (h₁.trans h₂).trans ?_
  exact congrArg (derivedHomBaseChange f g)
    (tensorHomComplexHomologyEquivDerivedHom_apply f P F a b d hP hF x).symm

/-- The functor of morphisms between the extensions of scalars of `P` and `F` preserves a filtered
colimit of algebras, if the derived extension of scalars of `F` is its extension of scalars over
each of them. -/
private def isColimitDerivedHomFunctorOfRepresentatives
    {A : Type u} [CommRing A]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    (J : I ⥤ Under (CommRingCat.of A)) (c : Cocone J)
    (hc : IsColimit (((commAlgCatEquivUnder (CommRingCat.of A)).inverse ⋙
      forget (CommAlgCat.{u} A)).mapCocone c))
    (P F : CochainComplex (ModuleCat.{max u v} A) ℤ) (a b d : ℤ)
    [P.IsStrictlyLE d] [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Free A (P.X i)]
    (hF : ∀ i, IsIso ((totalDerivedExtensionScalars.{u, u, v}
      (J.obj i).hom.hom).comparison.app F))
    (hF' : IsIso ((totalDerivedExtensionScalars.{u, u, v} c.pt.hom.hom).comparison.app F)) :
    IsColimit ((derivedHomFunctor (DerivedCategory.Q.obj P)
      (DerivedCategory.Q.obj F)).mapCocone c) := by
  have (n : ℤ) : Module.Flat A (P.X n) := inferInstance
  have hP (B : Under (CommRingCat.of A)) :
      IsIso ((totalDerivedExtensionScalars.{u, u, v} B.hom.hom).comparison.app P) :=
    isIso_comparison_app_of_isStrictlyLE_flat
      (totalDerivedExtensionScalars.{u, u, v} B.hom.hom) P d
  let T := (commAlgCatEquivUnder (CommRingCat.of A)).inverse ⋙
    tensorComplexFunctor (HomComplexR A P F) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{max u v} A) (.up ℤ) 0 ⋙ forget _
  have hT : IsColimit (T.mapCocone c) :=
    isColimitTensorComplexHomology
      (c := (commAlgCatEquivUnder (CommRingCat.of A)).inverse.mapCocone c)
      hc (HomComplexR A P F) 0
  let H := derivedHomFunctor (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj F)
  have key {X Y : Under (CommRingCat.of A)}
      (hX : IsIso ((totalDerivedExtensionScalars.{u, u, v} X.hom.hom).comparison.app F))
      (hY : IsIso ((totalDerivedExtensionScalars.{u, u, v} Y.hom.hom).comparison.app F))
      (φ : X ⟶ Y) (x) :=
    tensorHomComplexHomologyEquivDerivedHom_naturality X.hom.hom φ.right.hom Y.hom.hom
      (congrArg CommRingCat.Hom.hom (Under.w φ)) P F a b d (hP X) hX (hP Y) hY x
  apply isColimitOfTypeEquiv (T.mapCocone c) (H.mapCocone c) hT
    (fun i ↦ tensorHomComplexHomologyEquivDerivedHom.{u, v} (A := A) (J.obj i).hom.hom P F a b d
      (hP _) (hF i))
    (tensorHomComplexHomologyEquivDerivedHom.{u, v} (A := A) c.pt.hom.hom P F a b d (hP _) hF')
  · intro i j q x
    exact key (hF i) (hF j) (J.map q) x
  · intro i x
    exact key (Y := c.pt) (hF i) hF' (c.ι.app i) x

/-- The preservation of a colimit by `derivedHomFunctor` depends on the objects up to isomorphism.
-/
private def isColimitDerivedHomFunctorOfIso
    {A : Type u} [CommRing A]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    (J : I ⥤ Under (CommRingCat.of A)) (c : Cocone J)
    {K L K' L' : DerivedCategory (ModuleCat.{max u v} A)}
    (eK : K ≅ K') (eL : L ≅ L')
    (hc : IsColimit ((derivedHomFunctor K L).mapCocone c)) :
    IsColimit ((derivedHomFunctor K' L').mapCocone c) := by
  apply isColimitOfTypeEquiv
    ((derivedHomFunctor K L).mapCocone c)
    ((derivedHomFunctor K' L').mapCocone c) hc
    (fun i ↦ Iso.homCongr
      ((totalDerivedExtensionScalars.{u, u, v} (J.obj i).hom.hom).functor.mapIso eK)
      ((totalDerivedExtensionScalars.{u, u, v} (J.obj i).hom.hom).functor.mapIso eL))
    (Iso.homCongr
      ((totalDerivedExtensionScalars.{u, u, v} c.pt.hom.hom).functor.mapIso eK)
      ((totalDerivedExtensionScalars.{u, u, v} c.pt.hom.hom).functor.mapIso eL))
  all_goals
    have key {X Y : Under (CommRingCat.of A)} (φ : X ⟶ Y) (x) :=
      (homCongr_map_naturality _ _ _
        (derivedExtensionScalarsComp.{u, v} X.hom.hom φ.right.hom ≪≫
          derivedExtensionScalarsCongr (congrArg CommRingCat.Hom.hom (Under.w φ))) eK eL x).symm
  · intro i j q x
    exact key (J.map q) x
  · intro i x
    exact key (c.ι.app i) x

end ScalarTowerNaturality
end HomComplexHomology

section LiftedHomRepresentatives
universe u v w
attribute [local instance] RingHomInvPair.of_ringEquiv Algebra.TensorProduct.rightAlgebra

/-- The restriction of scalars along an isomorphism of rings is a semilinear isomorphism. -/
private def restrictScalarsSemilinearEquiv {R : Type u} {S : Type v}
    [Ring R] [Ring S] (e : R ≃+* S) (M : ModuleCat.{w} S) :
    (ModuleCat.restrictScalars e.toRingHom).obj M ≃ₛₗ[RingHomClass.toRingHom e] M :=
  LinearEquiv.ofBijective
    ((ModuleCat.semilinearMapAddEquiv (RingHomClass.toRingHom e) _ M).symm (𝟙 _))
    Function.bijective_id

/-- The restriction of scalars along an isomorphism of rings preserves free modules. -/
private lemma free_restrictScalars_of_ringEquiv {R : Type u} {S : Type v}
    [Ring R] [Ring S] (e : R ≃+* S) (M : ModuleCat.{w} S) [Module.Free S M] :
    Module.Free R ((ModuleCat.restrictScalars e.toRingHom).obj M) :=
  Module.Free.of_equiv (restrictScalarsSemilinearEquiv e M).symm

/-- The restriction of scalars along an isomorphism of rings preserves finite modules. -/
private lemma finite_restrictScalars_of_ringEquiv {R : Type u} {S : Type v}
    [Ring R] [Ring S] (e : R ≃+* S) (M : ModuleCat.{w} S) [Module.Finite S M] :
    Module.Finite R ((ModuleCat.restrictScalars e.toRingHom).obj M) :=
  Module.Finite.of_surjective (restrictScalarsSemilinearEquiv e M).symm.toLinearMap
    (restrictScalarsSemilinearEquiv e M).symm.surjective

/-- On a bounded above complex over `A` that is flat over `R`, with `A` flat over `R`, the derived
extension of scalars to `S ⊗ A` is the extension of scalars. -/
lemma isIso_tensorBaseChange_comparison_app_of_flat
    {R : Type uR} [CommRing R] (A : Type uA) [CommRing A] [Algebra R A]
    [Module.Flat R A] (S : Type uR) [CommRing S] [Algebra R S]
    (P : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{uR} A)) ℤ)
    (d : ℤ) [P.IsStrictlyLE d]
    [∀ n, Module.Flat R ((ModuleCat.restrictScalars
      (algebraMap R (ULift.{uR} A))).obj (P.X n))] :
    IsIso ((totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
      ((Algebra.TensorProduct.includeRight.toRingHom : A →+* S ⊗[R] A).comp
        ULift.ringEquiv.toRingHom)).comparison.app P) := by
  let A' := ULift.{uR} A
  let B := S ⊗[R] A
  let f : A' →ₐ[R] B := Algebra.TensorProduct.includeRight.comp ULift.algEquiv.toAlgHom
  let : Algebra A' B := f.toRingHom.toAlgebra
  let : IsScalarTower R A' B := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  let e : S ⊗[R] A' ≃ₐ[S] B :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) ULift.algEquiv
  have : Algebra.IsPushout R S A' B := Algebra.IsPushout.of_equiv e (by
    ext x
    change e (1 ⊗ₜ[R] x) = f x
    change (Algebra.TensorProduct.map (AlgHom.id S S)
      (ULift.algEquiv : A' ≃ₐ[R] A).toAlgHom) (1 ⊗ₜ[R] x) = _
    rw [Algebra.TensorProduct.map_tmul]
    rfl)
  let DA := totalDerivedExtensionScalars.{max uR uA, max uR uA, uM} f.toRingHom
  exact isIso_comparison_app_of_isPushout.{uR, max uR uA, uM} (R := R) (S := S)
    DA.functor DA.comparison DA.isLeftDerived P d

end LiftedHomRepresentatives

section TorAmplitudeLift

universe u v

open MonoidalCategory

section Coinciding

variable {S : Type u} [CommRing S]

/-- The cohomology of `K ⊗ᴸ N`, computed with a projective resolution of `N`, is zero if that of a
derived functor of the tensor product with `N` is: a K-flat resolution of `K` computes both. -/
private theorem isZero_derivedTensorHomology_of_termwiseDerived
    (K : CochainComplex (ModuleCat.{u} S) ℤ) (N : ModuleCat.{u} S) (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).obj
      ((termwiseDerived N).obj (DerivedCategory.Q.obj K)))) :
    IsZero (DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology K N i) := by
  obtain ⟨E, π, hE, _, hπ, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution K
  have hPN : (DCAG.TorAmplitude.FaithfullyFlat.projResComplex N).KFlat :=
    kFlat_of_isStrictlyLE_projective (ProjectiveResolution.of N).cochainComplex 0 inferInstance
  have := quasiIso_tensorRight_map hPN π
  have h₁ : IsIso (HomologicalComplex.homologyMap
      ((tensorRight (DCAG.TorAmplitude.FaithfullyFlat.projResComplex N)).map π) i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ i).1 inferInstance
  refine (asIso (HomologicalComplex.homologyMap
    ((tensorRight (DCAG.TorAmplitude.FaithfullyFlat.projResComplex N)).map π)
      i)).isZero_iff.1 ?_
  have := quasiIso_tensorLeft_map E hE (ProjectiveResolution.of N).π'
  have h₂ : IsIso (HomologicalComplex.homologyMap
      ((tensorLeft E).map (ProjectiveResolution.of N).π') i) :=
    (quasiIsoAt_iff_isIso_homologyMap _ i).1 inferInstance
  refine (asIso (HomologicalComplex.homologyMap
    ((tensorLeft E).map (ProjectiveResolution.of N).π') i)).isZero_iff.2 ?_
  refine ((HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (ComplexShape.up ℤ) i).mapIso
    (DCAG.TorAmplitude.tensorSwapIso E
        ((CochainComplex.singleFunctor (ModuleCat.{u} S) 0).obj N) ≪≫
      DCAG.TorAmplitude.FaithfullyFlat.singleTensorLeftMapHomologicalComplexIso N E ≪≫
      (NatIso.mapHomologicalComplex (tensorLeftIsoTensorModuleRight.{u, u} N)
        (ComplexShape.up ℤ)).app E)).isZero_iff.2 ?_
  have hcounit : IsIso ((termwiseDerivedCounit N).app E) := by
    have := isLeftDerivedFunctor_termwiseDerivedCounit N
    exact isIso_derivedComparison_app_of_kFlat.{u, u} N (termwiseDerived N)
      (termwiseDerivedCounit N) E hE
  exact ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).mapIso
      ((termwiseDerived N).mapIso (asIso (DerivedCategory.Q.map π)).symm ≪≫
        asIso ((termwiseDerivedCounit N).app E)) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).app _).isZero_iff.1 h

/-- The tensor products with isomorphic modules are isomorphic functors. -/
private def tensorModuleRightCongr {N N' : ModuleCat.{u} S} (α : N ≅ N') :
    tensorModuleRight N ≅ tensorModuleRight N' :=
  NatIso.ofComponents
    (fun M ↦ (TensorProduct.congr (LinearEquiv.refl S M) α.toLinearEquiv).toModuleIso) (by
      intro X Y f
      ext : 1
      apply TensorProduct.ext'
      intro x y
      rfl)

/-- The derived tensor products with isomorphic modules are isomorphic functors. -/
private def termwiseDerivedCongr {N N' : ModuleCat.{u} S} (α : N ≅ N') :
    termwiseDerived N ≅ termwiseDerived N' := by
  letI := isLeftDerivedFunctor_termwiseDerivedCounit N
  letI := isLeftDerivedFunctor_termwiseDerivedCounit N'
  exact Functor.leftDerivedNatIso _ _ (termwiseDerivedCounit N) (termwiseDerivedCounit N')
    (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (tensorModuleRightCongr α) (ComplexShape.up ℤ))
      DerivedCategory.Q)

end Coinciding

section ScalarLift

variable {R : Type u} [CommRing R]

/-- The Tor amplitude of a complex does not change when the ring is lifted to the universe of the
modules. -/
private theorem hasTorAmplitude_scalarLift_complex
    (D : DerivedTensoringDatum.{u, max u v} R)
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (a b : ℤ)
    (h : HasTorAmplitude D.tensor D.comparison D.isLeftDerived
      (DerivedCategory.Q.obj K) a b) :
    DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      (((scalarLift.{u, v} (R := R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a b := by
  intro N' i hi
  let G := scalarLift.{u, v} (R := R)
  let := scalarLift_isEquivalence.{u, v} (R := R)
  let M := G.objPreimage N'
  let := D.isLeftDerived M
  refine isZero_derivedTensorHomology_of_termwiseDerived _ N' i ?_
  refine ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} R)) i).mapIso
    ((derivedTensorScalarLiftIso.{u, v}
        (D.tensor.flip.obj ((DerivedCategory.singleFunctor
          (ModuleCat.{max u v} R) 0).obj M)) M (D.comparison M)).app
        (DerivedCategory.Q.obj K) ≪≫
      (termwiseDerived (G.obj M)).mapIso (G.mapDerivedCategoryFactors.app K) ≪≫
      (termwiseDerivedCongr (G.objObjPreimageIso N')).app
        (DerivedCategory.Q.obj (((scalarLift.{u, v} (R := R)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)))).isZero_iff.1 ?_
  exact scalarLift_map_isZero_homology _ i
    (h M i (by simpa only [Set.mem_Icc, not_and_or, not_le] using hi))

end ScalarLift

end TorAmplitudeLift

/-- A pseudo-coherent `K` is represented by a bounded above complex of finite free modules, and an
`L` of finite Tor dimension over `R` by a bounded complex of modules flat over `R`. -/
private theorem exists_bounded_homComplex_representatives
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    (D : DerivedTensoringDatum.{uR, max uR uA uM} R)
    (K L : DerivedCategory (ModuleCat.{max uR uA uM} A))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hL : HasFiniteTorDimension D.tensor D.comparison D.isLeftDerived
      ((ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategory.obj L)) :
    ∃ (P F : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ),
      Nonempty (DerivedCategory.Q.obj P ≅ K) ∧ Nonempty (DerivedCategory.Q.obj F ≅ L) ∧
      (∃ d : ℤ, P.IsStrictlyLE d) ∧
      (∀ i : ℤ, Module.Finite A (P.X i) ∧ Module.Free A (P.X i)) ∧
      (∃ a b : ℤ, F.IsStrictlyGE a ∧ F.IsStrictlyLE b) ∧
      (∀ i : ℤ, Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj (F.X i))) := by
  let PK := DerivedCategory.Q.objPreimage K
  let PL := DerivedCategory.Q.objPreimage L
  let eK := DerivedCategory.Q.objObjPreimageIso K
  let eL := DerivedCategory.Q.objObjPreimageIso L
  have hPK : DCAG.PseudoCoherence.IsPseudoCoherent (DerivedCategory.Q.obj PK) := by
    obtain ⟨Q, hQ, ⟨eQ⟩⟩ := hK
    exact ⟨Q, hQ, ⟨eQ ≪≫ eK.symm⟩⟩
  have hPK' (m : ℤ) : DCAG.PseudoCoherence.IsPseudoCoherentFrom (DerivedCategory.Q.obj PK) m := by
    obtain ⟨Q, hQ, α, hα⟩ := (DCAG.PseudoCoherence.pseudoCoherent_iff_all _).mp hPK m
    exact ⟨Q, ⟨hQ.lowerBound, hQ.upperBound, hQ.finiteFree⟩, α, hα⟩
  obtain ⟨a, b, hL⟩ := hL
  let U := ModuleCat.restrictScalars (algebraMap R A)
  let PR := (U.mapHomologicalComplex (.up ℤ)).obj PL
  let eR : DerivedCategory.Q.obj PR ≅ U.mapDerivedCategory.obj L :=
    (U.mapDerivedCategoryFactors.app PL).symm ≪≫ U.mapDerivedCategory.mapIso eL
  have hPR : HasTorAmplitude D.tensor D.comparison D.isLeftDerived
      (DerivedCategory.Q.obj PR) a b := by
    intro M i hi
    exact (hL M i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso
      ((D.tensor.mapIso eR).app ((DerivedCategory.singleFunctor _ 0).obj M)))
  have hPL := hasTorAmplitude_scalarLift_complex.{uR, max uA uM} D PR a b hPR
  have hPL' : ∃ a b : ℤ, DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude
      (((ModuleCat.restrictScalars ((algebraMap R A).comp
        (ULift.ringEquiv : ULift.{max uA uM} R ≃+* R).toRingHom)).mapHomologicalComplex
        (.up ℤ)).obj PL) a b := ⟨a, b, hPL⟩
  obtain ⟨P, F, eP, eF, hd, hP, hFbounds, hF, _⟩ :=
    DCAG.RelativelyPerfect.exists_homComplex_representation.{uR, uA, uM, uR} R A PK PL hPK'
      hPL'
  exact ⟨P, F, ⟨eP ≪≫ eK⟩, ⟨eF ≪≫ eL⟩, hd, hP, hFbounds, hF⟩

end PseudoCoherence
