/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Colimit/DerivedExtensionPseudofunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.HomComplexColimit
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
import Preliminaries.MoreOnAlgebra.HomComplex.Linear
import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ComplexDescent
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.ExtensionScalars
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.HomComplexColimit
import all Preliminaries.MoreOnAlgebra.RelativelyPerfect.Colimit.RingColimit

/-!
# Derived extension of scalars as a pseudofunctor

The derived categories of modules with the derived extensions of scalars form a pseudofunctor on
commutative rings. The derived extension of scalars along the base change `S ⊗ A₀ → T ⊗ A₀` of a
homomorphism `S → T` maps complexes that are perfect relative to `S` to complexes that are perfect
relative to `T`. The morphisms between two extensions of scalars to the rings `A_i` of a filtered
diagram have as their colimit those over the colimit `A`.

## Main results

* `PseudoCoherence.isRelativelyPerfect_tensorProduct_map`: the base change of relatively perfect
  complexes

## References

* [Stacks Project, Tag 0DHX](https://stacks.math.columbia.edu/tag/0DHX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open DCAG.TorAmplitude
open scoped TensorProduct

namespace PseudoCoherence

universe uI uJ uR uA uM

attribute [local instance] HasDerivedCategory.standard

section StageHomColimit

attribute [local instance] CochainComplex.HomComplex.Cochain.isScalarTower

/-- `exists_bounded_homComplex_representatives` over the lift of `A₀` to a larger universe. -/
private theorem exists_bounded_homComplex_representatives_ulift
    {R₀ : Type uR} [CommRing R₀] {A₀ : Type uA} [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    (D₀ : DerivedTensoringDatum.{uR, max uR uA uM} R₀)
    (K₀ L₀ : DerivedCategory (ModuleCat.{max uR uA uM} A₀))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K₀)
    (hL : HasFiniteTorDimension D₀.tensor D₀.comparison D₀.isLeftDerived
      ((ModuleCat.restrictScalars (algebraMap R₀ A₀)).mapDerivedCategory.obj L₀)) :
    letI W := (ModuleCat.restrictScalars.{max uR uA uM}
      (ULift.ringEquiv.toRingHom : ULift.{uR} A₀ →+* A₀)).mapDerivedCategory
    ∃ P F : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{uR} A₀)) ℤ,
      Nonempty (DerivedCategory.Q.obj P ≅ W.obj K₀) ∧
      Nonempty (DerivedCategory.Q.obj F ≅ W.obj L₀) ∧
      (∃ d : ℤ, P.IsStrictlyLE d) ∧
      (∀ i : ℤ, Module.Finite (ULift.{uR} A₀) (P.X i) ∧ Module.Free (ULift.{uR} A₀) (P.X i)) ∧
      (∃ a b : ℤ, F.IsStrictlyGE a ∧ F.IsStrictlyLE b) ∧
      ∀ i : ℤ, Module.Flat R₀
        ((ModuleCat.restrictScalars (algebraMap R₀ (ULift.{uR} A₀))).obj (F.X i)) := by
  obtain ⟨P, Q, ⟨eP⟩, ⟨eQ⟩, ⟨d, _⟩, hP, ⟨a, b, _, _⟩, hQ⟩ :=
    exists_bounded_homComplex_representatives.{uR, uA, uM} D₀ K₀ L₀ hK hL
  let Res := ModuleCat.restrictScalars.{max uR uA uM}
    (ULift.ringEquiv.toRingHom : ULift.{uR} A₀ →+* A₀)
  let ResC := Res.mapHomologicalComplex (.up ℤ)
  let e (E : CochainComplex (ModuleCat.{max uR uA uM} A₀) ℤ) :
      DerivedCategory.Q.obj (ResC.obj E) ≅ Res.mapDerivedCategory.obj (DerivedCategory.Q.obj E) :=
    (Res.mapDerivedCategoryFactors.app E).symm
  refine ⟨ResC.obj P, ResC.obj Q, ⟨e P ≪≫ Res.mapDerivedCategory.mapIso eP⟩,
    ⟨e Q ≪≫ Res.mapDerivedCategory.mapIso eQ⟩, ⟨d, inferInstance⟩, fun n ↦ ?_,
      ⟨a, b, inferInstance, inferInstance⟩, fun n ↦ ?_⟩
  · have := (hP n).1
    have := (hP n).2
    exact ⟨finite_restrictScalars_of_ringEquiv ULift.ringEquiv (P.X n),
      free_restrictScalars_of_ringEquiv ULift.ringEquiv (P.X n)⟩
  · have := hQ n
    let r := (ModuleCat.restrictScalarsComp' (algebraMap R₀ (ULift.{uR} A₀))
      (ULift.ringEquiv.toRingHom : ULift.{uR} A₀ →+* A₀) (algebraMap R₀ A₀)
      (by ext r; rfl)).symm.app (Q.X n)
    exact Module.Flat.of_linearEquiv r.toLinearEquiv

/-- For a pseudo-coherent `K₀` and an `L₀` of finite Tor dimension over `R₀`, the morphisms between
their extensions of scalars to `A` are the colimit of those between the extensions to the `A_i`. -/
private def isColimitStageDerivedHomFunctor
    {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] [IsFiltered I]
    (F : I ⥤ CommAlgCat.{uR} R₀) (c : Cocone F)
    (hc : IsColimit ((CommAlgCat.uliftFunctor.{max uI uJ, uR, uR} R₀).mapCocone c))
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] [Module.Flat R₀ A₀]
    (D₀ : DerivedTensoringDatum.{uR, max uR uA uM} R₀)
    (K₀ L₀ : DerivedCategory (ModuleCat.{max uR uA uM} A₀))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K₀)
    (hL : HasFiniteTorDimension D₀.tensor D₀.comparison D₀.isLeftDerived
      ((ModuleCat.restrictScalars (algebraMap R₀ A₀)).mapDerivedCategory.obj L₀)) :
    let W := (ModuleCat.restrictScalars.{max uR uA uM}
      (ULift.ringEquiv.toRingHom : ULift.{uR} A₀ →+* A₀)).mapDerivedCategory
    IsColimit ((derivedHomFunctor.{max uR uA, uM} (W.obj K₀) (W.obj L₀)).mapCocone
      (stageUnderCocone c A₀)) := by
  intro W
  apply Classical.choice
  obtain ⟨P, F', ⟨eP⟩, ⟨eF⟩, ⟨d, _⟩, hP, ⟨a, b, _, _⟩, hF⟩ :=
    exists_bounded_homComplex_representatives_ulift.{uR, uA, uM} D₀ K₀ L₀ hK hL
  refine ⟨?_⟩
  have (n : ℤ) : Module.Finite (ULift.{uR} A₀) (P.X n) := (hP n).1
  have (n : ℤ) : Module.Free (ULift.{uR} A₀) (P.X n) := (hP n).2
  have (i : I) : IsIso ((totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
      ((stageUnderFunctor F A₀).obj i).hom.hom).comparison.app F') :=
    isIso_tensorBaseChange_comparison_app_of_flat.{uR, uA, uM} A₀ (F.obj i) F' b
  have : IsIso ((totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
      (stageUnderCocone c A₀).pt.hom.hom).comparison.app F') :=
    isIso_tensorBaseChange_comparison_app_of_flat.{uR, uA, uM} A₀ c.pt F' b
  apply isColimitDerivedHomFunctorOfIso.{uI, uJ, max uR uA, uM}
    (stageUnderFunctor F A₀) (stageUnderCocone c A₀) eP eF
  exact isColimitDerivedHomFunctorOfRepresentatives.{uI, uJ, max uR uA, uM}
    (stageUnderFunctor F A₀) (stageUnderCocone c A₀)
    (isColimitForgetStageUnderCocone hc A₀) P F' a b d inferInstance inferInstance

end StageHomColimit

section DerivedExtensionPseudofunctor

universe u v
open scoped CategoryTheory.Bicategory

/-- `derivedExtensionScalarsComp` satisfies the left unit law. -/
private theorem derivedExtensionScalarsComp_id_left
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (X : DerivedCategory (ModuleCat.{max u v} A)) :
    (totalDerivedExtensionScalars.{u, u, v} f).functor.map
        ((derivedExtensionScalarsId.{u, v} A).hom.app X) ≫
      (derivedExtensionScalarsComp.{u, v} (RingHom.id A) f).hom.app X = 𝟙 _ := by
  let T := totalDerivedExtensionScalars.{u, u, v} f
  let U := totalDerivedExtensionScalars.{u, u, v} (RingHom.id A)
  let e := derivedExtensionScalarsId.{u, v} A
  have hc := derivedExtensionScalarsComp_assoc (RingHom.id A) (RingHom.id A) f X
  have hu := derivedExtensionScalarsComp_id (RingHom.id A) X
  have hη : U.functor.map (e.hom.app X) = e.hom.app (U.functor.obj X) := by
    apply (cancel_epi (e.hom.app X)).mp
    exact (e.hom.naturality (e.hom.app X)).symm
  have hL : (derivedExtensionScalarsComp.{u, v} (RingHom.id A) f).hom.app (U.functor.obj X) =
      T.functor.map ((derivedExtensionScalarsComp.{u, v} (RingHom.id A) (RingHom.id A)).hom.app X)
        :=
    ((cancel_mono ((derivedExtensionScalarsComp.{u, v} (RingHom.id A) f).hom.app X)).mp hc).symm
  have hleft : (derivedExtensionScalarsComp.{u, v} (RingHom.id A) f).hom.app X ≫ T.functor.map
    (e.hom.app X) = 𝟙 _ := by
    calc
      _ = T.functor.map (U.functor.map (e.hom.app X)) ≫
          (derivedExtensionScalarsComp.{u, v} (RingHom.id A) f).hom.app (U.functor.obj X) :=
        ((derivedExtensionScalarsComp.{u, v} (RingHom.id A) f).hom.naturality (e.hom.app X)).symm
      _ = T.functor.map (e.hom.app (U.functor.obj X) ≫
          (derivedExtensionScalarsComp.{u, v} (RingHom.id A) (RingHom.id A)).hom.app X) := by
        rw [hη, hL, T.functor.map_comp]
      _ = 𝟙 _ := by rw [hu, T.functor.map_id]
  apply (cancel_mono (T.functor.map (e.hom.app X))).mp
  rw [Category.assoc, hleft]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The associativity of `derivedExtensionScalarsComp`, as an equation with the identity. -/
private lemma derivedExtensionScalarsComp_pentagon
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* C) (h : C →+* D) (X : DerivedCategory (ModuleCat.{max u v} A)) :
    (derivedExtensionScalarsComp.{u, v} (g.comp f) h).inv.app X ≫
      (totalDerivedExtensionScalars.{u, u, v} h).functor.map
        ((derivedExtensionScalarsComp.{u, v} f g).inv.app X) ≫
      (derivedExtensionScalarsComp.{u, v} g h).hom.app
        ((totalDerivedExtensionScalars.{u, u, v} f).functor.obj X) ≫
      (derivedExtensionScalarsComp.{u, v} f (h.comp g)).hom.app X = 𝟙 _ := by
  rw [← derivedExtensionScalarsComp_assoc f g h X, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app]

/-- The left unit law for the inverses. -/
private lemma derivedExtensionScalarsComp_inv_id_left {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (X : DerivedCategory (ModuleCat.{max u v} A)) :
    (derivedExtensionScalarsComp.{u, v} (RingHom.id A) f).inv.app X ≫
      (totalDerivedExtensionScalars.{u, u, v} f).functor.map
        ((derivedExtensionScalarsId.{u, v} A).inv.app X) = 𝟙 _ := by
  rw [← cancel_epi ((totalDerivedExtensionScalars.{u, u, v} f).functor.map
    ((derivedExtensionScalarsId.{u, v} A).hom.app X) ≫
      (derivedExtensionScalarsComp.{u, v} (RingHom.id A) f).hom.app X)]
  rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
    derivedExtensionScalarsComp_id_left f X, CategoryTheory.Functor.map_id]
  exact (Category.id_comp _).symm

/-- The right unit law for the inverses. -/
private lemma derivedExtensionScalarsComp_inv_id {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (X : DerivedCategory (ModuleCat.{max u v} A)) :
    (derivedExtensionScalarsComp.{u, v} f (RingHom.id B)).inv.app X ≫
      (derivedExtensionScalarsId.{u, v} B).inv.app
        ((totalDerivedExtensionScalars.{u, u, v} f).functor.obj X) = 𝟙 _ := by
  rw [← cancel_epi ((derivedExtensionScalarsId.{u, v} B).hom.app
    ((totalDerivedExtensionScalars.{u, u, v} f).functor.obj X) ≫
      (derivedExtensionScalarsComp.{u, v} f (RingHom.id B)).hom.app X)]
  rw [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app,
    derivedExtensionScalarsComp_id f X]
  exact (Category.id_comp _).symm

/-- The derived categories of modules, as a pseudofunctor on commutative rings with the derived
extensions of scalars. -/
private def derivedExtensionScalarsPseudofunctor :
    LocallyDiscrete CommRingCat.{u} ⥤ᵖ Cat.{max u v + 1, max u v + 1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun A : CommRingCat.{u} ↦ Cat.of (DerivedCategory (ModuleCat.{max u v} A)))
    (fun f ↦ (totalDerivedExtensionScalars.{u, u, v} f.hom).functor.toCatHom)
    (fun A ↦ Cat.Hom.isoMk (derivedExtensionScalarsId.{u, v} A).symm)
    (fun f g ↦ Cat.Hom.isoMk (derivedExtensionScalarsComp.{u, v} f.hom g.hom).symm)
    (fun f g h ↦ by
      ext X
      refine .trans ?_ (derivedExtensionScalarsComp_pentagon f.hom g.hom h.hom X)
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _)))
    (fun f ↦ by
      ext X
      refine .trans ?_ (derivedExtensionScalarsComp_inv_id_left f.hom X)
      exact congrArg (_ ≫ ·) (Category.comp_id _))
    (fun f ↦ by
      ext X
      refine .trans ?_ (derivedExtensionScalarsComp_inv_id f.hom X)
      exact congrArg (_ ≫ ·) (Category.comp_id _))

/-- A pseudofunctor to categories takes the 2-morphism of an equality to that of the equality of the
images. -/
private lemma map₂_eqToHom_toNatTrans_app {B : Type*} [Bicategory B] (F : Pseudofunctor B Cat)
    {a b : B} {f g : a ⟶ b} (h : f = g) (X : F.obj a) :
    (F.map₂ (eqToHom h)).toNatTrans.app X =
      (eqToHom (congrArg (fun k ↦ (F.map k).toFunctor) h)).app X := by
  subst h
  simp

/-- The unit isomorphism of the pseudofunctor on a diagram of rings. -/
private lemma derivedDiagram_mapId_inv
    {Index : Type uI} [Category.{uJ} Index] (diagram : Index ⥤ CommRingCat.{u})
    (stage : Index) (object : DerivedCategory (ModuleCat.{max u v} (diagram.obj stage))) :
    (((diagram.toPseudofunctor.comp (derivedExtensionScalarsPseudofunctor )).mapId
      ⟨stage⟩).inv.toNatTrans.app object) =
      (derivedExtensionScalarsId.{u, v} (diagram.obj stage)).hom.app object ≫
        (derivedExtensionScalarsCongr.{u, v}
          (congrArg CommRingCat.Hom.hom (diagram.map_id stage).symm)).hom.app object := by
  change (derivedExtensionScalarsId.{u, v} (diagram.obj stage)).hom.app object ≫
      ((derivedExtensionScalarsPseudofunctor ).map₂
        (diagram.toPseudofunctor.mapId ⟨stage⟩).inv).toNatTrans.app object = _
  congr 1
  dsimp [Functor.toPseudofunctor, pseudofunctorOfIsLocallyDiscrete]
  exact map₂_eqToHom_toNatTrans_app _ _ _

/-- The composition isomorphism of the pseudofunctor on a diagram of rings. -/
private lemma derivedDiagram_mapComp_inv
    {Index : Type uI} [Category.{uJ} Index] (diagram : Index ⥤ CommRingCat.{u})
    {source middle target : Index} (first : source ⟶ middle) (second : middle ⟶ target)
    (object : DerivedCategory (ModuleCat.{max u v} (diagram.obj source))) :
    (((diagram.toPseudofunctor.comp (derivedExtensionScalarsPseudofunctor )).mapComp
      first.toLoc second.toLoc).inv.toNatTrans.app object) =
      (derivedExtensionScalarsComp.{u, v} (diagram.map first).hom (diagram.map second).hom).hom.app
        object ≫
        (derivedExtensionScalarsCongr.{u, v}
          (congrArg CommRingCat.Hom.hom (diagram.map_comp first second).symm)).hom.app object := by
  change (derivedExtensionScalarsComp.{u, v} (diagram.map first).hom
    (diagram.map second).hom).hom.app object ≫
      ((derivedExtensionScalarsPseudofunctor ).map₂
        (diagram.toPseudofunctor.mapComp first.toLoc second.toLoc).inv).toNatTrans.app object = _
  congr 1
  dsimp [Functor.toPseudofunctor, pseudofunctorOfIsLocallyDiscrete, Quiver.Hom.toLoc]
  exact map₂_eqToHom_toNatTrans_app _
    (congrArg Quiver.Hom.toLoc (diagram.map_comp first second).symm) _

end DerivedExtensionPseudofunctor

section RelativePerfectionBaseChange

universe uS uB

/-- The extension of scalars of `M` along `A → B` is `B ⊗ M`. -/
private def extendScalarsAlgebraMapEquiv {A : Type uA} {B : Type uB}
    [CommRing A] [CommRing B] [Algebra A B] (M : ModuleCat.{uM} A) :
    (ModuleCat.extendScalars (algebraMap A B)).obj M ≃ₗ[B] B ⊗[A] M := by
  let eB : (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B) ≃ₗ[A] B :=
    { AddEquiv.refl B with
      map_smul' := fun a b ↦ (Algebra.smul_def (R := A) (A := B) a b).symm }
  let e := TensorProduct.congr eB (LinearEquiv.refl A M)
  exact { e.toAddEquiv with
    map_smul' := by
      intro b x
      change e (b • x) = b • e x
      induction x using TensorProduct.inductionOn with
      | tmul c m => exact (TensorProduct.smul_tmul' b (eB c) m).symm
      | add x y hx hy =>
        exact ((congrArg e (smul_add (A := (ModuleCat.extendScalars (algebraMap A B)).obj M)
          b x y)).trans (map_add e _ _)).trans
          ((congrArg₂ (· + ·) hx hy).trans
            ((smul_add b _ _).symm.trans (congrArg (b • ·) (map_add e x y).symm))) }

/-- Extension of scalars preserves finitely presented modules. -/
private lemma finitePresentation_extendScalars {A : Type uA} {B : Type uB}
    [CommRing A] [CommRing B] (f : A →+* B)
    (M : ModuleCat.{uM} A) [Module.FinitePresentation A M] :
    Module.FinitePresentation B ((ModuleCat.extendScalars f).obj M) := by
  let := f.toAlgebra
  exact Module.FinitePresentation.of_equiv (extendScalarsAlgebraMapEquiv M).symm

/-- For a pushout square of rings, the extension of scalars along `A → B` of a module that is flat
over `R` is flat over `S`. -/
private lemma flat_extendScalars_of_isPushout {R : Type uR} {A : Type uA} {S : Type uS} {B : Type
  uB}
    [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
    [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
    (M : ModuleCat.{uM} A)
    [Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj M)] :
    Module.Flat S ((ModuleCat.restrictScalars (algebraMap S B)).obj
      ((ModuleCat.extendScalars (algebraMap A B)).obj M)) := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : Module.Flat R M := inferInstanceAs
    (Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj M))
  let : IsScalarTower R A M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let e := extendScalarsAlgebraMapEquiv (B := B) M
  let e' : ((ModuleCat.restrictScalars (algebraMap S B)).obj
      ((ModuleCat.extendScalars (algebraMap A B)).obj M)) ≃ₗ[S] B ⊗[A] M :=
    { e.toAddEquiv with
      map_smul' := by
        intro s x
        change e ((algebraMap S B s) • x) = s • e x
        exact (map_smul e _ x).trans (IsScalarTower.algebraMap_smul B s (e x)) }
  exact Module.Flat.of_linearEquiv
    (e'.trans (Algebra.IsPushout.cancelBaseChange R S A B M))

/-- For a pushout square of rings with `R → A` flat of finite presentation, the derived extension of
scalars along `A → B` maps complexes perfect relative to `R` to complexes perfect relative to `S`.
-/
private theorem isRelativelyPerfect_derivedExtensionScalars_of_isPushout
    {R S : Type uR} {A B : Type uA}
    [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
    [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R S A B]
    [Module.Flat R A] [Algebra.FinitePresentation R A]
    [Module.Flat S B] [Algebra.FinitePresentation S B]
    (D : DerivedTensoringDatum.{uR, max uR uA uM} R)
    (D' : DerivedTensoringDatum.{uR, max uR uA uM} S)
    (L : DerivedCategory (ModuleCat.{max uR uA uM} A) ⥤
      DerivedCategory (ModuleCat.{max uR uA uM} B))
    (α : DerivedCategory.Q ⋙ L ⟶
      extensionOfScalarsComplexGeneral.{uA, max uR uM, uA} (algebraMap A B))
    (hL : L.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} A) (.up ℤ)))
    (K : DerivedCategory (ModuleCat.{max uR uA uM} A))
    (hK : IsRelativelyPerfect.{uR, uA, uM} D.tensor D.comparison D.isLeftDerived K) :
    IsRelativelyPerfect.{uR, uA, uM} D'.tensor D'.comparison D'.isLeftDerived
      (L.obj K) := by
  obtain ⟨P, ⟨a, ha⟩, ⟨b, hb⟩, hP, ⟨eP⟩⟩ :=
    (isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation_bundled.{uR, uA, uM}
      (toKFlatDerivedTensorProduct D) K).mp hK
  have := ha
  have := hb
  have (n : ℤ) : Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj (P.X n)) :=
    (hP n).1
  have (n : ℤ) : Module.FinitePresentation A (P.X n) := (hP n).2
  let Ex := ModuleCat.extendScalars.{uA, uA, max uR uA uM} (algebraMap A B)
  let Q : CochainComplex (ModuleCat.{max uR uA uM} B) ℤ := (Ex.mapHomologicalComplex (.up ℤ)).obj P
  have : IsIso (α.app P) :=
    isIso_comparison_app_of_isPushout.{uR, uA, uM} (R := R) (S := S) L α hL P b
  apply (isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation_bundled.{uR, uA, uM}
    (toKFlatDerivedTensorProduct D') (L.obj K)).mpr
  refine ⟨Q, ⟨a, inferInstance⟩, ⟨b, inferInstance⟩, ?_,
    ⟨(asIso (α.app P)).symm ≪≫ L.mapIso eP⟩⟩
  intro n
  exact ⟨flat_extendScalars_of_isPushout (R := R) (S := S) (B := B) (P.X n),
    finitePresentation_extendScalars (algebraMap A B) (P.X n)⟩

/-- The derived extension of scalars along `S ⊗ A₀ → T ⊗ A₀` maps complexes that are perfect
relative to `S` to complexes that are perfect relative to `T`. -/
theorem isRelativelyPerfect_tensorProduct_map
    {R₀ S T : Type uR} [CommRing R₀] [CommRing S] [CommRing T]
    [Algebra R₀ S] [Algebra R₀ T] (f : S →ₐ[R₀] T)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀]
    [Module.Flat R₀ A₀] [Algebra.FinitePresentation R₀ A₀]
    (D : DerivedTensoringDatum.{uR, max uR uA uM} S)
    (D' : DerivedTensoringDatum.{uR, max uR uA uM} T)
    (K : DerivedCategory (ModuleCat.{max uR uA uM} (S ⊗[R₀] A₀)))
    (hK : IsRelativelyPerfect.{uR, max uR uA, uM}
      D.tensor D.comparison D.isLeftDerived K) :
    IsRelativelyPerfect.{uR, max uR uA, uM} D'.tensor D'.comparison D'.isLeftDerived
      ((totalDerivedExtensionScalars.{max uR uA, max uR uA, uM}
        (Algebra.TensorProduct.map f (AlgHom.id R₀ A₀)).toRingHom).functor.obj K) := by
  let A := S ⊗[R₀] A₀
  let B := T ⊗[R₀] A₀
  let g := (Algebra.TensorProduct.map f (AlgHom.id R₀ A₀)).toRingHom
  let : Algebra S T := f.toRingHom.toAlgebra
  let : IsScalarTower R₀ S T := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  let : Algebra A B := g.toAlgebra
  let : IsScalarTower S A B := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change f x ⊗ₜ[R₀] 1 = g (x ⊗ₜ[R₀] 1)
    simp [g]
  let : Algebra.IsPushout S T A B :=
    @Algebra.IsPushout.tensorProduct_tensorProduct R₀ A₀ S T
      _ _ _ _ _ _ _ _ _ g.toAlgebra inferInstance (by
        ext x
        change g (1 ⊗ₜ[R₀] x) = 1 ⊗ₜ[R₀] x
        simp [g])
  let L := totalDerivedExtensionScalars.{max uR uA, max uR uA, uM} g
  exact isRelativelyPerfect_derivedExtensionScalars_of_isPushout.{uR, max uR uA, uM}
    (R := S) (S := T) (A := A) (B := B) D D' L.functor L.comparison L.isLeftDerived K hK

end RelativePerfectionBaseChange

end PseudoCoherence
