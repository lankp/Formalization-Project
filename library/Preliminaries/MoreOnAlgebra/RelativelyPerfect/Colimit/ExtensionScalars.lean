/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Colimit/ExtensionScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.DerivedCategories.DerivedCategory.QuasiIsoFromDerivedIso
public import Preliminaries.MoreOnAlgebra.HomComplex.Linear
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Representative
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Triangulated
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsHomology
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
import Preliminaries.MoreOnAlgebra.RelativelyPerfect.FlatComplex
import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings

/-!
# Extension of scalars along the stages of a diagram of rings

For a diagram of `R₀`-algebras `R_i` with a cocone `R` and an `R₀`-algebra `A₀`, put `A_i = R_i ⊗
A₀` and `A = R ⊗ A₀`. The derived extension of scalars is functorial in the homomorphism of rings,
and so the morphisms between two extensions of scalars are a functor of the target ring.

## Main definitions

* `PseudoCoherence.stageAlgebra`, `PseudoCoherence.stageMap`, `PseudoCoherence.stageToLimitMap`: the
  rings `A_i` and the maps `A_i → A_j` and `A_i → A`
* `PseudoCoherence.derivedExtensionScalarsComp`: the derived extension of scalars along a
  composition
* `PseudoCoherence.derivedExtensionScalarsCongr`: that along equal homomorphisms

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
attribute [-instance] CochainComplex.DerivedTensor.instIsLeftAdjointModuleCatExtensionScalars

/-- The algebra `A_i = R_i ⊗ A₀`. It is an abbreviation, since it is a tensor product. -/
abbrev stageAlgebra {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] (F : I ⥤ CommAlgCat.{uR} R₀)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] (i : I) :=
  F.obj i ⊗[R₀] A₀

/-- The homomorphism `A_i → A_j` of an arrow `i ⟶ j`. -/
def stageMap {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] (F : I ⥤ CommAlgCat.{uR} R₀)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀]
    {i j : I} (f : i ⟶ j) : stageAlgebra F A₀ i →+* stageAlgebra F A₀ j :=
  (Algebra.TensorProduct.map (F.map f).hom (AlgHom.id R₀ A₀)).toRingHom

/-- The homomorphism `A₀ → A_i`. -/
def baseToStageMap {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] (F : I ⥤ CommAlgCat.{uR} R₀)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] (i : I) :
    A₀ →+* stageAlgebra F A₀ i :=
  Algebra.TensorProduct.includeRight.toRingHom

/-- The homomorphism `A_i → A`. -/
def stageToLimitMap {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] {F : I ⥤ CommAlgCat.{uR} R₀} (c : Cocone F)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] (i : I) :
    stageAlgebra F A₀ i →+* c.pt ⊗[R₀] A₀ :=
  (Algebra.TensorProduct.map (c.ι.app i).hom (AlgHom.id R₀ A₀)).toRingHom

/-- The homomorphism `A₀ → A`. -/
def baseToLimitMap {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] {F : I ⥤ CommAlgCat.{uR} R₀} (c : Cocone F)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] :
    A₀ →+* c.pt ⊗[R₀] A₀ :=
  Algebra.TensorProduct.includeRight.toRingHom

/-- The extension of scalars of complexes along `g ∘ f`, with values in the derived category, is
that along `f` and then along `g`. -/
def extensionOfScalarsComplexComp
    {A B C : Type uR} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    extensionOfScalarsComplex.{uR, uR, uM} (g.comp f) ≅
      (ModuleCat.extendScalars.{uR, uR, max uM uR} f).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
        extensionOfScalarsComplex.{uR, uR, uM} g :=
  Functor.isoWhiskerRight
    (NatIso.mapHomologicalComplex
      (ModuleCat.extendScalarsComp.{uR, uM} f g) (ComplexShape.up ℤ))
    DerivedCategory.Q

/-- The derived extensions of scalars along equal homomorphisms are isomorphic. -/
def derivedExtensionScalarsCongr
    {A B : Type uR} [CommRing A] [CommRing B] {f g : A →+* B} (h : f = g) :
    (totalDerivedExtensionScalars.{uR, uR, uM} f).functor ≅
      (totalDerivedExtensionScalars.{uR, uR, uM} g).functor :=
  eqToIso (congrArg (fun q ↦ (totalDerivedExtensionScalars.{uR, uR, uM} q).functor) h)

/-- A complex over `A` is perfect relative to `R` if and only if it is represented by a bounded
complex of finitely presented `A`-modules that are flat over `R`. -/
private theorem isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation_bundled.{u, v, w}
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] [Algebra.FinitePresentation R A]
    (D : KFlatDerivedTensoringDatum.{u, max v w} R)
    (K : DerivedCategory (ModuleCat.{max u v w} A)) :
    IsRelativelyPerfect D.tensor D.comparison D.isLeftDerived K ↔
      ∃ P : CochainComplex (ModuleCat.{max u v w} A) ℤ,
        (∃ a : ℤ, P.IsStrictlyGE a) ∧
        (∃ b : ℤ, P.IsStrictlyLE b) ∧
        (∀ i : ℤ,
          Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj (P.X i)) ∧
            Module.FinitePresentation A (P.X i)) ∧
        Nonempty (DerivedCategory.Q.obj P ≅ K) := by
  rw [isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation.{u, v, w}
    D.tensor D.comparison D.isLeftDerived K]
  constructor
  · rintro ⟨P, a, b, hGE, hLE, hflat, hfp, ⟨e⟩⟩
    exact ⟨P, ⟨a, hGE⟩, ⟨b, hLE⟩, fun i ↦ ⟨hflat i, hfp i⟩, ⟨e.symm⟩⟩
  · rintro ⟨P, ⟨a, hGE⟩, ⟨b, hLE⟩, h, ⟨e⟩⟩
    exact ⟨P, a, b, hGE, hLE, fun i ↦ (h i).1, fun i ↦ (h i).2, ⟨e.symm⟩⟩

/-- The extension of scalars of complexes along the identity is the identity. -/
private def extensionScalarsComplexId.{u, v} (R : Type u) [CommRing R] :
    extensionOfScalarsComplexGeneral.{u, v, u} (RingHom.id R) ≅
      DerivedCategory.Q (C := ModuleCat.{max u v} R) := by
  let e := NatIso.mapHomologicalComplex
    (ModuleCat.extendScalarsId.{u, max u v} R) (ComplexShape.up ℤ)
  exact Functor.isoWhiskerRight e DerivedCategory.Q

/-- The derived extension of scalars along the identity is the identity. -/
private def derivedExtensionScalarsId.{u, v} (R : Type u) [CommRing R] :
    𝟭 (DerivedCategory (ModuleCat.{max u v} R)) ≅
      (totalDerivedExtensionScalars.{u, u, v} (RingHom.id R)).functor := by
  let D := totalDerivedExtensionScalars.{u, u, v} (RingHom.id R)
  let e : DerivedCategory.Q ⋙ 𝟭 (DerivedCategory (ModuleCat.{max u v} R)) ≅
      extensionOfScalarsComplexGeneral.{u, v, u} (RingHom.id R) :=
    (Functor.rightUnitor _ ) ≪≫ (extensionScalarsComplexId.{u, v} R).symm
  have := Functor.isLeftDerivedFunctor_of_inverts
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (.up ℤ)) _ e
  change 𝟭 _ ≅ D.functor
  letI : D.functor.IsLeftDerivedFunctor D.comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (.up ℤ)) := D.isLeftDerived
  exact Functor.leftDerivedUnique D.functor (𝟭 _) e.hom D.comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (.up ℤ))

section KFlatComparison

universe u v

open MonoidalCategory HomologicalComplex

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive

/-- The commutativity of the tensor product, as an isomorphism of functors. -/
private def tensorLeftIsoTensorModuleRight {R : Type u} [CommRing R] (N : ModuleCat.{max u v} R) :
    tensorLeft N ≅ tensorModuleRight N :=
  NatIso.ofComponents (fun M => (TensorProduct.comm R N M).toModuleIso) (by
    intro X Y f
    ext : 1
    apply TensorProduct.ext'
    intro x y
    rfl)

/-- Tensoring with a module preserves quasi-isomorphisms of K-flat complexes. -/
private lemma quasiIso_tensorModuleRight_map {R : Type u} [CommRing R] (N : ModuleCat.{max u v} R)
    {C D : CochainComplex (ModuleCat.{max u v} R) ℤ} (s : C ⟶ D) [QuasiIso s]
    (hC : C.KFlat) (hD : D.KFlat) :
    QuasiIso (((tensorModuleRight N).mapHomologicalComplex (.up ℤ)).map s) := by
  have ht := CochainComplex.DerivedTensor.quasiIso_tleftCochain_map s hC hD
    ((CochainComplex.singleFunctor _ 0).obj N)
  let e' : CochainComplex.tleftCochain ((CochainComplex.singleFunctor _ 0).obj N) ≅
      (tensorModuleRight N).mapHomologicalComplex (.up ℤ) :=
    (CochainComplex.DerivedTensor.KFlatDerived.tensorLeftMapComplexIso.{v, u} N).symm ≪≫
      NatIso.mapHomologicalComplex (tensorLeftIsoTensorModuleRight.{u, v} N) (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e'.app C) (e'.app D) (e'.hom.naturality s).symm)).1 ht

/-- A left derived functor of the tensor product with a module is computed on K-flat complexes by
the tensor product itself. -/
private theorem isIso_derivedComparison_app_of_kFlat {R : Type u} [CommRing R]
    (N : ModuleCat.{max u v} R)
    (L : DerivedCategory (ModuleCat.{max u v} R) ⥤ DerivedCategory (ModuleCat.{max u v} R))
    (α : DerivedCategory.Q ⋙ L ⟶ tensorRightComplexToDerived N)
    [L.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ))]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (hP : P.KFlat) :
    IsIso (α.app P) := by
  let T := tensorModuleRight N
  let Uh := T.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  let e : HomotopyCategory.quotient _ _ ⋙ Uh ≅
      tensorRightComplexToDerived N :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (T.mapHomotopyCategoryFactors (.up ℤ)) DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (T.mapHomologicalComplex (.up ℤ)) (DerivedCategory.quotientCompQhIso _)
  refine CochainComplex.DerivedTensor.KFlatDerived.isIso_app_of_kFlat.{v, u} _ Uh e ?_ _ α P hP
  intro X Y s hs hX hY
  have : QuasiIso s.out := (HomotopyCategory.quotient_map_mem_quasiIso_iff s.out).1 (by
    rw [HomotopyCategory.quotient_map_out s]
    exact hs)
  have := quasiIso_tensorModuleRight_map.{u, v} N s.out hX hY
  have : IsIso ((tensorRightComplexToDerived N).map s.out) := by
    dsimp
    infer_instance
  have : IsIso ((HomotopyCategory.quotient _ _ ⋙ Uh).map s.out) := by
    rw [← NatIso.naturality_2 e s.out]
    dsimp
    infer_instance
  rw [Functor.comp_map, HomotopyCategory.quotient_map_out] at this
  exact this

/-- A datum of derived tensor products, with its values on K-flat complexes. -/
private def toKFlatDerivedTensorProduct {R : Type u} [CommRing R]
    (D : DerivedTensoringDatum.{u, max u v} R) :
    KFlatDerivedTensoringDatum.{u, v} R where
  __ := D
  comparison_isIso_of_kFlat N P hP := by
    let := D.isLeftDerived N
    exact isIso_derivedComparison_app_of_kFlat.{u, v} N _ (D.comparison N) P hP

end KFlatComparison

/-- The derived extension of scalars of a bounded above complex of flat modules is its extension of
scalars, since the complex is K-flat (Stacks 064K). -/
private theorem isIso_comparison_app_of_isStrictlyLE_flat.{u, v, w}
    {R : Type u} {A : Type w} [CommRing R] [CommRing A] {f : R →+* A}
    (D : TotalDerivedExtensionScalars.{u, v, w} f)
    (P : CochainComplex (ModuleCat.{max v u w} R) ℤ) (d : ℤ) [P.IsStrictlyLE d]
    [∀ n : ℤ, Module.Flat R (P.X n)] :
    IsIso (D.comparison.app P) :=
  D.comparison_isIso_of_kFlat P (CochainComplex.KFlat.kFlat_of_flat.{u, max v w} P d)

section DerivedComposition

universe u v

/-- The comparison of the derived extension of scalars along `f` and then along `g` with the
extension of scalars of complexes along `g ∘ f`. -/
def derivedExtensionScalarsCompComparison {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (f : A →+* B) (g : B →+* C) :
    DerivedCategory.Q ⋙ ((totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
        (totalDerivedExtensionScalars.{u, u, v} g).functor) ⟶
      extensionOfScalarsComplexGeneral.{u, v, u} (g.comp f) :=
  Functor.whiskerRight (totalDerivedExtensionScalars.{u, u, v} f).comparison
      (totalDerivedExtensionScalars.{u, u, v} g).functor ≫
    Functor.whiskerLeft ((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex
        (ComplexShape.up ℤ))
      (totalDerivedExtensionScalars.{u, u, v} g).comparison ≫
    (extensionOfScalarsComplexComp.{u, v} f g).inv

/-- The morphism from the derived extension of scalars along `f` and then along `g` to that along `g
∘ f`, from the universal property of the latter. -/
def derivedExtensionScalarsCompHom {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (f : A →+* B) (g : B →+* C) :
    (totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
        (totalDerivedExtensionScalars.{u, u, v} g).functor ⟶
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor :=
  (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor.leftDerivedLift
    (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (ComplexShape.up ℤ)) _
    (derivedExtensionScalarsCompComparison.{u, v} f g)

/-- The defining property of `derivedExtensionScalarsCompHom`. -/
theorem derivedExtensionScalarsCompHom_fac {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (f : A →+* B) (g : B →+* C)
    (P : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    (derivedExtensionScalarsCompHom.{u, v} f g).app (DerivedCategory.Q.obj P) ≫
        (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P =
      (derivedExtensionScalarsCompComparison.{u, v} f g).app P :=
  (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor.leftDerived_fac_app
    (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (ComplexShape.up ℤ)) _
    (derivedExtensionScalarsCompComparison.{u, v} f g) P

/-- `derivedExtensionScalarsCompHom` is an isomorphism: every object has a K-flat representative,
and on K-flat complexes all three comparisons are isomorphisms. -/
theorem isIso_derivedExtensionScalarsCompHom_app {A B C : Type u} [CommRing A]
    [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (X : DerivedCategory (ModuleCat.{max u v} A)) :
    IsIso ((derivedExtensionScalarsCompHom.{u, v} f g).app X) := by
  let Df := totalDerivedExtensionScalars.{u, u, v} f
  let Dg := totalDerivedExtensionScalars.{u, u, v} g
  let D := totalDerivedExtensionScalars.{u, u, v} (g.comp f)
  have hα (P : CochainComplex (ModuleCat.{max u v} A) ℤ) (hP : P.KFlat) :
      IsIso ((derivedExtensionScalarsCompHom.{u, v} f g).app (DerivedCategory.Q.obj P)) := by
    have hD := D.comparison_isIso_of_kFlat P hP
    have hfP := Df.comparison_isIso_of_kFlat P hP
    have hgP := Dg.comparison_isIso_of_kFlat
      (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P)
      (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u, u, v} f P hP)
    have hc : IsIso ((derivedExtensionScalarsCompComparison.{u, v} f g).app P) := by
      change IsIso (Dg.functor.map (Df.comparison.app P) ≫ Dg.comparison.app _ ≫
        (extensionOfScalarsComplexComp.{u, v} f g).inv.app P)
      have h₁ : IsIso (Dg.functor.map (Df.comparison.app P)) := inferInstance
      have h₂ : IsIso ((extensionOfScalarsComplexComp.{u, v} f g).inv.app P) := inferInstance
      exact IsIso.comp_isIso' h₁ (IsIso.comp_isIso' hgP h₂)
    rw [← derivedExtensionScalarsCompHom_fac] at hc
    exact IsIso.of_isIso_comp_right _ (D.comparison.app P)
  obtain ⟨P, p, hP, _, hp, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, v} (DerivedCategory.Q.objPreimage X)
  have := hα P hP
  let e : DerivedCategory.Q.obj P ≅ X :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X
  have hn := (derivedExtensionScalarsCompHom.{u, v} f g).naturality e.hom
  have hIso : IsIso ((derivedExtensionScalarsCompHom.{u, v} f g).app
      (DerivedCategory.Q.obj P) ≫ D.functor.map e.hom) := inferInstance
  rw [← hn] at hIso
  exact (isIso_comp_left_iff _ _).mp hIso

/-- The derived extension of scalars along `f` and then along `g` is that along `g ∘ f`. -/
def derivedExtensionScalarsComp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    (totalDerivedExtensionScalars.{u, u, v} f).functor ⋙
        (totalDerivedExtensionScalars.{u, u, v} g).functor ≅
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor :=
  have := isIso_derivedExtensionScalarsCompHom_app.{u, v} f g
  have := NatIso.isIso_of_isIso_app (derivedExtensionScalarsCompHom.{u, v} f g)
  asIso (derivedExtensionScalarsCompHom.{u, v} f g)

/-- The morphism of `derivedExtensionScalarsComp` is `derivedExtensionScalarsCompHom`. -/
theorem derivedExtensionScalarsComp_hom {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (f : A →+* B) (g : B →+* C) :
    (derivedExtensionScalarsComp.{u, v} f g).hom =
      derivedExtensionScalarsCompHom.{u, v} f g :=
  rfl

/-- `derivedExtensionScalarsComp` is compatible with the comparisons with the extension of scalars
of complexes. -/
@[reassoc]
theorem derivedExtensionScalarsComp_fac {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (P : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    (derivedExtensionScalarsComp.{u, v} f g).hom.app (DerivedCategory.Q.obj P) ≫
        (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P =
      (totalDerivedExtensionScalars.{u, u, v} g).functor.map
          ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P) ≫
        (totalDerivedExtensionScalars.{u, u, v} g).comparison.app
            (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj P) ≫
          (extensionOfScalarsComplexComp.{u, v} f g).inv.app P :=
  derivedExtensionScalarsCompHom_fac.{u, v} f g P

/-- `derivedExtensionScalarsComp` is natural. -/
@[reassoc]
theorem derivedExtensionScalarsComp_naturality {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] (f : A →+* B) (g : B →+* C) {K L : DerivedCategory (ModuleCat.{max u v} A)}
    (φ : K ⟶ L) :
    (totalDerivedExtensionScalars.{u, u, v} g).functor.map
          ((totalDerivedExtensionScalars.{u, u, v} f).functor.map φ) ≫
        (derivedExtensionScalarsComp.{u, v} f g).hom.app L =
      (derivedExtensionScalarsComp.{u, v} f g).hom.app K ≫
        (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor.map φ :=
  (derivedExtensionScalarsComp.{u, v} f g).hom.naturality φ

end DerivedComposition

/-- `derivedExtensionScalarsId` is compatible with the comparison with complexes. -/
@[reassoc]
private theorem derivedExtensionScalarsId_comparison.{u, v} (R : Type u) [CommRing R]
    (P : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    (derivedExtensionScalarsId.{u, v} R).hom.app (DerivedCategory.Q.obj P) ≫
      (totalDerivedExtensionScalars.{u, u, v} (RingHom.id R)).comparison.app P =
        (extensionScalarsComplexId.{u, v} R).inv.app P := by
  simp [derivedExtensionScalarsId, Functor.leftDerivedUnique,
    Functor.leftDerivedNatIso, Functor.leftDerivedNatTrans]

section ScalarExtensionCoherence

universe u v

/-- The isomorphisms of modules for a composition are associative. -/
private lemma extendScalarsComp_inv_app
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* C) (h : C →+* D) (M : ModuleCat.{max u v} A) :
    (ModuleCat.extendScalars.{u, u, max u v} h).map
        ((ModuleCat.extendScalarsComp.{u, max u v} f g).inv.app M) ≫
      (ModuleCat.extendScalarsComp.{u, max u v} (g.comp f) h).inv.app M =
    (ModuleCat.extendScalarsComp.{u, max u v} g h).inv.app
        ((ModuleCat.extendScalars.{u, u, max u v} f).obj M) ≫
      (ModuleCat.extendScalarsComp.{u, max u v} f (h.comp g)).inv.app M := by
  let e₁ := ModuleCat.extendScalarsComp.{u, max u v} (g.comp f) h ≪≫
    Functor.isoWhiskerRight (ModuleCat.extendScalarsComp.{u, max u v} f g)
      (ModuleCat.extendScalars.{u, u, max u v} h)
  let e₂ := ModuleCat.extendScalarsComp.{u, max u v} f (h.comp g) ≪≫
    Functor.isoWhiskerLeft (ModuleCat.extendScalars.{u, u, max u v} f)
      (ModuleCat.extendScalarsComp.{u, max u v} g h) ≪≫
    (Functor.associator _ _ _).symm
  have he : e₁ = e₂ := Iso.ext (ModuleCat.extendScalars_assoc.{u, max u v} f g h)
  simpa [e₁, e₂] using congrArg (fun e ↦ e.inv.app M) he

/-- The isomorphism of modules for a composition with the identity is that for the identity. -/
private lemma extendScalarsComp_id_hom_app {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (M : ModuleCat.{max u v} A) :
    (ModuleCat.extendScalarsComp.{u, max u v} f (RingHom.id B)).hom.app M =
      (ModuleCat.extendScalarsId.{u, max u v} B).inv.app ((ModuleCat.extendScalars.{u, u, max u v}
        f).obj M) := by
  ext m
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul f (RingHom.id B) M m

/-- The isomorphisms of complexes satisfy the right unit law. -/
private lemma extensionScalarsComplexComp_id {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (P : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    (extensionScalarsComplexId.{u, v} B).inv.app
        (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj P) ≫
      (extensionOfScalarsComplexComp.{u, v} f (RingHom.id B)).inv.app P = 𝟙 _ := by
  have he : (extensionScalarsComplexId.{u, v} B).inv.app
        (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj P) =
      (extensionOfScalarsComplexComp.{u, v} f (RingHom.id B)).hom.app P := by
    change DerivedCategory.Q.map _ = DerivedCategory.Q.map _
    congr 1
    ext i : 1
    exact (extendScalarsComp_id_hom_app.{u, v} f (P.X i)).symm
  rw [he]
  exact (extensionOfScalarsComplexComp.{u, v} f (RingHom.id B)).hom_inv_id_app P

/-- The isomorphisms for a composition are associative on complexes, after the comparison along
the last homomorphism. -/
private theorem extensionOfScalarsComplexComp_assoc
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* C) (h : C →+* D) (P : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    (totalDerivedExtensionScalars.{u, u, v} h).functor.map
          ((extensionOfScalarsComplexComp.{u, v} f g).inv.app P) ≫
        (totalDerivedExtensionScalars.{u, u, v} h).comparison.app
            (((ModuleCat.extendScalars.{u, u, max u v} (g.comp f)).mapHomologicalComplex
              (.up ℤ)).obj P) ≫
          (extensionOfScalarsComplexComp.{u, v} (g.comp f) h).inv.app P =
      (totalDerivedExtensionScalars.{u, u, v} h).comparison.app _ ≫
        (extensionOfScalarsComplexComp.{u, v} g h).inv.app
            (((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj P) ≫
          (extensionOfScalarsComplexComp.{u, v} f (h.comp g)).inv.app P := by
  refine ((totalDerivedExtensionScalars.{u, u, v} h).comparison.naturality_assoc
    ((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp.{u, max u v} f g)
      (.up ℤ)).inv.app P) _).trans (congrArg (_ ≫ ·) ?_)
  change DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ =
    DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext i : 1
  exact extendScalarsComp_inv_app.{u, v} f g h (P.X i)

/-- A functor takes a composition of three morphisms to that of their images. -/
private theorem map_comp_comp_comp {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E)
    {X Y Z W : D} (a : X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) {V : E} (d : F.obj W ⟶ V) :
    F.map (a ≫ b ≫ c) ≫ d = F.map a ≫ F.map b ≫ F.map c ≫ d := by
  simp only [Functor.map_comp, Category.assoc]

/-- `derivedExtensionScalarsComp` is associative. -/
private theorem derivedExtensionScalarsComp_assoc
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* C) (h : C →+* D)
    (X : DerivedCategory (ModuleCat.{max u v} A)) :
    (totalDerivedExtensionScalars.{u, u, v} h).functor.map
      ((derivedExtensionScalarsComp.{u, v} f g).hom.app X) ≫
      (derivedExtensionScalarsComp.{u, v} (g.comp f) h).hom.app X =
      (derivedExtensionScalarsComp.{u, v} g h).hom.app
        ((totalDerivedExtensionScalars.{u, u, v} f).functor.obj X) ≫
        (derivedExtensionScalarsComp.{u, v} f (h.comp g)).hom.app X := by
  let α :=
    Functor.whiskerRight (derivedExtensionScalarsComp.{u, v} f g).hom
      (totalDerivedExtensionScalars.{u, u, v} h).functor ≫
      (derivedExtensionScalarsComp.{u, v} (g.comp f) h).hom
  let β :=
    (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (totalDerivedExtensionScalars.{u, u, v} f).functor
        (derivedExtensionScalarsComp.{u, v} g h).hom ≫
        (derivedExtensionScalarsComp.{u, v} f (h.comp g)).hom
  have heq : α = β := by
    apply Functor.leftDerived_ext _
      (totalDerivedExtensionScalars.{u, u, v} (h.comp (g.comp f))).comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (.up ℤ)) _ α β
    ext P
    dsimp [α, β]
    simp only [Category.id_comp, Category.assoc]
    refine ((congrArg (_ ≫ ·) (derivedExtensionScalarsComp_fac (g.comp f) h P)).trans ?_).trans
      (congrArg (_ ≫ ·) (derivedExtensionScalarsComp_fac f (h.comp g) P)).symm
    refine ((totalDerivedExtensionScalars.{u, u, v} h).functor.map_comp_assoc _ _ _).symm.trans ?_
    rw [derivedExtensionScalarsComp_fac f g P]
    refine (map_comp_comp_comp _ _ _ _ _).trans ?_
    refine .trans ?_ (derivedExtensionScalarsComp_naturality_assoc g h
      ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P) _)
    refine .trans ?_ (congrArg (_ ≫ ·)
      ((derivedExtensionScalarsComp_fac_assoc g h _ _).trans (Category.assoc _ _ _))).symm
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      ((extensionOfScalarsComplexComp_assoc f g h P).trans (Category.assoc _ _ _).symm))
  simpa [α, β] using NatTrans.congr_app heq X

/-- `derivedExtensionScalarsComp` satisfies the right unit law. -/
private theorem derivedExtensionScalarsComp_id
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (X : DerivedCategory (ModuleCat.{max u v} A)) :
    (derivedExtensionScalarsId.{u, v} B).hom.app
        ((totalDerivedExtensionScalars.{u, u, v} f).functor.obj X) ≫
      (derivedExtensionScalarsComp.{u, v} f (RingHom.id B)).hom.app X = 𝟙 _ := by
  let α : (totalDerivedExtensionScalars.{u, u, v} f).functor ⟶
      (totalDerivedExtensionScalars.{u, u, v} f).functor :=
    Functor.whiskerLeft _ (derivedExtensionScalarsId.{u, v} B).hom ≫
      (derivedExtensionScalarsComp.{u, v} f (RingHom.id B)).hom
  have heq : α = 𝟙 _ := by
    apply Functor.leftDerived_ext _ (totalDerivedExtensionScalars.{u, u, v} f).comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max u v} A) (.up ℤ)) _ α (𝟙 _)
    ext P
    dsimp [α]
    simp only [Category.id_comp, Category.assoc]
    refine (congrArg (_ ≫ ·) (derivedExtensionScalarsComp_fac f (RingHom.id B) P)).trans ?_
    refine ((derivedExtensionScalarsId.{u, v} B).hom.naturality_assoc
      ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P) _).symm.trans ?_
    refine (congrArg (_ ≫ ·) (derivedExtensionScalarsId_comparison_assoc.{u, v} B _ _)).trans ?_
    exact (congrArg (_ ≫ ·) (extensionScalarsComplexComp_id f P)).trans (Category.comp_id _)
  exact NatTrans.congr_app heq X

/-- The extension of scalars along `g` of a morphism between extensions of scalars along `f`. -/
private def derivedHomBaseChange
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    {K L : DerivedCategory (ModuleCat.{max u v} A)}
    (φ : (totalDerivedExtensionScalars.{u, u, v} f).functor.obj K ⟶
      (totalDerivedExtensionScalars.{u, u, v} f).functor.obj L) :
    (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor.obj K ⟶
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).functor.obj L :=
  Iso.homCongr ((derivedExtensionScalarsComp.{u, v} f g).app K)
    ((derivedExtensionScalarsComp.{u, v} f g).app L)
    ((totalDerivedExtensionScalars.{u, u, v} g).functor.map φ)

/-- The image of `a ≫ q ≫ b⁻¹` under a functor, conjugated by `uP` and `uF`, in terms of comparison
morphisms `cP`, `cF`, `a'` and `b'` that are compatible with `a`, `b` and `q`. -/
private lemma inv_comp_map_comp_hom {D E : Type*} [Category* D] [Category* E] (G : D ⥤ E)
    {K L X Y : D} {K' L' X' Y' X'' Y'' : E} (uP : G.obj K ≅ K') (uF : G.obj L ≅ L')
    {a : K ⟶ X} {q : X ⟶ Y} {b : L ⟶ Y} {bi : Y ⟶ L} {a' : G.obj X ⟶ X'} {b' : G.obj Y ⟶ Y'}
    {q' : X' ⟶ Y'} {iP : X' ≅ X''} {iF : Y' ≅ Y''} {cP : K' ⟶ X''} {cF : L' ⟶ Y''}
    {ci : Y'' ⟶ L'} (hb : bi ≫ b = 𝟙 Y) (hc' : cF ≫ ci = 𝟙 L')
    (hP : uP.hom ≫ cP = G.map a ≫ a' ≫ iP.hom) (hF : uF.hom ≫ cF = G.map b ≫ b' ≫ iF.hom)
    (hq : G.map q ≫ b' = a' ≫ q') :
    uP.inv ≫ G.map (a ≫ q ≫ bi) ≫ uF.hom = cP ≫ iP.inv ≫ q' ≫ iF.hom ≫ ci := by
  have hu : uF.hom = G.map b ≫ b' ≫ iF.hom ≫ ci := by
    rw [← Category.comp_id uF.hom, ← hc', reassoc_of% hF]
  rw [Iso.inv_comp_eq, reassoc_of% hP, Iso.hom_inv_id_assoc, hu, ← G.map_comp_assoc,
    Category.assoc, Category.assoc, hb, Category.comp_id, G.map_comp, Category.assoc,
    reassoc_of% hq]

/-- The extension of scalars of a morphism that is represented by a morphism of complexes. -/
private lemma derivedHomBaseChange_ofHom
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    (P F : CochainComplex (ModuleCat.{max u v} A) ℤ)
    (ψ : ((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj P ⟶
      ((ModuleCat.extendScalars.{u, u, max u v} f).mapHomologicalComplex (.up ℤ)).obj F)
    [IsIso ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app F)]
    [IsIso ((totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app F)] :
    derivedHomBaseChange f g
      ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app P ≫
        DerivedCategory.Q.map ψ ≫
        (inv ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app F) :)) =
      (totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app P ≫
        (extensionOfScalarsComplexComp.{u, v} f g).hom.app P ≫
        DerivedCategory.Q.map
          (((ModuleCat.extendScalars.{u, u, max u v} g).mapHomologicalComplex (.up ℤ)).map ψ) ≫
        (extensionOfScalarsComplexComp.{u, v} f g).inv.app F ≫
        (inv ((totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app F) :) := by
  exact inv_comp_map_comp_hom (totalDerivedExtensionScalars.{u, u, v} g).functor
    ((derivedExtensionScalarsComp.{u, v} f g).app (DerivedCategory.Q.obj P))
    ((derivedExtensionScalarsComp.{u, v} f g).app (DerivedCategory.Q.obj F))
    (iP := (extensionOfScalarsComplexComp.{u, v} f g).symm.app P)
    (iF := (extensionOfScalarsComplexComp.{u, v} f g).symm.app F)
    (IsIso.inv_hom_id ((totalDerivedExtensionScalars.{u, u, v} f).comparison.app F))
    (IsIso.hom_inv_id ((totalDerivedExtensionScalars.{u, u, v} (g.comp f)).comparison.app F))
    (derivedExtensionScalarsComp_fac f g P) (derivedExtensionScalarsComp_fac f g F)
    ((totalDerivedExtensionScalars.{u, u, v} g).comparison.naturality ψ)

/-- The extension of scalars of morphisms along `g` and then along `h` is that along `h ∘ g`. -/
private theorem derivedHomBaseChange_comp
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* C) (h : C →+* D)
    {K L : DerivedCategory (ModuleCat.{max u v} A)}
    (φ : (totalDerivedExtensionScalars.{u, u, v} f).functor.obj K ⟶
      (totalDerivedExtensionScalars.{u, u, v} f).functor.obj L) :
    derivedHomBaseChange (g.comp f) h (derivedHomBaseChange f g φ) =
      derivedHomBaseChange f (h.comp g) φ := by
  have hi (X : DerivedCategory (ModuleCat.{max u v} A)) :
      (derivedExtensionScalarsComp.{u, v} (g.comp f) h).inv.app X ≫
        (totalDerivedExtensionScalars.{u, u, v} h).functor.map
          ((derivedExtensionScalarsComp.{u, v} f g).inv.app X) =
      (derivedExtensionScalarsComp.{u, v} f (h.comp g)).inv.app X ≫
        (derivedExtensionScalarsComp.{u, v} g h).inv.app
          ((totalDerivedExtensionScalars.{u, u, v} f).functor.obj X) := by
    apply (cancel_epi ((derivedExtensionScalarsComp.{u, v} f (h.comp g)).hom.app X)).mp
    apply (cancel_mono
      ((totalDerivedExtensionScalars.{u, u, v} h).functor.map
        ((derivedExtensionScalarsComp.{u, v} f g).hom.app X) ≫
          (derivedExtensionScalarsComp.{u, v} (g.comp f) h).hom.app X)).mp
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app,
      ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    rw [derivedExtensionScalarsComp_assoc f g h X]
    simp only [Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
    exact Category.comp_id _
  dsimp [derivedHomBaseChange, Iso.homCongr]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc, hi K]
  simp only [Category.assoc]
  rw [derivedExtensionScalarsComp_assoc f g h L]
  rw [derivedExtensionScalarsComp_naturality_assoc g h φ]
  simp

/-- The extension of scalars of morphisms along the identity is the identity. -/
private theorem derivedHomBaseChange_id
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {K L : DerivedCategory (ModuleCat.{max u v} A)}
    (φ : (totalDerivedExtensionScalars.{u, u, v} f).functor.obj K ⟶
      (totalDerivedExtensionScalars.{u, u, v} f).functor.obj L) :
    derivedHomBaseChange f (RingHom.id B) φ = φ := by
  have he (X : DerivedCategory (ModuleCat.{max u v} A)) :
      (derivedExtensionScalarsComp.{u, v} f (RingHom.id B)).inv.app X =
        (derivedExtensionScalarsId.{u, v} B).hom.app
          ((totalDerivedExtensionScalars.{u, u, v} f).functor.obj X) := by
    apply (cancel_mono ((derivedExtensionScalarsComp.{u, v} f (RingHom.id B)).hom.app X)).mp
    exact (Iso.inv_hom_id_app _ X).trans (derivedExtensionScalarsComp_id f X).symm
  dsimp [derivedHomBaseChange, Iso.homCongr]
  rw [he K, ← (derivedExtensionScalarsId.{u, v} B).hom.naturality_assoc φ]
  rw [derivedExtensionScalarsComp_id f L]
  exact Category.comp_id φ

/-- `derivedHomBaseChange` for a homomorphism `f'` that is equal to `g ∘ f`. -/
private def derivedHomBaseChangeAlong
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (f' : A →+* C) (h : g.comp f = f')
    {K L : DerivedCategory (ModuleCat.{max u v} A)}
    (φ : (totalDerivedExtensionScalars.{u, u, v} f).functor.obj K ⟶
      (totalDerivedExtensionScalars.{u, u, v} f).functor.obj L) :
    (totalDerivedExtensionScalars.{u, u, v} f').functor.obj K ⟶
      (totalDerivedExtensionScalars.{u, u, v} f').functor.obj L :=
  let e := derivedExtensionScalarsComp.{u, v} f g ≪≫ derivedExtensionScalarsCongr.{u, v} h
  Iso.homCongr (e.app K) (e.app L)
    ((totalDerivedExtensionScalars.{u, u, v} g).functor.map φ)

/-- `derivedHomBaseChangeAlong` for `g ∘ f` itself. -/
private theorem derivedHomBaseChangeAlong_rfl
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C)
    {K L : DerivedCategory (ModuleCat.{max u v} A)}
    (φ : (totalDerivedExtensionScalars.{u, u, v} f).functor.obj K ⟶
      (totalDerivedExtensionScalars.{u, u, v} f).functor.obj L) :
    derivedHomBaseChangeAlong f g (g.comp f) rfl φ =
      derivedHomBaseChange f g φ := by
  simp [derivedHomBaseChangeAlong, derivedHomBaseChange, Iso.homCongr,
    derivedExtensionScalarsCongr]

/-- `derivedHomBaseChangeAlong` along two triangles is that along the outer triangle. -/
private theorem derivedHomBaseChangeAlong_comp
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : B →+* C) (h : C →+* D)
    (f' : A →+* C) (f'' : A →+* D) (hf : g.comp f = f') (hg : h.comp f' = f'')
    {K L : DerivedCategory (ModuleCat.{max u v} A)}
    (φ : (totalDerivedExtensionScalars.{u, u, v} f).functor.obj K ⟶
      (totalDerivedExtensionScalars.{u, u, v} f).functor.obj L) :
    derivedHomBaseChangeAlong f' h f'' hg
        (derivedHomBaseChangeAlong f g f' hf φ) =
      derivedHomBaseChangeAlong f (h.comp g) f''
        (by rw [RingHom.comp_assoc, hf, hg]) φ := by
  subst f'
  subst f''
  rw [derivedHomBaseChangeAlong_rfl, derivedHomBaseChangeAlong_rfl]
  exact (derivedHomBaseChange_comp f g h φ).trans
    (derivedHomBaseChangeAlong_rfl f (h.comp g) φ).symm

/-- `derivedHomBaseChangeAlong` along the identity is the identity. -/
private theorem derivedHomBaseChangeAlong_id
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    {K L : DerivedCategory (ModuleCat.{max u v} A)}
    (φ : (totalDerivedExtensionScalars.{u, u, v} f).functor.obj K ⟶
      (totalDerivedExtensionScalars.{u, u, v} f).functor.obj L) :
    derivedHomBaseChangeAlong f (RingHom.id B) f (RingHom.id_comp f) φ = φ :=
  (derivedHomBaseChangeAlong_rfl f _ φ).trans (derivedHomBaseChange_id f φ)

/-- The morphisms between the extensions of scalars of `K` and `L`, as a functor of the target ring.
-/
private def derivedHomFunctor {A : Type u} [CommRing A]
    (K L : DerivedCategory (ModuleCat.{max u v} A)) :
    Under (CommRingCat.of A) ⥤ Type (max u v + 1) where
  obj B := (totalDerivedExtensionScalars.{u, u, v} B.hom.hom).functor.obj K ⟶
    (totalDerivedExtensionScalars.{u, u, v} B.hom.hom).functor.obj L
  map {B C} g := ↾(derivedHomBaseChangeAlong B.hom.hom g.right.hom C.hom.hom
    (congrArg CommRingCat.Hom.hom (Under.w g)))
  map_id B := by
    ext φ
    exact derivedHomBaseChangeAlong_id B.hom.hom φ
  map_comp {B C D} g h := by
    ext φ
    exact (derivedHomBaseChangeAlong_comp B.hom.hom g.right.hom h.right.hom
      C.hom.hom D.hom.hom (congrArg CommRingCat.Hom.hom (Under.w g))
      (congrArg CommRingCat.Hom.hom (Under.w h)) φ).symm

end ScalarExtensionCoherence

/-- The rings `A_i` as a diagram of rings under `A₀`. -/
private def stageUnderFunctor {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] (F : I ⥤ CommAlgCat.{uR} R₀)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] :
    I ⥤ Under (CommRingCat.of (ULift.{uR} A₀)) where
  obj i := Under.mk (CommRingCat.ofHom
    ((baseToStageMap F A₀ i).comp ULift.ringEquiv.toRingHom))
  map {i j} f := Under.homMk (CommRingCat.ofHom (stageMap F A₀ f)) (by
    apply CommRingCat.hom_ext
    ext a
    simp [stageMap, baseToStageMap, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul])
  map_id i := by
    apply Under.UnderMorphism.ext
    apply CommRingCat.hom_ext
    ext
    simp [stageMap]
  map_comp f g := by
    apply Under.UnderMorphism.ext
    apply CommRingCat.hom_ext
    change stageMap F A₀ (f ≫ g) = (stageMap F A₀ g).comp (stageMap F A₀ f)
    ext <;> simp [stageMap, Algebra.TensorProduct.map_tmul]

/-- The ring `A` as a cocone of `stageUnderFunctor`. -/
private def stageUnderCocone {R₀ : Type uR} [CommRing R₀]
    {I : Type uI} [Category.{uJ} I] {F : I ⥤ CommAlgCat.{uR} R₀} (c : Cocone F)
    (A₀ : Type uA) [CommRing A₀] [Algebra R₀ A₀] :
    Cocone (stageUnderFunctor F A₀) where
  pt := Under.mk (CommRingCat.ofHom
    ((baseToLimitMap c A₀).comp ULift.ringEquiv.toRingHom))
  ι.app i := Under.homMk (CommRingCat.ofHom (stageToLimitMap c A₀ i)) (by
    apply CommRingCat.hom_ext
    ext a
    simp [stageUnderFunctor, stageToLimitMap, baseToStageMap, baseToLimitMap,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul])
  ι.naturality i j f := by
    apply Under.UnderMorphism.ext
    apply CommRingCat.hom_ext
    change (stageToLimitMap c A₀ j).comp (stageMap F A₀ f) = stageToLimitMap c A₀ i
    ext x
    · simp [stageToLimitMap, stageMap]
    · simp [stageToLimitMap, stageMap]

end PseudoCoherence
