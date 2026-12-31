/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/BaseChangeTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.TensorComplex.MapBifunctorIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor

/-!
# Extension of scalars of the tensor product of complexes

For a homomorphism `f : R →+* A` of commutative rings and complexes `K`, `L` of `R`-modules, the
isomorphisms `(A ⊗ Kᵖ) ⊗_A (A ⊗ Lᵠ) ≅ A ⊗ (Kᵖ ⊗ Lᵠ)` give an isomorphism of total complexes
`(A ⊗ K) ⊗_A (A ⊗ L) ≅ A ⊗ (K ⊗ L)`.  The universes of the two rings are independent.

## Main definitions

* `CochainComplex.DerivedTensor.extensionOfScalarsCochain`: extension of scalars of complexes.
* `CochainComplex.DerivedTensor.IsTensorBaseChangeIso`: an isomorphism is the one above.
* `CochainComplex.DerivedTensor.tensorComplexExtendScalarsIso`: the isomorphism.

## Main results

* `CochainComplex.DerivedTensor.isKFlat_tensor`: the tensor product of K-flat complexes is K-flat.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct
open CochainComplex.Tor (moduleTensorBifunctor)

namespace CochainComplex.DerivedTensor

universe uR uA v

section

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- Extension of scalars of complexes, degree by degree. -/
def extensionOfScalarsCochain :
    CochainComplex (ModuleCat.{max uR uA v} R) ℤ ⥤ CochainComplex (ModuleCat.{max uR uA v} A) ℤ :=
  (ModuleCat.extendScalars.{uR, uA, max uR uA v} f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- An isomorphism `(A ⊗ K) ⊗_A (A ⊗ L) ≅ A ⊗ (K ⊗ L)` is the tensor base-change isomorphism if on
every summand it is the inverse of `TensorProduct.AlgebraTensorModule.distribBaseChange`. -/
def IsTensorBaseChangeIso (f : R →+* A) (K L : CochainComplex (ModuleCat.{max uR uA v} R) ℤ)
    (e : tensorComplex.{uA, max uR v} ((extensionOfScalarsCochain f).obj K)
        ((extensionOfScalarsCochain f).obj L) ≅
      (extensionOfScalarsCochain f).obj (tensorComplex.{uR, max uA v} K L)) : Prop :=
  letI := f.toAlgebra
  ∀ (p q n : ℤ) (h : p + q = n),
    HomologicalComplex.ιMapBifunctor
        ((extensionOfScalarsCochain f).obj K) ((extensionOfScalarsCochain f).obj L)
        (moduleTensorBifunctor.{uA, max uR v} A) (ComplexShape.up ℤ) p q n h ≫ e.hom.f n =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A
          (K.X p) (L.X q)).symm.toModuleIso.hom ≫
        (ModuleCat.extendScalars.{uR, uA, max uR uA v} f).map
          (HomologicalComplex.ιMapBifunctor K L
            (moduleTensorBifunctor.{uR, max uA v} R) (ComplexShape.up ℤ) p q n h)

variable {f} in
/-- Two maps out of `A ⊗ (M ⊗ N)` are equal if they agree on the elements `1 ⊗ (m ⊗ n)`. -/
lemma extendScalars_tensor_hom_ext {M N : ModuleCat.{max uR uA v} R}
    {P : ModuleCat.{max uR uA v} A}
    {g h : (ModuleCat.extendScalars.{uR, uA, max uR uA v} f).obj
      (((moduleTensorBifunctor.{uR, max uA v} R).obj M).obj N) ⟶ P}
    (w : letI := f.toAlgebra; ∀ (m : M) (n : N), g.hom ((1 : A) ⊗ₜ[R] (m ⊗ₜ[R] n)) =
      h.hom ((1 : A) ⊗ₜ[R] (m ⊗ₜ[R] n))) : g = h := by
  let := f.toAlgebra
  refine ModuleCat.ExtendScalars.hom_ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    have (g : (ModuleCat.extendScalars.{uR, uA, max uR uA v} f).obj
        (((moduleTensorBifunctor.{uR, max uA v} R).obj M).obj N) ⟶ P) :
        g.hom ((1 : A) ⊗ₜ[R] (x + y)) = g.hom ((1 : A) ⊗ₜ[R] x) + g.hom ((1 : A) ⊗ₜ[R] y) :=
      (congrArg g.hom (TensorProduct.tmul_add (1 : A) x y)).trans (map_add g.hom _ _)
    exact (this g).trans ((congrArg₂ (· + ·) hx hy).trans (this h).symm)
  | tmul m n => exact w m n

/-- The functor `(M, N) ↦ (A ⊗ M) ⊗_A (A ⊗ N)`. -/
private abbrev tensorExtendScalars : ModuleCat.{max uR uA v} R ⥤ ModuleCat.{max uR uA v} R ⥤
    ModuleCat.{max uR uA v} A :=
  ModuleCat.extendScalars.{uR, uA, max uR uA v} f ⋙ moduleTensorBifunctor.{uA, max uR v} A ⋙
    (Functor.whiskeringLeft _ _ _).obj (ModuleCat.extendScalars.{uR, uA, max uR uA v} f)

/-- The functor `(M, N) ↦ A ⊗ (M ⊗ N)`. -/
private abbrev extendScalarsTensor : ModuleCat.{max uR uA v} R ⥤ ModuleCat.{max uR uA v} R ⥤
    ModuleCat.{max uR uA v} A :=
  moduleTensorBifunctor.{uR, max uA v} R ⋙
    (Functor.whiskeringRight _ _ _).obj (ModuleCat.extendScalars.{uR, uA, max uR uA v} f)

private instance : (tensorExtendScalars.{uR, uA, v} f).PreservesZeroMorphisms where
  map_zero _ _ := NatTrans.ext (funext fun N ↦ by simp)

private instance (M : ModuleCat.{max uR uA v} R) :
    ((tensorExtendScalars.{uR, uA, v} f).obj M).PreservesZeroMorphisms :=
  inferInstanceAs (ModuleCat.extendScalars.{uR, uA, max uR uA v} f ⋙
    (moduleTensorBifunctor.{uA, max uR v} A).obj
      ((ModuleCat.extendScalars.{uR, uA, max uR uA v} f).obj M)).PreservesZeroMorphisms

private instance : (extendScalarsTensor.{uR, uA, v} f).PreservesZeroMorphisms where
  map_zero _ _ := NatTrans.ext (funext fun N ↦ by simp)

private instance (M : ModuleCat.{max uR uA v} R) :
    ((extendScalarsTensor.{uR, uA, v} f).obj M).PreservesZeroMorphisms :=
  inferInstanceAs ((moduleTensorBifunctor.{uR, max uA v} R).obj M ⋙
    ModuleCat.extendScalars.{uR, uA, max uR uA v} f).PreservesZeroMorphisms

/-- The isomorphism `A ⊗ (M ⊗ N) ≅ (A ⊗ M) ⊗_A (A ⊗ N)`. -/
private def distribBaseChangeModuleIso (M N : ModuleCat.{max uR uA v} R) :
    ((extendScalarsTensor.{uR, uA, v} f).obj M).obj N ≅
      ((tensorExtendScalars.{uR, uA, v} f).obj M).obj N :=
  letI := f.toAlgebra
  (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).toModuleIso

/-- The isomorphism `(A ⊗ M) ⊗_A (A ⊗ N) ≅ A ⊗ (M ⊗ N)`, natural in both modules. -/
private def distribBaseChangeNatIso :
    tensorExtendScalars.{uR, uA, v} f ≅ extendScalarsTensor.{uR, uA, v} f :=
  (NatIso.ofComponents (fun M ↦ NatIso.ofComponents
      (fun N ↦ distribBaseChangeModuleIso.{uR, uA, v} f M N) fun {N N'} b ↦ by
        refine extendScalars_tensor_hom_ext.{uR, uA, v} (f := f) (M := M) (N := N) ?_
        exact fun _ _ ↦ rfl)
    fun {M M'} a ↦ by
      ext N : 2
      refine extendScalars_tensor_hom_ext.{uR, uA, v} (f := f) (M := M) (N := N) ?_
      exact fun _ _ ↦ rfl).symm

variable (K L : CochainComplex (ModuleCat.{max uR uA v} R) ℤ)

private instance : (ModuleCat.extendScalars.{uR, uA, max uR uA v} f).IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj.{max uR uA v, uR, uA} f).isLeftAdjoint

/-- The isomorphism of the total complex of the `A ⊗ (Kᵖ ⊗ Lᵠ)` with `A ⊗ (K ⊗ L)`. -/
private def totalExtendScalarsIso :
    HomologicalComplex.mapBifunctor K L (extendScalarsTensor.{uR, uA, v} f) (ComplexShape.up ℤ) ≅
      (extensionOfScalarsCochain.{uR, uA, v} f).obj (tensorComplex.{uR, max uA v} K L) :=
  HomologicalComplex₂.TotalMap.totalIso (ModuleCat.extendScalars.{uR, uA, max uR uA v} f)
    (((moduleTensorBifunctor.{uR, max uA v} R).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K |>.obj L)

@[reassoc]
private lemma ι_totalExtendScalarsIso_hom (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιMapBifunctor K L (extendScalarsTensor.{uR, uA, v} f) (ComplexShape.up ℤ)
        p q n h ≫ (totalExtendScalarsIso.{uR, uA, v} f K L).hom.f n =
      (ModuleCat.extendScalars.{uR, uA, max uR uA v} f).map
        (HomologicalComplex.ιMapBifunctor K L (moduleTensorBifunctor.{uR, max uA v} R)
          (ComplexShape.up ℤ) p q n h) :=
  HomologicalComplex₂.TotalMap.ι_totalMapf (c₁₂ := ComplexShape.up ℤ)
    (ModuleCat.extendScalars.{uR, uA, max uR uA v} f)
    (((moduleTensorBifunctor.{uR, max uA v} R).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K |>.obj L) n p q h

private lemma totalExtendScalarsIso_hom_naturality
    {K K' L L' : CochainComplex (ModuleCat.{max uR uA v} R) ℤ} (a : K ⟶ K') (b : L ⟶ L') :
    HomologicalComplex.mapBifunctorMap a b (extendScalarsTensor.{uR, uA, v} f)
        (ComplexShape.up ℤ) ≫ (totalExtendScalarsIso f K' L').hom =
      (totalExtendScalarsIso f K L).hom ≫ (extensionOfScalarsCochain.{uR, uA, v} f).map
        (HomologicalComplex.mapBifunctorMap a b (moduleTensorBifunctor.{uR, max uA v} R)
          (ComplexShape.up ℤ)) := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q h ↦ ?_
  let E := ModuleCat.extendScalars.{uR, uA, max uR uA v} f
  have h₁ := HomologicalComplex.ι_mapBifunctorMap a b (extendScalarsTensor.{uR, uA, v} f)
    (ComplexShape.up ℤ) p q n h
  have h₂ := congrArg E.map (HomologicalComplex.ι_mapBifunctorMap a b
    (moduleTensorBifunctor.{uR, max uA v} R) (ComplexShape.up ℤ) p q n h)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, reassoc_of% h₁,
    ι_totalExtendScalarsIso_hom_assoc]
  refine Eq.trans ?_ (h₂.symm.trans (E.map_comp _ _))
  rw [E.map_comp, E.map_comp]
  exact congrArg (E.map (((moduleTensorBifunctor.{uR, max uA v} R).map (a.f p)).app (L.X q)) ≫ ·)
    (congrArg (E.map (((moduleTensorBifunctor.{uR, max uA v} R).obj (K'.X p)).map (b.f q)) ≫ ·)
      (ι_totalExtendScalarsIso_hom.{uR, uA, v} f K' L' p q n h))

/-- The isomorphism `(A ⊗ K) ⊗_A (A ⊗ L) ≅ A ⊗ (K ⊗ L)` of complexes. -/
@[no_expose]
def tensorComplexExtendScalarsIso :
    tensorComplex.{uA, max uR v} ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, v} f).obj (tensorComplex.{uR, max uA v} K L) :=
  mapBifunctorIso (distribBaseChangeNatIso.{uR, uA, v} f) K L ≪≫ totalExtendScalarsIso f K L

/-- On every summand, `tensorComplexExtendScalarsIso` is the tensor base-change isomorphism. -/
theorem isTensorBaseChangeIso_tensorComplexExtendScalarsIso :
    IsTensorBaseChangeIso f K L (tensorComplexExtendScalarsIso.{uR, uA, v} f K L) := by
  intro p q n h
  exact (ι_mapBifunctorIso_hom_assoc (distribBaseChangeNatIso.{uR, uA, v} f) K L p q n h _).trans
    (congrArg (((distribBaseChangeNatIso.{uR, uA, v} f).hom.app (K.X p)).app (L.X q) ≫ ·)
      (ι_totalExtendScalarsIso_hom.{uR, uA, v} f K L p q n h))

/-- The isomorphism `(A ⊗ K) ⊗_A (A ⊗ L) ≅ A ⊗ (K ⊗ L)` is natural in both complexes. -/
theorem tensorComplexExtendScalarsIso_hom_naturality
    {K K' L L' : CochainComplex (ModuleCat.{max uR uA v} R) ℤ} (a : K ⟶ K') (b : L ⟶ L') :
    HomologicalComplex.mapBifunctorMap ((extensionOfScalarsCochain.{uR, uA, v} f).map a)
        ((extensionOfScalarsCochain.{uR, uA, v} f).map b) (moduleTensorBifunctor.{uA, max uR v} A)
        (ComplexShape.up ℤ) ≫ (tensorComplexExtendScalarsIso f K' L').hom =
      (tensorComplexExtendScalarsIso f K L).hom ≫ (extensionOfScalarsCochain.{uR, uA, v} f).map
        (HomologicalComplex.mapBifunctorMap a b (moduleTensorBifunctor.{uR, max uA v} R)
          (ComplexShape.up ℤ)) := by
  have h := mapBifunctorIso_hom_naturality (distribBaseChangeNatIso.{uR, uA, v} f) a b
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans ((congrArg _
      (totalExtendScalarsIso_hom_naturality.{uR, uA, v} f a b)).trans (Category.assoc _ _ _).symm)))

end

/-- The tensor product of two K-flat complexes is K-flat. -/
lemma isKFlat_tensor {R : Type uR} [CommRing R] (K L : CochainComplex (ModuleCat.{max uR v} R) ℤ)
    (hK : K.KFlat) (hL : L.KFlat) : (tensorComplex.{uR, v} K L).KFlat := by
  let : MonoidalCategory (ModuleCat.{max uR v} R) := ModuleCat.liftedModuleMonoidal.{uR, v}
  let : MonoidalPreadditive (ModuleCat.{max uR v} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, v}
  exact KFlatMonoidal.kFlat_tensor (ModuleCat.{max uR v} R) hK hL

end CochainComplex.DerivedTensor

end
