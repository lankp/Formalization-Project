/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/BaseChangeTensorMonoidalTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeExtendScalarsLift
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorScalarLift
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Preliminaries.MoreOnAlgebra.Tor.InDegree

/-!
# Tensor base change of complexes and the lift of the rings to one universe

Let `f : R →+* A` be a homomorphism of commutative rings in two universes and `f' : R' →+* A'` its
lift to a common universe.  The tensor base-change isomorphism `(A ⊗ K) ⊗_A (A ⊗ L) ≅ A ⊗ (K ⊗ L)`
over `f` is the monoidality isomorphism of extension of scalars over `f'`, up to the isomorphisms
that compare extension of scalars and tensor products over `f` and `f'`.

## Main definitions

* `CochainComplex.DerivedTensor.transportedMonoidalInv`: the inverse of the monoidality isomorphism
  over `f'`, written with the isomorphism over `f`.

## Main results

* `CochainComplex.DerivedTensor.isTensorBaseChangeIso_transport`: the commutative square.
* `CochainComplex.DerivedTensor.extendScalarsMonoidalIso_inv_eq_transport`: the formula for the
  inverse.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open CochainComplex.Tor (moduleTensorBifunctor)
open CochainComplex.ExtendScalars

universe w₁ w₂ w₃ w₄ uR uA v

namespace CochainComplex.DerivedTensor

/-- The square on a summand, for morphisms of two variable categories: the two spellings of the
tensor product of complexes then agree on the nose. -/
private theorem transport_square {C : Type w₁} {C' D : Type w₂} [Category.{w₃} C]
    [Category.{w₄} C'] [Category.{w₄} D] (E : C' ⥤ D) (G : C ⥤ D)
    {A₀ A₁ A₂ A₃ : C'} {a : A₀ ⟶ A₁} {b : A₁ ⟶ A₂} {r : A₀ ⟶ A₃} {s : A₃ ⟶ A₂}
    {B₀ B₁ B₂ B₃ : C} {a₁ : B₀ ⟶ B₁} {a₂ : B₁ ⟶ B₂} {d : B₀ ⟶ B₃} {a₃ : B₃ ⟶ B₂}
    {T P P' V : D} {i : T ⟶ P} {m : P ⟶ P'} {j : V ⟶ P'} {t : T ⟶ V}
    {b' : P' ⟶ G.obj B₁} {w : V ⟶ G.obj B₀} {m' : P ⟶ E.obj A₁} {u : T ⟶ E.obj A₀}
    {c : E.obj A₂ ⟶ G.obj B₂} {c₃ : E.obj A₃ ⟶ G.obj B₃}
    (h₁ : i ≫ m = t ≫ j) (h₂ : j ≫ b' = w ≫ G.map a₁) (h₃ : a₁ ≫ a₂ = d ≫ a₃)
    (k₁ : i ≫ m' = u ≫ E.map a) (k₂ : a ≫ b = r ≫ s) (k₃ : E.map s ≫ c = c₃ ≫ G.map a₃)
    (h : u ≫ E.map r ≫ c₃ = t ≫ w ≫ G.map d) :
    i ≫ m ≫ b' ≫ G.map a₂ = i ≫ m' ≫ E.map b ≫ c := by
  rw [reassoc_of% h₁, reassoc_of% h₂, ← G.map_comp, h₃, reassoc_of% k₁, ← E.map_comp_assoc, k₂,
    E.map_comp_assoc, k₃, G.map_comp, reassoc_of% h]

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (K L : CochainComplex (ModuleCat.{max uR uA v} R) ℤ)

/-- A tensor base-change isomorphism `e` over `f` is the monoidality isomorphism of extension of
scalars over the lift of `f`, up to the comparisons `extendScalarsLiftChainIso` and
`restrictScalarsTensorComplexIso`. -/
theorem isTensorBaseChangeIso_transport
    {e : tensorComplex.{uA, max uR v}
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, v} f).obj (tensorComplex.{uR, max uA v} K L)}
    (he : IsTensorBaseChangeIso.{uR, uA, v} f K L e) :
    ((extendScalarsLiftChainIso.{uR, uA, v} f K).hom ⊗ₘ
          (extendScalarsLiftChainIso.{uR, uA, v} f L).hom) ≫
        (restrictScalarsTensorComplexIso
            (ULift.ringEquiv : ULift.{max uR uA v} A ≃+* A)
            ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
            ((extensionOfScalarsCochain.{uR, uA, v} f).obj L)).hom ≫
          ((scalarLiftFunctor.{uA, max uR v} A).mapHomologicalComplex
            (ComplexShape.up ℤ)).map e.hom =
      (extendScalarsMonoidalIso (liftRingHom.{uR, uA, v} f)
            (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj K)
            (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj L)).hom ≫
        (mapCochainComplex (liftRingHom.{uR, uA, v} f)).map
            (restrictScalarsTensorComplexIso
              (ULift.ringEquiv : ULift.{max uR uA v} R ≃+* R) K L).hom ≫
          (extendScalarsLiftChainIso.{uR, uA, v} f (tensorComplex.{uR, max uA v} K L)).hom := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ HomologicalComplex.mapBifunctor.hom_ext ?_
  intro p q h
  refine transport_square (ModuleCat.extendScalars (liftRingHom.{uR, uA, v} f))
    (scalarLiftFunctor.{uA, max uR v} A)
    ((HomologicalComplex.ι_mapBifunctorMap (extendScalarsLiftChainIso.{uR, uA, v} f K).hom
      (extendScalarsLiftChainIso.{uR, uA, v} f L).hom
      (curriedTensor (ModuleCat.{max uR uA v} (ULift.{max uR uA v} A)))
      (ComplexShape.up ℤ) p q n h).trans (Category.assoc _ _ _).symm)
    (ι_restrictScalarsTensorComplexIso_hom (ULift.ringEquiv : ULift.{max uR uA v} A ≃+* A)
      ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
      ((extensionOfScalarsCochain.{uR, uA, v} f).obj L) p q n h)
    (he p q n h)
    (ι_extendScalarsMonoidalIso_hom (liftRingHom.{uR, uA, v} f)
      (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
      n p q h)
    (ι_restrictScalarsTensorComplexIso_hom (ULift.ringEquiv : ULift.{max uR uA v} R ≃+* R)
      K L p q n h)
    ((extendScalarsLiftNatIso.{uR, uA, v} f).hom.naturality (HomologicalComplex.ιMapBifunctor K L
      (moduleTensorBifunctor.{uR, max uA v} R) (ComplexShape.up ℤ) p q n h)) ?_
  exact (extendScalarsLiftNatIso_monoidal.{uR, uA, v} f (K.X p) (L.X q)).trans
    (congrArg (· ≫ _) (MonoidalCategory.tensorHom_def _ _))

/-- The inverse of the monoidality isomorphism of extension of scalars over the lift of `f`,
written with an isomorphism `e` over `f`. -/
def transportedMonoidalInv
    (e : tensorComplex.{uA, max uR v}
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, v} f).obj (tensorComplex.{uR, max uA v} K L)) :
    (mapCochainComplex (liftRingHom.{uR, uA, v} f)).obj
        ((((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ⊗
          (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L)) ⟶
      (mapCochainComplex (liftRingHom.{uR, uA, v} f)).obj
          (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ⊗
        (mapCochainComplex (liftRingHom.{uR, uA, v} f)).obj
          (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L) :=
  ((mapCochainComplex (liftRingHom.{uR, uA, v} f)).map
        (restrictScalarsTensorComplexIso
          (ULift.ringEquiv : ULift.{max uR uA v} R ≃+* R) K L).hom ≫
      (extendScalarsLiftChainIso.{uR, uA, v} f (tensorComplex.{uR, max uA v} K L)).hom) ≫
    (((scalarLiftFunctor.{uA, max uR v} A).mapHomologicalComplex
        (ComplexShape.up ℤ)).mapIso e).inv ≫
      (restrictScalarsTensorComplexIso
          (ULift.ringEquiv : ULift.{max uR uA v} A ≃+* A)
          ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
          ((extensionOfScalarsCochain.{uR, uA, v} f).obj L)).inv ≫
        (MonoidalCategory.tensorIso (extendScalarsLiftChainIso.{uR, uA, v} f K)
          (extendScalarsLiftChainIso.{uR, uA, v} f L)).inv

/-- The square of `isTensorBaseChangeIso_transport`, solved for the inverse. -/
private theorem inv_eq_of_comp_eq {D : Type w₂} [Category.{w₄} D] {X Y Z₁ Z₂ Z₃ : D}
    (g : X ≅ Y) (α : X ≅ Z₁) (β : Z₁ ≅ Z₂) (γ : Z₂ ≅ Z₃) (δ : Y ⟶ Z₃)
    (h : α.hom ≫ β.hom ≫ γ.hom = g.hom ≫ δ) : g.inv = δ ≫ γ.inv ≫ β.inv ≫ α.inv := by
  rw [← cancel_epi g.hom, Iso.hom_inv_id, ← reassoc_of% h]
  simp

/-- The inverse of the monoidality isomorphism of extension of scalars over the lift of `f` is
`transportedMonoidalInv`, for every tensor base-change isomorphism over `f`. -/
theorem extendScalarsMonoidalIso_inv_eq_transport
    {e : tensorComplex.{uA, max uR v}
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
        ((extensionOfScalarsCochain.{uR, uA, v} f).obj L) ≅
      (extensionOfScalarsCochain.{uR, uA, v} f).obj (tensorComplex.{uR, max uA v} K L)}
    (he : IsTensorBaseChangeIso.{uR, uA, v} f K L e) :
    (extendScalarsMonoidalIso (liftRingHom.{uR, uA, v} f)
          (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)
          (((scalarLiftFunctor.{uR, max uA v} R).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj L)).inv =
      transportedMonoidalInv.{uR, uA, v} f K L e :=
  inv_eq_of_comp_eq _
    (MonoidalCategory.tensorIso (extendScalarsLiftChainIso.{uR, uA, v} f K)
      (extendScalarsLiftChainIso.{uR, uA, v} f L))
    (restrictScalarsTensorComplexIso (ULift.ringEquiv : ULift.{max uR uA v} A ≃+* A)
      ((extensionOfScalarsCochain.{uR, uA, v} f).obj K)
      ((extensionOfScalarsCochain.{uR, uA, v} f).obj L))
    (((scalarLiftFunctor.{uA, max uR v} A).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e) _
    (isTensorBaseChangeIso_transport.{uR, uA, v} f K L he)

end CochainComplex.DerivedTensor

end
