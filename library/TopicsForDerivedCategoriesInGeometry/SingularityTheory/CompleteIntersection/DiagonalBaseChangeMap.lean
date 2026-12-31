/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CategoryOfModules.ExtendScalarsMap
public import Preliminaries.DerivedCategories.Functors.ExactFunctorChainComplex
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalCycle
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBarResolutionMap
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeTor

/-!
# The morphism $\mathcal T_{R/A} \to \mathcal T_{R/A'}$ of a morphism of extensions

Let `A → A' → R` be homomorphisms of commutative `k`-algebras with `A → R` and `A' → R`
surjective, given as a morphism `g : P.Hom P'` of extensions of `R`.  The maps
$R \otimes_k A^{\otimes_k n} \otimes_k R \to R \otimes_k (A')^{\otimes_k n} \otimes_k R$, the
identity on the two outer factors, commute with the bar differentials and define a morphism
$\mathcal T_{R/A} \to \mathcal T_{R/A'}$ in `D(R ⊗[k] R)` ([Lan26l, proof of Lemma 4.4]).

## Main definitions

* `DCAG.CompleteIntersection.diagonalBaseChangeBarComplexMap`: the morphism of tensored
  bar complexes.
* `DCAG.CompleteIntersection.diagonalBaseChangeIsoExtend`: the object $\mathcal T_{R/A}$ as
  the tensored bar complex.
* `DCAG.CompleteIntersection.diagonalBaseChangeMap`: the morphism
  $\mathcal T_{R/A} \to \mathcal T_{R/A'}$.

## Main results

* `DCAG.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeMap`: on cohomology,
  the morphism is the map induced by the morphism of tensored bar complexes.
* `DCAG.CompleteIntersection.diagonalBaseChangeBarComplexMap_f_one_conormalCycle`: the
  cycle $1 \otimes i \otimes 1$ goes to $1 \otimes g(i) \otimes 1$.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 4.4.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat RingTheory.TorIndependence

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P P' : Algebra.Extension.{u} k R} (g : P.Hom P')

/-- A morphism of extensions over `S → R` sends the kernel of `A → S` to the kernel of `A' → R`. -/
lemma algebraMap_toAlgHom_eq_zero_of_mem_ker {S : Type u} [CommRing S] [Algebra k S] [Algebra S R]
    {P₀ : Algebra.Extension.{u} k S} (g₀ : P₀.Hom P) (i : P₀.ker) :
    algebraMap P.Ring R (g₀.toAlgHom i) = 0 :=
  (g₀.algebraMap_toRingHom _).trans
    ((congrArg (algebraMap S R) (RingHom.mem_ker.1 i.2)).trans (map_zero _))

/-- The homomorphism `A ⊗[k] A → R ⊗[k] R` factors through `A' ⊗[k] A'`. -/
lemma extensionTensorMap_comp_map :
    (extensionTensorMap P').comp
        (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).toRingHom = extensionTensorMap P := by
  refine RingHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [Algebra.Extension.Hom.toAlgHom_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable [Module.Projective k P.Ring] [Module.Projective k P'.Ring]

/-- The morphism from the two-sided bar resolution of `A` tensored with `R ⊗[k] R` to that of
`A'`, induced by a morphism of extensions `A → A'` of `R`: the identity on the outer factors
`R` and `A → A'` on the inner ones. -/
def diagonalBaseChangeBarComplexMap :
    ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
        (diagonalBarResolution k P.Ring).complex ⟶
      ((extendScalars.{u, u, u} (extensionTensorMap P')).mapHomologicalComplex _).obj
        (diagonalBarResolution k P'.Ring).complex :=
  extendScalarsCompMapComplex (extensionTensorMap P) (extensionTensorMap P')
    (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).toRingHom (extensionTensorMap_comp_map g)
    (diagonalBarResolutionMap g.toAlgHom)

/-- The components of the morphism of tensored bar complexes are induced by those of the morphism of
bar resolutions. -/
lemma diagonalBaseChangeBarComplexMap_f (n : ℕ) : (diagonalBaseChangeBarComplexMap g).f n =
    extendScalarsCompMap (extensionTensorMap P) (extensionTensorMap P')
      (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).toRingHom (extensionTensorMap_comp_map g)
      ((diagonalBarResolutionMap g.toAlgHom).f n) :=
  extendScalarsCompMapComplex_f ..

/-- In degree zero, the morphism of tensored bar complexes is the identity of `R ⊗[k] R`. -/
lemma diagonalBaseChangeBarComplexMap_f_zero_mk (w : R ⊗[k] R) (x : P.Ring ⊗[k] P.Ring) :
    (diagonalBaseChangeBarComplexMap g).f 0
        (ExtendScalars.mk (extensionTensorMap P) w (barZero k P.Ring x)) =
      ExtendScalars.mk (extensionTensorMap P') w
        (barZero k P'.Ring (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom x)) :=
  (ConcreteCategory.congr_hom (diagonalBaseChangeBarComplexMap_f g 0) _).trans <|
    (extendScalarsCompMap_mk _ _ _ (extensionTensorMap_comp_map g) _ w _).trans
      (congrArg (ExtendScalars.mk _ w)
        ((ConcreteCategory.congr_hom (diagonalBarResolutionMap_f g.toAlgHom 0) _).trans
          (diagonalBarObjMap_barZero g.toAlgHom x)))

/-- In degree one, the morphism of tensored bar complexes sends the cycle
$1 \otimes a \otimes 1$ to $1 \otimes g(a) \otimes 1$. -/
lemma diagonalBaseChangeBarComplexMap_f_one_conormalCycle (a : P.Ring) :
    (diagonalBaseChangeBarComplexMap g).f 1 (conormalCycle P a) =
      conormalCycle P' (g.toAlgHom a) := by
  rw [conormalCycle_eq, conormalCycle_eq]
  exact (ConcreteCategory.congr_hom (diagonalBaseChangeBarComplexMap_f g 1) _).trans <|
    (extendScalarsCompMap_mk _ _ _ (extensionTensorMap_comp_map g) _ 1 _).trans
      (congrArg (ExtendScalars.mk _ 1)
        ((ConcreteCategory.congr_hom (diagonalBarResolutionMap_f g.toAlgHom 1) _).trans
          ((diagonalBarObjMap_barOne g.toAlgHom 1 (a ⊗ₜ[k] 1)).trans
            (congrArg₂ (barOne k P'.Ring) (map_one _) (by simp)))))

section Object

variable (P)

/-- The object $\mathcal T_{R/A}$ is the tensored bar complex, extended to a cochain complex. -/
def diagonalBaseChangeIsoExtend :
    diagonalBaseChange P ≅ DerivedCategory.Q.obj
      ((((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
        (diagonalBarResolution k P.Ring).complex).extend ComplexShape.embeddingDownNat) :=
  diagonalBaseChangeIsoBarComplex P ≪≫ DerivedCategory.Q.mapIso
    (HomologicalComplex.mapHomologicalComplexExtendIso
      (extendScalars.{u, u, u} (extensionTensorMap P))
      (diagonalBarResolution k P.Ring).complex ComplexShape.embeddingDownNat).symm

/-- The diagram chase in the proof of
`map_diagonalBaseChangeIsoExtend_hom_comp_homologyExtendIso_hom`. -/
private lemma homologyExtendIso_diagram {𝒟 : Type*} [Category* 𝒟] {A B C D E T : 𝒟} (a : A ⟶ B)
    (b : B ⟶ C) (f : C ⟶ E) (f' : B ⟶ D) (m : D ⟶ E) (z : E ⟶ T) (e : b ≫ f = f' ≫ m) :
    (a ≫ b) ≫ f ≫ z = a ≫ f' ≫ m ≫ z := by
  rw [Category.assoc, reassoc_of% e]

/-- The identification of the cohomology of $\mathcal T_{R/A}$ with the homology of the tensored
bar complex, through `diagonalBaseChangeIsoExtend`. -/
lemma map_diagonalBaseChangeIsoExtend_hom_comp_homologyExtendIso_hom (n : ℕ) :
    (DerivedCategory.homologyFunctor _ (-(n : ℤ))).map (diagonalBaseChangeIsoExtend P).hom ≫
        (DerivedCategory.homologyExtendIso _ n).hom =
      (diagonalBaseChangeHomologyIsoBarComplex P n).hom := by
  have nat := DerivedCategory.homologyFunctorFactors_hom_naturality
    (HomologicalComplex.mapHomologicalComplexExtendIso
      (extendScalars.{u, u, u} (extensionTensorMap P))
      (diagonalBarResolution k P.Ring).complex ComplexShape.embeddingDownNat).inv (-(n : ℤ))
  rw [diagonalBaseChangeHomologyIsoBarComplex_hom, DerivedCategory.homologyExtendIso_hom]
  exact (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans
    (homologyExtendIso_diagram _ _ _ _ _ _ nat)

end Object

/-- The morphism $\mathcal T_{R/A} \to \mathcal T_{R/A'}$ of `D(R ⊗[k] R)` induced by a morphism
of extensions `A → A'` of `R`: on the tensored bar complexes it is the identity on the outer
factors `R` and `A → A'` on the inner ones. -/
def diagonalBaseChangeMap : diagonalBaseChange P ⟶ diagonalBaseChange P' :=
  (diagonalBaseChangeIsoExtend P).hom ≫
    DerivedCategory.Q.map (HomologicalComplex.extendMap (diagonalBaseChangeBarComplexMap g)
      ComplexShape.embeddingDownNat) ≫
    (diagonalBaseChangeIsoExtend P').inv

/-- On cohomology in degree `-n`, the morphism $\mathcal T_{R/A} \to \mathcal T_{R/A'}$ is the
map induced on the homology in degree `n` of the tensored bar complexes. -/
lemma homologyFunctor_map_diagonalBaseChangeMap (n : ℕ) :
    (DerivedCategory.homologyFunctor _ (-(n : ℤ))).map (diagonalBaseChangeMap g) ≫
        (diagonalBaseChangeHomologyIsoBarComplex P' n).hom =
      (diagonalBaseChangeHomologyIsoBarComplex P n).hom ≫
        HomologicalComplex.homologyMap (diagonalBaseChangeBarComplexMap g) n := by
  rw [← map_diagonalBaseChangeIsoExtend_hom_comp_homologyExtendIso_hom P' n,
    ← map_diagonalBaseChangeIsoExtend_hom_comp_homologyExtendIso_hom P n, diagonalBaseChangeMap,
    Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_map_assoc]
  rw [DerivedCategory.homologyExtendIso_hom_naturality]

end DCAG.CompleteIntersection
