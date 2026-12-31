/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorLargeUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.Localization
public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.Localization.IndexCategory
public import Preliminaries.DerivedCategories.Localization.Pretriangulated
public import Preliminaries.DerivedCategories.Localization.Resolutions
public import Preliminaries.DerivedCategories.Quotient
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.Tags.StacksAttribute

/-!
# Tensoring a quasi-isomorphism of K-flat complexes

Let `R` be a commutative ring and take modules in a universe `max u v` above that of `R`. Tensoring
with a K-flat complex, on either side, preserves quasi-isomorphisms; and a quasi-isomorphism between
K-flat complexes remains one after tensoring with any complex.

## Main definitions

* `CochainComplex.DerivedTensor.tensorFlipIso`: tensoring with `K` on the left is tensoring with `K`
  on the right.

## Main results

* `CochainComplex.DerivedTensor.quasiIso_tright_map`,
  `CochainComplex.DerivedTensor.quasiIso_tleft_map_of_kFlat`: tensoring with a K-flat complex
  preserves quasi-isomorphisms.
* `CochainComplex.DerivedTensor.quasiIso_tleftCochain_map`: a quasi-isomorphism between K-flat
  complexes remains one after tensoring with any complex.

## Implementation notes

The lifted tensor products of `Preliminaries.ModulesOnSites.Monoidal.LargeUniverse` are used, since
Mathlib's monoidal structure requires the universe of `R`. They stay out of
`Preliminaries.MoreOnAlgebra.Tor.DerivedTensor`, whose proofs they slow down.

## References

* [Stacks Project, Tag 064L](https://stacks.math.columbia.edu/tag/064L)
* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v w

namespace CochainComplex.DerivedTensor

-- Mathlib's monoidal structure requires the universe of `R`, and instance search fails at it.
attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive

open MonoidalCategory HomologicalComplex

/-- The symmetry of the tensor product of modules, as an isomorphism from the double complex of `K`
and `L` to the flipped one. -/
def tensorBicomplexFlipIso {R : Type u} [CommRing R]
    (K L : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    (((curriedTensor (ModuleCat.{max u v} R)).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L ≅
    (((curriedTensor (ModuleCat.{max u v} R)).flip.mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ HomologicalComplex.Hom.isoOfComponents
      (fun q ↦ (TensorProduct.comm R (K.X p) (L.X q)).toModuleIso)
      (by intros; ext : 1; apply TensorProduct.ext'; intros; rfl))
    (by intros; ext q : 2; apply TensorProduct.ext'; intros; rfl)

/-- Tensoring with `K` on the left is tensoring with `K` on the right. -/
def tensorFlipIso {R : Type u} [CommRing R]
    (K L : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    (CochainComplex.tleftCochain K).obj L ≅ (CochainComplex.trightCochain K).obj L :=
  HomologicalComplex₂.total.mapIso (tensorBicomplexFlipIso K L) (ComplexShape.up ℤ) ≪≫
    HomologicalComplex.mapBifunctorFlipIso L K
      (curriedTensor (ModuleCat.{max u v} R)) (ComplexShape.up ℤ)

private theorem tensorFlipIso_naturality_aux {R : Type u} [CommRing R]
    {K A B : CochainComplex (ModuleCat.{max u v} R) ℤ} {f : A ⟶ B} :
    let F := curriedTensor (ModuleCat.{max u v} R)
    (mapBifunctorMap (𝟙 K) f F.flip (ComplexShape.up ℤ) ≫
      (mapBifunctorFlipIso B K F (ComplexShape.up ℤ)).hom =
      (mapBifunctorFlipIso A K F (ComplexShape.up ℤ)).hom ≫
      mapBifunctorMap f (𝟙 K) F (ComplexShape.up ℤ)) →
    HomologicalComplex₂.total.map (tensorBicomplexFlipIso K A).hom (ComplexShape.up ℤ) ≫
        HomologicalComplex₂.total.map
            (((F.flip.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
                      (ComplexShape.up ℤ)).obj
                  K).map
              f)
            (ComplexShape.up ℤ) ≫
          (mapBifunctorFlipIso B K F (ComplexShape.up ℤ)).hom =
      HomologicalComplex₂.total.map (tensorBicomplexFlipIso K A).hom (ComplexShape.up ℤ) ≫
        (mapBifunctorFlipIso A K F (ComplexShape.up ℤ)).hom ≫
          HomologicalComplex₂.total.map
            (((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map
                  f).app
              K)
            (ComplexShape.up ℤ) := by
  intro F hf
  have hf' :
      HomologicalComplex₂.total.map
          (((F.flip.mapBifunctorHomologicalComplex
            (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).map f) (ComplexShape.up ℤ) ≫
        (mapBifunctorFlipIso B K F (ComplexShape.up ℤ)).hom =
      (mapBifunctorFlipIso A K F (ComplexShape.up ℤ)).hom ≫
        HomologicalComplex₂.total.map
          (((F.mapBifunctorHomologicalComplex
            (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map f).app K) (ComplexShape.up ℤ) := by
    simpa [mapBifunctorMap] using hf
  rw [hf']

/-- The isomorphism `tensorFlipIso` is natural in the other factor. -/
lemma tensorFlipIso_naturality {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ)
    {A B : CochainComplex (ModuleCat.{max u v} R) ℤ} (f : A ⟶ B) :
    (CochainComplex.tleftCochain K).map f ≫ (tensorFlipIso K B).hom =
      (tensorFlipIso K A).hom ≫ (CochainComplex.trightCochain K).map f := by
  let F := curriedTensor (ModuleCat.{max u v} R)
  have h : (((F.mapBifunctorHomologicalComplex _ _).obj K).map f) ≫
        (tensorBicomplexFlipIso K B).hom =
      (tensorBicomplexFlipIso K A).hom ≫
        (((F.flip.mapBifunctorHomologicalComplex _ _).obj K).map f) := by
    ext p q : 3
    apply TensorProduct.ext'
    intros
    rfl
  have ht := congrArg (fun g ↦ HomologicalComplex₂.total.map g (ComplexShape.up ℤ)) h
  change mapBifunctorMap (𝟙 K) f F _ ≫
      (HomologicalComplex₂.total.map (tensorBicomplexFlipIso K B).hom _ ≫
        (mapBifunctorFlipIso B K F _).hom) =
    (HomologicalComplex₂.total.map (tensorBicomplexFlipIso K A).hom _ ≫
      (mapBifunctorFlipIso A K F _).hom) ≫ mapBifunctorMap f (𝟙 K) F _
  rw [← Category.assoc]
  simp only [mapBifunctorMap]
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← HomologicalComplex₂.total.map_comp, ht]
  rw [HomologicalComplex₂.total.map_comp]
  simp only [Category.assoc]
  have hf := mapBifunctorFlipIso_hom_naturality f (𝟙 K) F (ComplexShape.up ℤ)
  exact tensorFlipIso_naturality_aux hf

/-- Tensoring with a K-flat complex on the right preserves quasi-isomorphisms. -/
theorem quasiIso_tright_map {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (hK : K.KFlat)
    {A B : CochainComplex (ModuleCat.{max u v} R) ℤ} (f : A ⟶ B) [QuasiIso f] :
    QuasiIso ((CochainComplex.trightCochain K).map f) := by
  have hf : HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient _ _).map f) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff f).2 ‹QuasiIso f›
  have h := (CochainComplex.KFlat.kFlat_tright_preserves_quasiIso K hK)
    ((HomotopyCategory.quotient _ _).map f) hf
  change HomotopyCategory.quasiIso (ModuleCat.{max u v} R) (ComplexShape.up ℤ)
    ((HomotopyCategory.quotient _ _ ⋙ CochainComplex.tright K).map f) at h
  unfold CochainComplex.tright at h
  rw [CochainComplex.descendF_comp_quotient] at h
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 h

/-- Tensoring with a K-flat complex on the left preserves quasi-isomorphisms. -/
theorem quasiIso_tleft_map_of_kFlat {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (hK : K.KFlat)
    {A B : CochainComplex (ModuleCat.{max u v} R) ℤ} (f : A ⟶ B) [QuasiIso f] :
    QuasiIso ((CochainComplex.tleftCochain K).map f) := by
  have hr : QuasiIso ((CochainComplex.trightCochain K).map f) := quasiIso_tright_map K hK f
  have hβA : QuasiIso (tensorFlipIso K A).hom := quasiIso_of_isIso _
  have hβB : QuasiIso (tensorFlipIso K B).hom := quasiIso_of_isIso _
  have hc : QuasiIso ((CochainComplex.tleftCochain K).map f ≫ (tensorFlipIso K B).hom) := by
    rw [tensorFlipIso_naturality K f]
    exact quasiIso_comp (hφ := hβA) (hφ' := hr) _ _
  exact (quasiIso_iff_comp_right (hφ' := hβB) _ _).1 hc

/-- A quasi-isomorphism between K-flat complexes remains one after tensoring on the left with any
complex. -/
@[stacks 064L]
theorem quasiIso_tleftCochain_map {R : Type u} [CommRing R]
    {P Q : CochainComplex (ModuleCat.{max u v} R) ℤ} (α : P ⟶ Q) [QuasiIso α]
    (hP : P.KFlat) (hQ : Q.KFlat) (L : CochainComplex (ModuleCat.{max u v} R) ℤ) :
    QuasiIso ((CochainComplex.tleftCochain L).map α) := by
  obtain ⟨K, r, hK, _, hr, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution L
  have : QuasiIso r := hr
  have hsquare : (CochainComplex.tleftCochain K).map α ≫ (CochainComplex.trightCochain Q).map r =
      (CochainComplex.trightCochain P).map r ≫ (CochainComplex.tleftCochain L).map α :=
    ((curriedTensor (ModuleCat.{max u v} R)).map₂CochainComplex.map r).naturality α
  have hcomp : QuasiIso
    ((CochainComplex.trightCochain P).map r ≫ (CochainComplex.tleftCochain L).map α) := by
    rw [← hsquare]
    exact quasiIso_comp (hφ := quasiIso_tleft_map_of_kFlat K hK α)
      (hφ' := quasiIso_tright_map Q hQ r) _ _
  exact (quasiIso_iff_comp_left (hφ := quasiIso_tright_map P hP r) _ _).1 hcomp

end CochainComplex.DerivedTensor
