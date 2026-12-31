/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/KFlatLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorLocalization

/-!
# The monoidal structure of the derived category

Let `A` be an abelian category with a tensor product that is additive in each variable and extends
to complexes. Suppose that every complex receives a quasi-isomorphism from a K-flat one. Then the
derived category is monoidal, and it is braided or symmetric if the category of complexes is. The
homotopy category is the localization of the category of complexes at the homotopy equivalences, and
the derived category is the localization of the K-flat objects of the homotopy category at the
quasi-isomorphisms. Both localizations are monoidal by Mathlib.

## Main definitions

* `CochainComplex.KFlatMonoidal.homotopyMonoidal`, `CochainComplex.KFlatMonoidal.homotopyBraided`,
  `CochainComplex.KFlatMonoidal.homotopySymmetric`: the structure on the homotopy category.
* `CochainComplex.KFlatMonoidal.derivedMonoidal`, `CochainComplex.KFlatMonoidal.derivedSymmetric`:
  the structure on the derived category.
* `CochainComplex.KFlatMonoidal.derivedTensorIso`: for K-flat complexes the tensor product in the
  derived category is the class of the tensor product of the complexes.
* `CochainComplex.KFlatMonoidal.derivedUnitIso`: the unit is the class of the unit complex.

## Main results

* `CochainComplex.KFlatMonoidal.kFlat_tensorUnit`, `CochainComplex.KFlatMonoidal.kFlat_tensor`: the
  unit complex and the tensor products of K-flat complexes are K-flat.
* `CochainComplex.KFlatMonoidal.kFlatLeft_of_kFlat`: K-flat complexes are K-flat in the first
  variable.

## Implementation notes

The structures are no instances. Mathlib states them for a synonym of the localized category.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0GWP](https://stacks.math.columbia.edu/tag/0GWP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Localization

universe w v u

namespace CochainComplex.KFlatMonoidal

variable (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ (X₁ X₂ : GradedObject ℤ A), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- The tensor product of two homotopy equivalences of complexes is a homotopy equivalence. -/
def tensorHomotopyEquiv {K₁ K₂ L₁ L₂ : CochainComplex A ℤ}
    (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂) :
    HomotopyEquiv (K₁ ⊗ K₂) (L₁ ⊗ L₂) where
  hom := e₁.hom ⊗ₘ e₂.hom
  inv := e₁.inv ⊗ₘ e₂.inv
  homotopyHomInvId := by
    rw [tensorHom_comp_tensorHom]
    exact (((HomologicalComplex.mapBifunctorMapHomotopy₁ e₁.homotopyHomInvId
        (e₂.hom ≫ e₂.inv) (curriedTensor A) (ComplexShape.up ℤ)).trans
      (HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K₁) e₂.homotopyHomInvId
        (curriedTensor A) (ComplexShape.up ℤ))).trans
      (Homotopy.ofEq (id_tensorHom_id K₁ K₂)))
  homotopyInvHomId := by
    rw [tensorHom_comp_tensorHom]
    exact (((HomologicalComplex.mapBifunctorMapHomotopy₁ e₁.homotopyInvHomId
        (e₂.inv ≫ e₂.hom) (curriedTensor A) (ComplexShape.up ℤ)).trans
      (HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 L₁) e₂.homotopyInvHomId
        (curriedTensor A) (ComplexShape.up ℤ))).trans
      (Homotopy.ofEq (id_tensorHom_id L₁ L₂)))

/-- The homotopy equivalences are stable under tensor products. -/
instance homotopyEquivalences_isMonoidal :
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ)).IsMonoidal := by
  apply MorphismProperty.IsMonoidal.mk'
  rintro _ _ _ _ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
  exact ⟨tensorHomotopyEquiv A e₁ e₂, rfl⟩

/-- The class of the unit complex in the homotopy category. It is an abbreviation, since it is a
value of Mathlib's functor. -/
abbrev homotopyUnit : HomotopyCategory A (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (𝟙_ (CochainComplex A ℤ))

/-- The homotopy category as a monoidal localization of the category of complexes. It is an
abbreviation, since the instances of `LocalizedMonoidal` are used. -/
abbrev HomotopyLocalized :=
  LocalizedMonoidal (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    (Iso.refl (homotopyUnit A))

/-- The homotopy category is monoidal with the tensor product of complexes. -/
@[instance_reducible]
def homotopyMonoidal : MonoidalCategory (HomotopyCategory A (ComplexShape.up ℤ)) :=
  inferInstanceAs (MonoidalCategory (HomotopyLocalized A))

/-- The homotopy category is braided if the category of complexes is. -/
@[instance_reducible]
def homotopyBraided [BraidedCategory (CochainComplex A ℤ)] :
    @BraidedCategory (HomotopyCategory A (ComplexShape.up ℤ)) _ (homotopyMonoidal A) :=
  inferInstanceAs (BraidedCategory (HomotopyLocalized A))

/-- The homotopy category is symmetric if the category of complexes is. -/
@[instance_reducible]
def homotopySymmetric [SymmetricCategory (CochainComplex A ℤ)] :
    @SymmetricCategory (HomotopyCategory A (ComplexShape.up ℤ)) _ (homotopyMonoidal A) :=
  inferInstanceAs (SymmetricCategory (HomotopyLocalized A))

attribute [local instance] homotopyMonoidal homotopyBraided homotopySymmetric

/-- The tensor product of the classes of two complexes is the class of the tensor product. It is an
abbreviation, since it is `Localization.Monoidal.μ`. -/
abbrev homotopyMu (X Y : CochainComplex A ℤ) :
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj X ⊗
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj Y ≅
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (X ⊗ Y) :=
  Localization.Monoidal.μ (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    (Iso.refl (homotopyUnit A)) X Y

/-- The isomorphism `homotopyMu` is natural in the first variable. -/
lemma homotopyMu_natural_left {X₁ X₂ : CochainComplex A ℤ} (f : X₁ ⟶ X₂)
    (Y : CochainComplex A ℤ) :
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f ▷
          (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj Y ≫
        (homotopyMu A X₂ Y).hom =
      (homotopyMu A X₁ Y).hom ≫
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (f ▷ Y) :=
  Localization.Monoidal.μ_natural_left (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    (Iso.refl (homotopyUnit A)) f Y

/-- The isomorphism `homotopyMu` is natural in the second variable. -/
lemma homotopyMu_natural_right (X : CochainComplex A ℤ) {Y₁ Y₂ : CochainComplex A ℤ}
    (g : Y₁ ⟶ Y₂) :
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj X ◁
          (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map g ≫
        (homotopyMu A X Y₂).hom =
      (homotopyMu A X Y₁).hom ≫
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (X ◁ g) :=
  Localization.Monoidal.μ_natural_right (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    (Iso.refl (homotopyUnit A)) X g

open CochainComplex.KFlatBifunctor

/-- An object of the homotopy category isomorphic to a K-flat one is K-flat. -/
instance kFlatObjects_isClosedUnderIsomorphisms :
    (kFlatObjects (curriedTensor A)).IsClosedUnderIsomorphisms where
  of_iso {_ _} e hX := by
    rw [kFlatObjects_iff] at hX ⊢
    intro G hG
    exact (acyclicPreimage (curriedTensor A) G).prop_of_iso e (hX G hG)

omit [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- The unit complex is K-flat. -/
lemma kFlat_tensorUnit : KFlat (curriedTensor A) (𝟙_ (CochainComplex A ℤ)) :=
  fun G hG n ↦ HomologicalComplex.ExactAt.of_iso (hG n) (ρ_ G).symm

omit [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- The tensor product of two K-flat complexes is K-flat. -/
lemma kFlat_tensor {K L : CochainComplex A ℤ} (hK : KFlat (curriedTensor A) K)
    (hL : KFlat (curriedTensor A) L) : KFlat (curriedTensor A) (K ⊗ L) :=
  fun G hG n ↦ HomologicalComplex.ExactAt.of_iso (hL (G ⊗ K) (hK G hG) n) (α_ G K L)

/-- If the category of complexes is braided, a K-flat complex is K-flat in the first variable. -/
lemma kFlatLeft_of_kFlat [BraidedCategory (CochainComplex A ℤ)] {K : CochainComplex A ℤ}
    (hK : KFlat (curriedTensor A) K) : KFlatLeft (curriedTensor A) K :=
  fun G hG n ↦ HomologicalComplex.ExactAt.of_iso (hK G hG n) (β_ G K)

/-- The unit of the homotopy category is K-flat. -/
instance kFlatObjects_containsUnit :
    (kFlatObjects (curriedTensor A)).ContainsUnit where
  prop_unit := kFlat_tensorUnit A

/-- The K-flat objects of the homotopy category are stable under the tensor product. -/
instance kFlatObjects_tensorLE :
    (kFlatObjects (curriedTensor A)).TensorLE (kFlatObjects (curriedTensor A))
      (kFlatObjects (curriedTensor A)) where
  prop_tensor X Y hX hY :=
    (kFlatObjects (curriedTensor A)).prop_of_iso (homotopyMu A X.as Y.as).symm
      (kFlat_tensor A hX hY)

/-- The K-flat objects of the homotopy category form a monoidal subcategory. -/
instance kFlatObjects_isMonoidal : (kFlatObjects (curriedTensor A)).IsMonoidal where

/-- The tensor product of the class of a quasi-isomorphism with a K-flat complex is a
quasi-isomorphism. -/
lemma quasiIso_whiskerRight {K₁ K₂ : CochainComplex A ℤ} (f : K₁ ⟶ K₂) (hf : QuasiIso f)
    (L : CochainComplex A ℤ) (hL : KFlat (curriedTensor A) L) :
    HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f ▷
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L) :=
  (MorphismProperty.arrow_mk_iso_iff _
    (Arrow.isoMk (homotopyMu A K₁ L) (homotopyMu A K₂ L)
      (homotopyMu_natural_left A f L).symm)).2
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
      (CochainComplex.KFlatBifunctor.quasiIso_of_kFlat (curriedTensor A) L hL f hf))

/-- The tensor product of a K-flat complex with the class of a quasi-isomorphism is a
quasi-isomorphism. -/
lemma quasiIso_whiskerLeft [BraidedCategory (CochainComplex A ℤ)] (K : CochainComplex A ℤ)
    (hK : KFlat (curriedTensor A) K)
    {L₁ L₂ : CochainComplex A ℤ} (g : L₁ ⟶ L₂) (hg : QuasiIso g) :
    HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K ◁
        (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map g) :=
  (MorphismProperty.arrow_mk_iso_iff _
    (Arrow.isoMk (homotopyMu A K L₁) (homotopyMu A K L₂)
      (homotopyMu_natural_right A K g).symm)).2
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
      (CochainComplex.KFlatBifunctor.quasiIso_of_kFlatLeft (curriedTensor A) K
        (kFlatLeft_of_kFlat A hK) g hg))

/-- In the homotopy category the tensor product of a quasi-isomorphism with a K-flat object is a
quasi-isomorphism. -/
lemma quasiIso_whiskerRight' {U₁ U₂ V : HomotopyCategory A (ComplexShape.up ℤ)} (f : U₁ ⟶ U₂)
    (hf : HomotopyCategory.quasiIso A (ComplexShape.up ℤ) f)
    (hV : kFlatObjects (curriedTensor A) V) :
    HomotopyCategory.quasiIso A (ComplexShape.up ℤ) (f ▷ V) := by
  obtain ⟨f', rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective
    (X := U₁.as) (Y := U₂.as) f
  exact quasiIso_whiskerRight A f'
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff f').1 hf) V.as hV

/-- In the homotopy category the tensor product of a K-flat object with a quasi-isomorphism is a
quasi-isomorphism. -/
lemma quasiIso_whiskerLeft' [BraidedCategory (CochainComplex A ℤ)]
    (V : HomotopyCategory A (ComplexShape.up ℤ))
    (hV : kFlatObjects (curriedTensor A) V)
    {U₁ U₂ : HomotopyCategory A (ComplexShape.up ℤ)} (g : U₁ ⟶ U₂)
    (hg : HomotopyCategory.quasiIso A (ComplexShape.up ℤ) g) :
    HomotopyCategory.quasiIso A (ComplexShape.up ℤ) (V ◁ g) := by
  obtain ⟨g', rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective
    (X := U₁.as) (Y := U₂.as) g
  exact quasiIso_whiskerLeft A V.as hV g'
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff g').1 hg)

/-- The quasi-isomorphisms between K-flat objects are stable under tensor products. -/
instance kFlatQuasiIso_isMonoidal [BraidedCategory (CochainComplex A ℤ)] :
    (kFlatQuasiIso (curriedTensor A)).IsMonoidal where
  whiskerLeft X _ _ _ hg := quasiIso_whiskerLeft' A X.1 X.2 _ hg
  whiskerRight _ hf Y := quasiIso_whiskerRight' A _ hf Y.2

section Monoidal

variable [HasDerivedCategory.{w} A] [BraidedCategory (CochainComplex A ℤ)]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    KFlat (curriedTensor A) P ∧ QuasiIso f)

/-- The derived category as a monoidal localization of the K-flat objects of the homotopy category.
It is an abbreviation, since the instances of `LocalizedMonoidal` are used. -/
abbrev DerivedLocalized :=
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  LocalizedMonoidal (kFlatQ (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
    (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _)))

include hres in
/-- The derived category is monoidal with the derived tensor product. -/
@[instance_reducible]
def derivedMonoidal : MonoidalCategory (DerivedCategory A) :=
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  inferInstanceAs (MonoidalCategory (DerivedLocalized A hres))

/-- The class of a complex in the derived category is that of its class in the homotopy category. It
is an abbreviation, since it is a component of Mathlib's isomorphism. -/
abbrev derivedQIso (K : CochainComplex A ℤ) :
    DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) ≅
      DerivedCategory.Q.obj K :=
  (DerivedCategory.quotientCompQhIso A).app K

include hres in
/-- For K-flat complexes the tensor product in the derived category is the class of the tensor
product of the complexes. -/
def derivedTensorIso {K L : CochainComplex A ℤ} (hK : KFlat (curriedTensor A) K)
    (hL : KFlat (curriedTensor A) L) :
    letI := derivedMonoidal A hres
    DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj (K ⊗ L) :=
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  letI := derivedMonoidal A hres
  ((derivedQIso A K).symm ⊗ᵢ (derivedQIso A L).symm) ≪≫
    Localization.Monoidal.μ (kFlatQ (curriedTensor A)) (kFlatQuasiIso (curriedTensor A))
      (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _)))
      ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K, hK⟩
      ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L, hL⟩ ≪≫
    (kFlatQ (curriedTensor A)).mapIso
      ((kFlatObjects (curriedTensor A)).isoMk
        (Y := ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (K ⊗ L),
          kFlat_tensor A hK hL⟩) (homotopyMu A K L)) ≪≫
    derivedQIso A (K ⊗ L)

include hres in
/-- The unit of the derived category is the class of the unit complex. -/
def derivedUnitIso :
    letI := derivedMonoidal A hres
    𝟙_ (DerivedCategory A) ≅ DerivedCategory.Q.obj (𝟙_ (CochainComplex A ℤ)) :=
  derivedQIso A (𝟙_ (CochainComplex A ℤ))

end Monoidal

section Symmetric

variable [HasDerivedCategory.{w} A] [SymmetricCategory (CochainComplex A ℤ)]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    KFlat (curriedTensor A) P ∧ QuasiIso f)

include hres in
/-- The derived category is symmetric if the category of complexes is. -/
@[instance_reducible]
def derivedSymmetric :
    @SymmetricCategory (DerivedCategory A) _ (derivedMonoidal A hres) :=
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  inferInstanceAs (SymmetricCategory (DerivedLocalized A hres))

end Symmetric

end CochainComplex.KFlatMonoidal
