/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs

/-!
# The symmetric monoidal derived category of modules

The derived category of modules over a commutative ring is symmetric monoidal with the derived
tensor product. On K-flat complexes the associator and the braiding are those of complexes.

## Main results

* `DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory`: the statement above.

## Implementation notes

The laws are checked on K-flat complexes that represent the objects.

## References

* [Stacks Project, Tag 0FNQ](https://stacks.math.columbia.edu/tag/0FNQ)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace DerivedCategory.Invertible

attribute [local instance] HasDerivedCategory.standard

/-- A morphism between tensor products of complexes that has the Koszul signs on the summands is
unique. -/
theorem isKoszulSwap_unique {R : Type u} [CommRing R]
    (K L : CochainComplex (ModuleCat.{u} R) ℤ)
    {f g : (K ⊗ L) ⟶ (L ⊗ K)}
    (hf : CochainComplex.DerivedTensor.IsKoszulSwap K L f)
    (hg : CochainComplex.DerivedTensor.IsKoszulSwap K L g) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [hf p q n h, hg p q n h]

/-- The unit complex is K-flat. -/
private theorem kFlat_unit {R : Type u} [CommRing R] :
    (𝟙_ (CochainComplex (ModuleCat.{u} R) ℤ)).KFlat := by
  intro M hM
  exact HomologicalComplex.Acyclic.of_iso (rightUnitor M).symm hM

/-- On K-flat complexes the derived braiding is the braiding of complexes. -/
theorem braiding_comparison (R : Type u) [CommRing R] :
    let T := CochainComplex.DerivedTensor.canonicalSymmetricDerivedTensorProduct R
    ∀ (K L : CochainComplex (ModuleCat.{u} R) ℤ)
      (hK : K.KFlat) (hL : L.KFlat),
      (T.braiding.iso.hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
        (T.tensorProduct.comparison L K hL hK).hom =
      (T.tensorProduct.comparison K L hK hL).hom ≫
        DerivedCategory.Q.map
          ((TotalTensorComplex.cochainComplex_symmetricMonoidalCategory
            R).choose.toBraidedCategory.braiding K L).hom := by
  intro T K L hK hL
  obtain ⟨f, hf, hQf⟩ := T.braiding.isKoszul K L hK hL
  let sC := (TotalTensorComplex.cochainComplex_symmetricMonoidalCategory R).choose
  have hβ : CochainComplex.DerivedTensor.IsKoszulSwap K L
      (sC.toBraidedCategory.braiding K L).hom :=
    (TotalTensorComplex.cochainComplex_symmetricMonoidalCategory R).choose_spec K L
  rw [isKoszulSwap_unique K L hf hβ] at hQf
  rw [← cancel_epi (T.tensorProduct.comparison K L hK hL).inv]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hQf.symm

/-- On a K-flat complex the left unitor is the derived braiding followed by the right unitor. -/
private theorem leftUnitor_comparison (R : Type u) [CommRing R]
    (L : CochainComplex (ModuleCat.{u} R) ℤ) (hL : L.KFlat) :
    let T := CochainComplex.DerivedTensor.canonicalSymmetricDerivedTensorProduct R
    let U : CochainComplex (ModuleCat.{u} R) ℤ := 𝟙_ _
    (T.tensorProduct.comparison U L kFlat_unit hL).hom ≫
      DerivedCategory.Q.map (leftUnitor L).hom =
    ((T.braiding.iso.app (DerivedCategory.Q.obj U)).app (DerivedCategory.Q.obj L)).hom ≫
      T.tensorProduct.rightUnitor.hom.app (DerivedCategory.Q.obj L) := by
  intro T U
  let := (TotalTensorComplex.cochainComplex_symmetricMonoidalCategory R).choose
  calc
    (T.tensorProduct.comparison U L kFlat_unit hL).hom ≫
        DerivedCategory.Q.map (leftUnitor L).hom =
      (T.tensorProduct.comparison U L kFlat_unit hL).hom ≫
        DerivedCategory.Q.map ((β_ U L).hom ≫ (rightUnitor L).hom) := by
          rw [braiding_rightUnitor]
    _ = ((T.braiding.iso.app (DerivedCategory.Q.obj U)).app (DerivedCategory.Q.obj L)).hom ≫
      T.tensorProduct.rightUnitor.hom.app (DerivedCategory.Q.obj L) := by
        rw [Functor.map_comp, ← Category.assoc, ← braiding_comparison R U L kFlat_unit hL,
          Category.assoc, T.tensorProduct.rightUnitor_comparison L hL kFlat_unit]
        simp only [Iso.app_hom]
        dsimp only [T]

/-- The derived tensor product with its unit, associator and unitors. It is an abbreviation, since
it is used as an instance. -/
private abbrev derivedMonoidalStruct (R : Type u) [CommRing R] :
    MonoidalCategoryStruct (DerivedCategory (ModuleCat.{u} R)) := by
  let T := CochainComplex.DerivedTensor.canonicalSymmetricDerivedTensorProduct R
  let unit := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)
  let a := (CochainComplex.DerivedTensor.derivedTensorProduct_associator R).choose
  exact
    { tensorObj := fun K L ↦ (T.tensorProduct.tensor.obj K).obj L
      whiskerLeft := fun K _ _ g ↦ (T.tensorProduct.tensor.obj K).map g
      whiskerRight := fun f L ↦ (T.tensorProduct.tensor.map f).app L
      tensorHom := fun f g ↦ (T.tensorProduct.tensor.map f).app _ ≫
        (T.tensorProduct.tensor.obj _).map g
      tensorUnit := unit
      associator := a
      rightUnitor := fun K ↦ T.tensorProduct.rightUnitor.app K
      leftUnitor := fun K ↦ ((T.braiding.iso.app unit).app K) ≪≫
        T.tensorProduct.rightUnitor.app K }

section Coherence

variable {R : Type u} [CommRing R]

/-- The complexes of modules. It is an abbreviation, since it is a type of Mathlib. -/
private abbrev Complex (R : Type u) [CommRing R] :=
  CochainComplex (ModuleCat.{u} R) ℤ

local notation "D" => DCAG.TorAmplitudeTriangle.DerivedCat R
local notation "C" => Complex R
local notation "Q" => (DerivedCategory.Q : C ⥤ D)
local notation "T" => CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R

attribute [local instance] derivedMonoidalStruct

/-- The tensor product preserves identities. -/
private theorem tensor_id (X Y : D) : (𝟙 X) ⊗ₘ (𝟙 Y) = 𝟙 (X ⊗ Y) := by
  change ((T).tensor.map (𝟙 X)).app Y ≫ ((T).tensor.obj X).map (𝟙 Y) =
    𝟙 (((T).tensor.obj X).obj Y)
  simp

/-- The tensor product preserves composites. -/
private theorem tensor_comp {X Y Z X' Y' Z' : D}
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : Y ⟶ Z) (k : Y' ⟶ Z') :
    (f ⊗ₘ g) ≫ (h ⊗ₘ k) = (f ≫ h) ⊗ₘ (g ≫ k) :=
  ((Functor.uncurry.obj (T).tensor).map_comp
    (X := (X, X')) (Y := (Y, Y')) (Z := (Z, Z')) (f, g) (h, k)).symm

/-- The tensor product with an identity on the left. -/
private theorem tensor_id_left (X : D) {Y Z : D} (f : Y ⟶ Z) :
    (𝟙 X) ⊗ₘ f = X ◁ f := by
  change ((T).tensor.map (𝟙 X)).app Y ≫ ((T).tensor.obj X).map f =
    ((T).tensor.obj X).map f
  simp

/-- The tensor product with an identity on the right. -/
private theorem tensor_id_right {X Y : D} (f : X ⟶ Y) (Z : D) :
    f ⊗ₘ (𝟙 Z) = f ▷ Z := by
  change ((T).tensor.map f).app Z ≫ ((T).tensor.obj Y).map (𝟙 Z) =
    ((T).tensor.map f).app Z
  simp

/-- The associator is natural. -/
private theorem assoc_naturality {X Y Z X' Y' Z' : D}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ X' Y' Z').hom =
      (α_ X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  simpa only [tensorHom, MonoidalCategory.associator, tensorObj, derivedMonoidalStruct,
    Category.assoc] using
    (CochainComplex.DerivedTensor.derivedTensorProduct_associator R).choose_spec.1 f g h

/-- The braiding of the derived tensor product. It is an abbreviation, since it is a component of an
isomorphism of functors. -/
private abbrev swap (X Y : D) : X ⊗ Y ≅ Y ⊗ X :=
  (((CochainComplex.DerivedTensor.canonicalSymmetricDerivedTensorProduct
    R).braiding.iso.app X).app Y)

/-- The braiding is natural. -/
private theorem swap_naturality {X Y X' Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (swap X' Y').hom = (swap X Y).hom ≫ (g ⊗ₘ f) := by
  let b := (CochainComplex.DerivedTensor.canonicalSymmetricDerivedTensorProduct
    R).braiding.iso.hom
  change (((T).tensor.map f).app Y ≫ ((T).tensor.obj X').map g) ≫ (b.app X').app Y' =
    (b.app X).app Y ≫ (((T).tensor.map g).app X ≫ ((T).tensor.obj Y').map f)
  simp only [Category.assoc]
  rw [← Category.assoc, Category.assoc, (b.app X').naturality g]
  have hn := congrArg (fun t ↦ t.app Y) (b.naturality f)
  change ((T).tensor.map f).app Y ≫ (b.app X').app Y =
    (b.app X).app Y ≫ ((T).tensor.obj Y).map f at hn
  rw [← Category.assoc, ← Category.assoc, hn]
  change ((b.app X).app Y ≫ ((T).tensor.obj Y).map f) ≫
      ((T).tensor.map g).app X' =
    ((b.app X).app Y ≫ ((T).tensor.map g).app X) ≫ ((T).tensor.obj Y').map f
  simpa only [Category.assoc] using
    congrArg (fun t ↦ (b.app X).app Y ≫ t) (((T).tensor.map g).naturality f)

/-- The right unitor is natural. -/
private theorem right_naturality {X Y : D} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ D)) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  rw [tensor_id_right]
  exact (T).rightUnitor.hom.naturality f

/-- The left unitor is natural. -/
private theorem left_naturality {X Y : D} (f : X ⟶ Y) :
    (𝟙 (𝟙_ D) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  change (𝟙 (𝟙_ D) ⊗ₘ f) ≫ ((swap (𝟙_ D) Y).hom ≫ (ρ_ Y).hom) =
    ((swap (𝟙_ D) X).hom ≫ (ρ_ X).hom) ≫ f
  rw [← Category.assoc, swap_naturality, Category.assoc, right_naturality, Category.assoc]

/-- A K-flat complex with an isomorphism from an object of the derived category to its class. -/
private structure Representative (X : D) where
  complex : C
  flat : complex.KFlat
  iso : X ≅ (Q).obj complex

/-- Every object of the derived category has a K-flat representative. -/
private def representative (X : D) : Representative X := by
  let h := CochainComplex.KFlat.exists_kFlat_representative (R := R) X
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.some.symm⟩

/-- The tensor product of two representatives. It is an abbreviation, so that its complex is seen.
-/
private abbrev Representative.tensor {X Y : D} (A : Representative X) (B : Representative Y) :
    Representative (X ⊗ Y) where
  complex := A.complex ⊗ B.complex
  flat := CochainComplex.KFlat.tensor R _ _ A.flat B.flat
  iso := (Functor.uncurry.obj (T).tensor).mapIso (A.iso.prod B.iso) ≪≫
    (T).comparison _ _ A.flat B.flat

/-- The unit complex as a representative of the unit. It is an abbreviation, so that its complex is
seen. -/
private abbrev unitRepresentative : Representative (𝟙_ D) where
  complex := 𝟙_ C
  flat := kFlat_unit
  iso := Iso.refl _

/-- The isomorphism of a tensor product of representatives. -/
private theorem Representative.tensor_hom {X Y : D}
    (A : Representative X) (B : Representative Y) :
    (A.tensor B).iso.hom = (A.iso.hom ⊗ₘ B.iso.hom) ≫
      ((T).comparison _ _ A.flat B.flat).hom := rfl

/-- A morphism of the derived category is the class of a morphism of the representatives. -/
private def Represents {X Y : D} (A : Representative X) (B : Representative Y)
    (f : X ⟶ Y) (g : A.complex ⟶ B.complex) : Prop :=
  f ≫ B.iso.hom = A.iso.hom ≫ (Q).map g

/-- The identity represents the identity. -/
private theorem Represents.id {X : D} (A : Representative X) :
    Represents A A (𝟙 X) (𝟙 A.complex) := by
  simp [Represents]

/-- The composite represents the composite. -/
private theorem Represents.comp {X Y Z : D} {A : Representative X}
    {B : Representative Y} {E : Representative Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : A.complex ⟶ B.complex} {g' : B.complex ⟶ E.complex}
    (hf : Represents A B f f') (hg : Represents B E g g') :
    Represents A E (f ≫ g) (f' ≫ g') := by
  dsimp [Represents] at *
  rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, (Q).map_comp]

/-- Two morphisms represented by the same morphism of complexes are equal. -/
private theorem Represents.eq {X Y : D} {A : Representative X} {B : Representative Y}
    {f g : X ⟶ Y} {f' g' : A.complex ⟶ B.complex}
    (hf : Represents A B f f') (hg : Represents A B g g') (h : f' = g') : f = g := by
  subst h
  exact (cancel_mono B.iso.hom).1 (hf.trans hg.symm)

/-- The tensor product represents the tensor product. -/
private theorem Represents.tensor {X Y X' Y' : D}
    {A : Representative X} {B : Representative Y}
    {A' : Representative X'} {B' : Representative Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'}
    {f' : A.complex ⟶ A'.complex} {g' : B.complex ⟶ B'.complex}
    (hf : Represents A A' f f') (hg : Represents B B' g g') :
    Represents (A.tensor B) (A'.tensor B') (f ⊗ₘ g) (f' ⊗ₘ g') := by
  change f ≫ A'.iso.hom = A.iso.hom ≫ (Q).map f' at hf
  change g ≫ B'.iso.hom = B.iso.hom ≫ (Q).map g' at hg
  rw [Represents, Representative.tensor_hom, Representative.tensor_hom, ← Category.assoc,
    tensor_comp, hf, hg, ← tensor_comp, Category.assoc, Category.assoc]
  congr 1
  simpa only [tensorHom, derivedMonoidalStruct, Category.assoc] using
    (T).comparison_naturality f' g' A.flat A'.flat B.flat B'.flat

/-- A tensor product with a composite on the right. -/
private theorem tensor_comp_right {X X' Y Y' Y'' : D}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    f ⊗ₘ (g ≫ h) = (f ⊗ₘ g) ≫ (𝟙 X' ⊗ₘ h) := by
  rw [tensor_comp, Category.comp_id]

/-- A tensor product with a composite on the left. -/
private theorem tensor_comp_left {X X' X'' Y Y' : D}
    (f : X ⟶ X') (g : X' ⟶ X'') (h : Y ⟶ Y') :
    (f ≫ g) ⊗ₘ h = (f ⊗ₘ h) ≫ (g ⊗ₘ 𝟙 Y') := by
  rw [tensor_comp, Category.comp_id]

/-- The associator of complexes represents the associator. -/
private theorem Represents.associator {X Y Z : D}
    (A : Representative X) (B : Representative Y) (E : Representative Z) :
    Represents ((A.tensor B).tensor E) (A.tensor (B.tensor E))
      (α_ X Y Z).hom (α_ A.complex B.complex E.complex).hom := by
  rw [Represents, Representative.tensor_hom, Representative.tensor_hom,
    Representative.tensor_hom, Representative.tensor_hom]
  simp only [tensor_comp_left, tensor_comp_right, Category.assoc]
  rw [← reassoc_of% (assoc_naturality A.iso.hom B.iso.hom E.iso.hom)]
  congr 1
  simp only [tensor_id_left, tensor_id_right]
  exact (CochainComplex.DerivedTensor.derivedTensorProduct_associator R).choose_spec.2
      A.complex B.complex E.complex A.flat B.flat E.flat

/-- The right unitor of complexes represents the right unitor. -/
private theorem Represents.rightUnitor {X : D} (A : Representative X) :
    Represents (A.tensor unitRepresentative) A (ρ_ X).hom (ρ_ A.complex).hom := by
  change (ρ_ X).hom ≫ A.iso.hom =
    ((A.iso.hom ⊗ₘ 𝟙 (𝟙_ D)) ≫
      ((T).comparison A.complex (𝟙_ C) A.flat kFlat_unit).hom) ≫
        (Q).map (ρ_ A.complex).hom
  rw [Category.assoc, (T).rightUnitor_comparison]
  exact (right_naturality A.iso.hom).symm

/-- The left unitor of complexes represents the left unitor. -/
private theorem Represents.leftUnitor {X : D} (A : Representative X) :
    Represents (unitRepresentative.tensor A) A (λ_ X).hom (λ_ A.complex).hom := by
  change (λ_ X).hom ≫ A.iso.hom =
    ((𝟙 (𝟙_ D) ⊗ₘ A.iso.hom) ≫
      ((T).comparison (𝟙_ C) A.complex kFlat_unit A.flat).hom) ≫
        (Q).map (λ_ A.complex).hom
  rw [Category.assoc, leftUnitor_comparison]
  exact (left_naturality A.iso.hom).symm

/-- The braiding of complexes represents the braiding. -/
private theorem Represents.braiding {X Y : D} (A : Representative X) (B : Representative Y) :
    let := (TotalTensorComplex.cochainComplex_symmetricMonoidalCategory R).choose
    Represents (A.tensor B) (B.tensor A) (swap X Y).hom (β_ A.complex B.complex).hom := by
  dsimp only [Represents]
  rw [Representative.tensor_hom, Representative.tensor_hom]
  rw [← reassoc_of% (swap_naturality A.iso.hom B.iso.hom), Category.assoc]
  congr 1
  exact braiding_comparison R A.complex B.complex A.flat B.flat

/-- The inverse represents the inverse. -/
private theorem Represents.inv {X Y : D} {A : Representative X} {B : Representative Y}
    (f : X ≅ Y) (g : A.complex ≅ B.complex)
    (h : Represents A B f.hom g.hom) : Represents B A f.inv g.inv := by
  dsimp only [Represents] at *
  apply (cancel_epi f.hom).1
  simp only [← Category.assoc, h]
  simp only [Category.assoc, ← (Q).map_comp, Iso.hom_inv_id, (Q).map_id,
    Category.comp_id, Category.id_comp]

/-- The inverse associator of complexes represents the inverse associator. -/
private theorem Represents.associator_inv {X Y Z : D}
    (A : Representative X) (B : Representative Y) (E : Representative Z) :
    Represents (A.tensor (B.tensor E)) ((A.tensor B).tensor E)
      (α_ X Y Z).inv (α_ A.complex B.complex E.complex).inv :=
  Represents.inv (A := (A.tensor B).tensor E) (B := A.tensor (B.tensor E))
    (α_ X Y Z) (α_ A.complex B.complex E.complex) (Represents.associator A B E)

/-- The pentagon commutes. -/
private theorem derived_pentagon (W X Y Z : D) :
    ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫
        (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom := by
  let A := representative W
  let B := representative X
  let E := representative Y
  let F := representative Z
  apply Represents.eq
    (((Represents.associator A B E).tensor (Represents.id F)).comp
      ((Represents.associator A (B.tensor E) F).comp
        ((Represents.id A).tensor (Represents.associator B E F))))
    ((Represents.associator (A.tensor B) E F).comp
      (Represents.associator A B (E.tensor F)))
  simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
    MonoidalCategory.pentagon A.complex B.complex E.complex F.complex

/-- The triangle commutes. -/
private theorem derived_triangle (X Y : D) :
    (α_ X (𝟙_ D) Y).hom ≫ (𝟙 X ⊗ₘ (λ_ Y).hom) = (ρ_ X).hom ⊗ₘ 𝟙 Y := by
  let A := representative X
  let B := representative Y
  apply Represents.eq
    ((Represents.associator A unitRepresentative B).comp
      ((Represents.id A).tensor (Represents.leftUnitor B)))
    ((Represents.rightUnitor A).tensor (Represents.id B))
  simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
    MonoidalCategory.triangle A.complex B.complex

/-- The derived category is monoidal. -/
@[instance_reducible]
private def derivedMonoidalCategory : MonoidalCategory D :=
  MonoidalCategory.ofTensorHom
    tensor_id tensor_id_left tensor_id_right tensor_comp assoc_naturality
    left_naturality right_naturality derived_pentagon derived_triangle

/-- The first hexagon commutes. -/
private theorem derived_hexagon_forward (X Y Z : D) :
    (α_ X Y Z).hom ≫ (swap X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((swap X Y).hom ⊗ₘ 𝟙 Z) ≫ (α_ Y X Z).hom ≫ (𝟙 Y ⊗ₘ (swap X Z).hom) := by
  let := (TotalTensorComplex.cochainComplex_symmetricMonoidalCategory R).choose
  let A := representative X
  let B := representative Y
  let E := representative Z
  apply Represents.eq
    ((Represents.associator A B E).comp
      ((Represents.braiding A (B.tensor E)).comp (Represents.associator B E A)))
    (((Represents.braiding A B).tensor (Represents.id E)).comp
      ((Represents.associator B A E).comp
        ((Represents.id B).tensor (Represents.braiding A E))))
  simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
    BraidedCategory.hexagon_forward A.complex B.complex E.complex

/-- The second hexagon commutes. -/
private theorem derived_hexagon_reverse (X Y Z : D) :
    (α_ X Y Z).inv ≫ (swap (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      (𝟙 X ⊗ₘ (swap Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((swap X Z).hom ⊗ₘ 𝟙 Y) := by
  let := (TotalTensorComplex.cochainComplex_symmetricMonoidalCategory R).choose
  let A := representative X
  let B := representative Y
  let E := representative Z
  apply Represents.eq
    ((Represents.associator_inv A B E).comp
      ((Represents.braiding (A.tensor B) E).comp (Represents.associator_inv E A B)))
    (((Represents.id A).tensor (Represents.braiding B E)).comp
      ((Represents.associator_inv A E B).comp ((Represents.braiding A E).tensor (Represents.id B))))
  simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
    BraidedCategory.hexagon_reverse A.complex B.complex E.complex

/-- The square of the braiding is the identity. -/
private theorem derived_symmetry (X Y : D) :
    (swap X Y).hom ≫ (swap Y X).hom = 𝟙 (X ⊗ Y) := by
  let := (TotalTensorComplex.cochainComplex_symmetricMonoidalCategory R).choose
  let A := representative X
  let B := representative Y
  exact ((Represents.braiding A B).comp (Represents.braiding B A)).eq
    (Represents.id (A.tensor B)) (SymmetricCategory.symmetry A.complex B.complex)

/-- The derived category is symmetric. -/
@[instance_reducible]
private def derivedSymmetricCategory :
    letI := derivedMonoidalCategory (R := R)
    SymmetricCategory D := by
  letI := derivedMonoidalCategory (R := R)
  exact
    { braiding := swap
      braiding_naturality_right := fun X _ _ f ↦ by
        simpa only [tensor_id_left, tensor_id_right] using swap_naturality (𝟙 X) f
      braiding_naturality_left := fun f Z ↦ by
        simpa only [tensor_id_left, tensor_id_right] using swap_naturality f (𝟙 Z)
      hexagon_forward := fun X Y Z ↦ by
        simpa only [tensor_id_left, tensor_id_right] using derived_hexagon_forward X Y Z
      hexagon_reverse := fun X Y Z ↦ by
        simpa only [tensor_id_left, tensor_id_right] using derived_hexagon_reverse X Y Z
      symmetry := derived_symmetry }

end Coherence

/-- The derived category of modules over a commutative ring is symmetric monoidal with the derived
tensor product. On K-flat complexes its associator is that of complexes, and its braiding is the one
with the Koszul signs. -/
@[stacks 0FNQ]
theorem derivedCategory_symmetricMonoidalCategory (R : Type u) [CommRing R] :
    let D := DerivedCategory (ModuleCat.{u} R)
    let C := CochainComplex (ModuleCat.{u} R) ℤ
    let Q := DerivedCategory.Q (C := ModuleCat.{u} R)
    let T := CochainComplex.DerivedTensor.canonicalSymmetricDerivedTensorProduct R
    ∃ m : MonoidalCategory D,
      letI := m
      ∃ s : SymmetricCategory D,
        letI := s
        ∃ e : curriedTensor D ≅ T.tensorProduct.tensor,
          (∀ K L : D,
              (β_ K L).hom ≫ ((e.app L).app K).hom =
                ((e.app K).app L).hom ≫ ((T.braiding.iso.app K).app L).hom) ∧
            ∀ (K L M : C) (hK : K.KFlat) (hL : L.KFlat) (hM : M.KFlat)
                (hKL : (K ⊗ L).KFlat) (hLM : (L ⊗ M).KFlat),
              let comparison : ∀ (A B : C), A.KFlat → B.KFlat →
                  (Q.obj A ⊗ Q.obj B ⟶ Q.obj (A ⊗ B)) :=
                fun A B hA hB ↦
                  ((e.app (Q.obj A)).app (Q.obj B)).hom ≫
                    (T.tensorProduct.comparison A B hA hB).hom
              (α_ (Q.obj K) (Q.obj L) (Q.obj M)).hom ≫
                    (Q.obj K ◁ comparison L M hL hM) ≫
                    comparison K (L ⊗ M) hK hLM =
                ((comparison K L hK hL :
                    Q.obj K ⊗ Q.obj L ⟶ Q.obj (K ⊗ L)) ▷ Q.obj M) ≫
                  comparison (K ⊗ L) M hKL hM ≫
                  Q.map (HomologicalComplex.associator K L M).hom := by
  intro D C Q T
  let := derivedMonoidalCategory (R := R)
  let := derivedSymmetricCategory (R := R)
  refine ⟨derivedMonoidalCategory, derivedSymmetricCategory, Iso.refl _, ?_, ?_⟩
  · intro K L
    change (swap K L).hom ≫ 𝟙 _ = 𝟙 _ ≫ (swap K L).hom
    simp
  · intro K L M hK hL hM hKL hLM
    change (α_ (Q.obj K) (Q.obj L) (Q.obj M)).hom ≫
        (Q.obj K ◁ (𝟙 _ ≫ (T.tensorProduct.comparison L M hL hM).hom)) ≫
        (𝟙 _ ≫ (T.tensorProduct.comparison K (L ⊗ M) hK hLM).hom) =
      ((𝟙 _ ≫ (T.tensorProduct.comparison K L hK hL).hom) ▷ Q.obj M) ≫
        (𝟙 _ ≫ (T.tensorProduct.comparison (K ⊗ L) M hKL hM).hom) ≫
        Q.map (HomologicalComplex.associator K L M).hom
    simp only [Category.id_comp]
    exact (CochainComplex.DerivedTensor.derivedTensorProduct_associator R).choose_spec.2
      K L M hK hL hM

end DerivedCategory.Invertible
