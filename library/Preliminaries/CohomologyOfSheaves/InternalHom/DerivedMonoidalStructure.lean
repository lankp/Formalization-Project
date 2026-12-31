/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedMonoidalStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOnSites.DerivedTensor.OnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove

/-!
# The derived category of a ringed space is symmetric monoidal

Let `(X, O_X)` be a ringed space. The derived category `D(O_X)` is symmetric monoidal with the
derived tensor product and the structure sheaf in degree zero as unit. On K-flat complexes its
constraints are those of complexes. For a monoidal abelian category `A` with K-flat resolutions, the
K-flat complexes form a monoidal subcategory of the complexes, and the functor from it to `D(A)` is
braided monoidal.

## Main definitions

* `CategoryTheory.ObjectProperty.liftCoreMonoidal`: a monoidal functor with values in a full
  monoidal subcategory is monoidal as a functor to the subcategory.
* `DCAG.Cohomology.MonoidalDerived.SymmetricMonoidalDerivedCategory`: a symmetric monoidal structure
  on the derived category with these properties.
* `DCAG.Cohomology.MonoidalDerived.symmetricMonoidalDerivedCategory`: the structure on `D(O_X)`.
* `DCAG.Cohomology.MonoidalDerived.derivedCategoryMonoidalCategory`: its monoidal structure.

## Main results

* `CochainComplex.KFlatMonoidal.associator_derivedTensorIso`,
  `CochainComplex.KFlatMonoidal.braiding_derivedTensorIso`,
  `CochainComplex.KFlatMonoidal.rightUnitor_derivedTensorIso`,
  `CochainComplex.KFlatMonoidal.leftUnitor_derivedTensorIso`: the constraints of `D(A)` on K-flat
  complexes.

## References

* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Localization
open AlgebraicGeometry

universe w v u d

namespace CategoryTheory.ObjectProperty

variable {C : Type*} {D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D]
  (P : ObjectProperty D) [P.IsMonoidal] (F : C ⥤ D) (h : ∀ X, P (F.obj X))

section
variable [F.Monoidal]

/-- A monoidal functor taking values in a full monoidal subcategory is monoidal as a functor
into that subcategory: the unit and the tensorator are those of `F`, and every axiom is the
corresponding axiom of `F`, the structure of a full monoidal subcategory being that of the
ambient category. -/
def liftCoreMonoidal : (P.lift F h).CoreMonoidal where
  εIso := P.isoMk (Functor.Monoidal.εIso F)
  μIso X Y := P.isoMk (Functor.Monoidal.μIso F X Y)
  μIso_hom_natural_left f X' := by apply P.hom_ext; simp
  μIso_hom_natural_right X' f := by apply P.hom_ext; simp
  associativity X Y Z := by apply P.hom_ext; simp
  left_unitality X := by apply P.hom_ext; simp
  right_unitality X := by apply P.hom_ext; simp

/-- The lift of a monoidal functor into a full monoidal subcategory is monoidal, with the
structure `liftCoreMonoidal`. -/
instance liftMonoidal : (P.lift F h).Monoidal := (liftCoreMonoidal P F h).toMonoidal

/-- The tensorator of the lift is that of `F`. -/
@[simp] lemma lift_mu_hom (X Y : C) :
    (Functor.LaxMonoidal.μ (P.lift F h) X Y).hom = Functor.LaxMonoidal.μ F X Y := rfl

end

omit [MonoidalCategory C] [MonoidalCategory D] [P.IsMonoidal] in
/-- An isomorphism of a full subcategory is the underlying isomorphism. -/
@[simp] lemma isoMk_hom_hom {X Y : P.FullSubcategory} (e : X.obj ≅ Y.obj) :
    (P.isoMk e).hom.hom = e.hom := rfl

/-- A braided monoidal functor taking values in a full monoidal subcategory is braided as a
functor into that subcategory. -/
instance liftLaxBraided [BraidedCategory C] [BraidedCategory D] [F.Braided] :
    (P.lift F h).LaxBraided where
  braided X Y := P.hom_ext (Functor.LaxBraided.braided (F := F) X Y)

end CategoryTheory.ObjectProperty

namespace CochainComplex.KFlatMonoidal

open CochainComplex.KFlatBifunctor

variable (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ A, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

attribute [local instance] homotopyMonoidal homotopyBraided homotopySymmetric

/-! ### The K-flat complexes are a full monoidal subcategory of `Comp(A)` -/

/-- The unit of `Comp(A)` is K-flat. -/
instance kFlatComplexes_containsUnit :
    (kFlatComplexes (curriedTensor A)).ContainsUnit where
  prop_unit := kFlat_tensorUnit A

/-- The K-flat complexes are stable under the tensor product of `Comp(A)`. -/
instance kFlatComplexes_tensorLE :
    (kFlatComplexes (curriedTensor A)).TensorLE
      (kFlatComplexes (curriedTensor A)) (kFlatComplexes (curriedTensor A)) where
  prop_tensor _ _ hX hY := kFlat_tensor A hX hY

/-- The K-flat complexes form a monoidal subcategory of the complexes. -/
instance kFlatComplexes_isMonoidal : (kFlatComplexes (curriedTensor A)).IsMonoidal where

section
variable [SymmetricCategory (CochainComplex A ℤ)]

/-- `Comp(A)` to `K(A)` is monoidal, read at `K(A)` rather than at the type synonym carrying
the localized structure. -/
instance quotientMonoidal :
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)).Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    (Iso.refl (homotopyUnit A))).Monoidal

/-- `Comp(A)` to `K(A)` is braided. -/
instance quotientBraided :
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)).Braided :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    (Iso.refl (homotopyUnit A))).Braided

/-- The K-flat complexes, sent to the K-flat objects of `K(A)`.  K-flatness of an object of
`K(A)` is K-flatness of the underlying complex, so no condition is checked. -/
def toKFlatObjects :
    (kFlatComplexes (curriedTensor A)).FullSubcategory ⥤
      (kFlatObjects (curriedTensor A)).FullSubcategory :=
  (kFlatObjects (curriedTensor A)).lift
    ((kFlatComplexes (curriedTensor A)).ι ⋙
      HomotopyCategory.quotient A (ComplexShape.up ℤ)) (fun X ↦ X.property)

/-- `toKFlatObjects` is monoidal, with the structure of the quotient functor `Comp(A) ⥤ K(A)`. -/
instance toKFlatObjectsMonoidal : (toKFlatObjects A).Monoidal :=
  ObjectProperty.liftMonoidal _ _ _

/-- `toKFlatObjects` is lax braided, as the quotient functor `Comp(A) ⥤ K(A)` is braided. -/
instance toKFlatObjectsLaxBraided : (toKFlatObjects A).LaxBraided :=
  ObjectProperty.liftLaxBraided _ _ _

/-- The tensorator of `toKFlatObjects` is the comparison `homotopyMu` of the first
localization. -/
@[simp] lemma mu_toKFlatObjects_hom
    (K L : (kFlatComplexes (curriedTensor A)).FullSubcategory) :
    (Functor.LaxMonoidal.μ (toKFlatObjects A) K L).hom =
      (homotopyMu A K.obj L.obj).hom := by
  have h1 : (Functor.LaxMonoidal.μ (toKFlatObjects A) K L).hom =
      Functor.LaxMonoidal.μ ((kFlatComplexes (curriedTensor A)).ι ⋙
        HomotopyCategory.quotient A (ComplexShape.up ℤ)) K L := rfl
  exact h1.trans ((Functor.LaxMonoidal.comp_μ _ _ _ _).trans ((whisker_eq _
    ((congrArg _ (ObjectProperty.ι_μ _ _ _)).trans (CategoryTheory.Functor.map_id _ _))).trans
      (Category.comp_id _)))

/-- The unit constraint of `toKFlatObjects` is the identity. -/
@[simp] lemma epsilon_toKFlatObjects_hom :
    (Functor.LaxMonoidal.ε (toKFlatObjects A)).hom = 𝟙 _ := by
  have h1 : (Functor.LaxMonoidal.ε (toKFlatObjects A)).hom =
      Functor.LaxMonoidal.ε ((kFlatComplexes (curriedTensor A)).ι ⋙
        HomotopyCategory.quotient A (ComplexShape.up ℤ)) := rfl
  exact h1.trans ((Functor.LaxMonoidal.comp_ε _ _).trans ((whisker_eq _
    ((congrArg _ (ObjectProperty.ι_ε _)).trans (CategoryTheory.Functor.map_id _ _))).trans
      (Category.comp_id _)))

/-- `epsilon_toKFlatObjects_hom` read in the full subcategory of K-flat objects. -/
@[simp] lemma epsilon_toKFlatObjects :
    Functor.LaxMonoidal.ε (toKFlatObjects A) = 𝟙 _ :=
  (kFlatObjects (curriedTensor A)).hom_ext (epsilon_toKFlatObjects_hom A)

/-! ### The K-flat complexes map to `D(A)` by a braided monoidal functor -/

section
variable [HasDerivedCategory.{w} A]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P ∧ QuasiIso f)

/-- The K-flat complexes to `D(A)`, through the K-flat objects of `K(A)`. -/
def kFlatToDerivedFunctor :
    (kFlatComplexes (curriedTensor A)).FullSubcategory ⥤ DerivedCategory A :=
  toKFlatObjects A ⋙ kFlatQ (curriedTensor A)

/-- `DerivedCategory.Q` restricted to the K-flat complexes. -/
def kFlatQRestriction :
    (kFlatComplexes (curriedTensor A)).FullSubcategory ⥤ DerivedCategory A :=
  (kFlatComplexes (curriedTensor A)).ι ⋙ DerivedCategory.Q

/-- The two routes from a K-flat complex to `D(A)` agree: passing through the homotopy
category is `derivedQIso`, naturally in the complex. -/
def kFlatToDerivedFunctorIso : kFlatToDerivedFunctor A ≅ kFlatQRestriction A :=
  NatIso.ofComponents (fun K ↦ derivedQIso A K.obj)
    (fun _ ↦ (DerivedCategory.quotientCompQhIso A).hom.naturality _)

/-- The localization of the K-flat objects of `K(A)` at the quasi-isomorphisms is monoidal. -/
@[instance_reducible]
def kFlatQMonoidal :
    letI := derivedMonoidal A hres
    (kFlatQ (curriedTensor A)).Monoidal :=
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  letI := derivedMonoidal A hres
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor A))
    (kFlatQuasiIso (curriedTensor A))
    (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _)))).Monoidal

/-- That localization is braided as well. -/
@[instance_reducible]
def kFlatQLaxBraided :
    letI := derivedMonoidal A hres
    letI := derivedSymmetric A hres
    letI := kFlatQMonoidal A hres
    (kFlatQ (curriedTensor A)).LaxBraided :=
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  letI := derivedMonoidal A hres
  letI := derivedSymmetric A hres
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor A))
    (kFlatQuasiIso (curriedTensor A))
    (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _)))).LaxBraided

/-- The composite of the two localizations is monoidal. -/
@[instance_reducible]
def kFlatToDerivedMonoidal :
    letI := derivedMonoidal A hres
    (kFlatToDerivedFunctor A).Monoidal :=
  letI := derivedMonoidal A hres
  letI := kFlatQMonoidal A hres
  inferInstanceAs (toKFlatObjects A ⋙ kFlatQ (curriedTensor A)).Monoidal

/-- The composite of the two localizations is braided. -/
@[instance_reducible]
def kFlatToDerivedLaxBraided :
    letI := derivedMonoidal A hres
    letI := derivedSymmetric A hres
    letI := kFlatToDerivedMonoidal A hres
    (kFlatToDerivedFunctor A).LaxBraided :=
  letI := derivedMonoidal A hres
  letI := derivedSymmetric A hres
  letI := kFlatQMonoidal A hres
  letI := kFlatQLaxBraided A hres
  inferInstanceAs (toKFlatObjects A ⋙ kFlatQ (curriedTensor A)).LaxBraided

/-- The functor `DerivedCategory.Q` is monoidal on the K-flat complexes. -/
@[instance_reducible]
def kFlatQRestrictionMonoidal :
    letI := derivedMonoidal A hres
    (kFlatQRestriction A).Monoidal :=
  letI := derivedMonoidal A hres
  letI := kFlatToDerivedMonoidal A hres
  Functor.Monoidal.transport (kFlatToDerivedFunctorIso A)

/-- The functor `DerivedCategory.Q` is braided on the K-flat complexes. -/
@[instance_reducible]
def kFlatQRestrictionLaxBraided :
    letI := derivedMonoidal A hres
    letI := derivedSymmetric A hres
    letI := kFlatQRestrictionMonoidal A hres
    (kFlatQRestriction A).LaxBraided :=
  letI := derivedMonoidal A hres
  letI := derivedSymmetric A hres
  letI := kFlatToDerivedMonoidal A hres
  letI := kFlatToDerivedLaxBraided A hres
  letI := Functor.Monoidal.transport (kFlatToDerivedFunctorIso A)
  letI : NatTrans.IsMonoidal (kFlatToDerivedFunctorIso A).hom :=
    Functor.Monoidal.natTransIsMonoidal_of_transport _
  Functor.LaxBraided.ofNatIso (kFlatToDerivedFunctorIso A)

/-- The tensor constraint of `DerivedCategory.Q` on the K-flat complexes is the comparison
isomorphism `derivedTensorIso`. -/
lemma mu_kFlatQRestriction {K L : CochainComplex A ℤ}
    (hK : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) K)
    (hL : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) L) :
    letI := derivedMonoidal A hres
    letI := kFlatQRestrictionMonoidal A hres
    Functor.LaxMonoidal.μ (kFlatQRestriction A) ⟨K, hK⟩ ⟨L, hL⟩ =
      (derivedTensorIso A hres hK hL).hom := by
  let := derivedMonoidal A hres
  let := kFlatQMonoidal A hres
  let := kFlatToDerivedMonoidal A hres
  let := kFlatQRestrictionMonoidal A hres
  have hmap : DerivedCategory.Qh.map
        (Functor.LaxMonoidal.μ (toKFlatObjects A) ⟨K, hK⟩ ⟨L, hL⟩).hom =
      DerivedCategory.Qh.map (homotopyMu A K L).hom :=
    congrArg _ (mu_toKFlatObjects_hom A ⟨K, hK⟩ ⟨L, hL⟩)
  exact (congrArg (fun m ↦
      ((derivedQIso A K).inv ⊗ₘ (derivedQIso A L).inv) ≫
        (Functor.LaxMonoidal.μ (kFlatQ (curriedTensor A))
              ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K, hK⟩
              ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L, hL⟩ ≫ m) ≫
          (derivedQIso A (K ⊗ L)).hom) hmap).trans
    (congrArg _ (Category.assoc _ _ _))

/-- The unit constraint of the composite of the two localizations is the identity: both are
taken at an identity unit isomorphism, and `epsilon_toKFlatObjects` makes the inner one an
identity too. -/
lemma epsilon_kFlatToDerivedFunctor :
    letI := derivedMonoidal A hres
    letI := kFlatToDerivedMonoidal A hres
    Functor.LaxMonoidal.ε (kFlatToDerivedFunctor A) = 𝟙 _ := by
  let := derivedMonoidal A hres
  let := kFlatQMonoidal A hres
  let := kFlatToDerivedMonoidal A hres
  change Functor.LaxMonoidal.ε (kFlatQ (curriedTensor A)) ≫
    (kFlatQ (curriedTensor A)).map (Functor.LaxMonoidal.ε (toKFlatObjects A)) = 𝟙 _
  rw [epsilon_toKFlatObjects]
  exact (congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- The unit constraint of `DerivedCategory.Q` on the K-flat complexes is `derivedUnitIso`. -/
lemma epsilon_kFlatQRestriction :
    letI := derivedMonoidal A hres
    letI := kFlatQRestrictionMonoidal A hres
    Functor.LaxMonoidal.ε (kFlatQRestriction A) = (derivedUnitIso A hres).hom := by
  let := derivedMonoidal A hres
  let := kFlatToDerivedMonoidal A hres
  let := kFlatQRestrictionMonoidal A hres
  rw [Functor.Monoidal.transport_ε (kFlatToDerivedFunctorIso A),
    epsilon_kFlatToDerivedFunctor A hres]
  exact Category.id_comp _

/-- On K-flat complexes, the comparison isomorphism sends the right unitor of complexes to that of
`D(A)`. -/
theorem rightUnitor_derivedTensorIso {K : CochainComplex A ℤ}
    (hK : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) K) :
    letI := derivedMonoidal A hres
    (ρ_ ((DerivedCategory.Q (C := A)).obj K)).hom =
      (DerivedCategory.Q (C := A)).obj K ◁ (derivedUnitIso A hres).hom ≫
        (derivedTensorIso A hres hK (kFlat_tensorUnit A)).hom ≫
          (DerivedCategory.Q (C := A)).map (ρ_ K).hom := by
  let := derivedMonoidal A hres
  let := kFlatQRestrictionMonoidal A hres
  rw [← epsilon_kFlatQRestriction A hres,
    ← mu_kFlatQRestriction A hres hK (kFlat_tensorUnit A)]
  exact Functor.LaxMonoidal.right_unitality (kFlatQRestriction A) ⟨K, hK⟩

/-- On K-flat complexes, the comparison isomorphism sends the left unitor of complexes to that of
`D(A)`. -/
theorem leftUnitor_derivedTensorIso {K : CochainComplex A ℤ}
    (hK : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) K) :
    letI := derivedMonoidal A hres
    (λ_ ((DerivedCategory.Q (C := A)).obj K)).hom =
      (derivedUnitIso A hres).hom ▷ (DerivedCategory.Q (C := A)).obj K ≫
        (derivedTensorIso A hres (kFlat_tensorUnit A) hK).hom ≫
          (DerivedCategory.Q (C := A)).map (λ_ K).hom := by
  let := derivedMonoidal A hres
  let := kFlatQRestrictionMonoidal A hres
  rw [← epsilon_kFlatQRestriction A hres,
    ← mu_kFlatQRestriction A hres (kFlat_tensorUnit A) hK]
  exact Functor.LaxMonoidal.left_unitality (kFlatQRestriction A) ⟨K, hK⟩

/-- On K-flat complexes, the comparison isomorphism sends the braiding of complexes to that of
`D(A)`. -/
theorem braiding_derivedTensorIso {K L : CochainComplex A ℤ}
    (hK : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) K)
    (hL : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) L) :
    letI := derivedMonoidal A hres
    letI := derivedSymmetric A hres
    (derivedTensorIso A hres hK hL).hom ≫
        (DerivedCategory.Q (C := A)).map (β_ K L).hom =
      (β_ ((DerivedCategory.Q (C := A)).obj K)
          ((DerivedCategory.Q (C := A)).obj L)).hom ≫
        (derivedTensorIso A hres hL hK).hom := by
  let := derivedMonoidal A hres
  let := derivedSymmetric A hres
  let := kFlatQRestrictionMonoidal A hres
  let := kFlatQRestrictionLaxBraided A hres
  rw [← mu_kFlatQRestriction A hres hK hL, ← mu_kFlatQRestriction A hres hL hK]
  exact Functor.LaxBraided.braided (F := kFlatQRestriction A) ⟨K, hK⟩ ⟨L, hL⟩

/-- On K-flat complexes, the comparison isomorphism sends the associator of complexes to that of
`D(A)`. -/
theorem associator_derivedTensorIso {K L N : CochainComplex A ℤ}
    (hK : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) K)
    (hL : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) L)
    (hN : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) N) :
    letI := derivedMonoidal A hres
    ((derivedTensorIso A hres hK hL).hom ▷ (DerivedCategory.Q (C := A)).obj N) ≫
        (derivedTensorIso A hres (kFlat_tensor A hK hL) hN).hom ≫
        (DerivedCategory.Q (C := A)).map (α_ K L N).hom =
      (α_ ((DerivedCategory.Q (C := A)).obj K) ((DerivedCategory.Q (C := A)).obj L)
          ((DerivedCategory.Q (C := A)).obj N)).hom ≫
        ((DerivedCategory.Q (C := A)).obj K ◁ (derivedTensorIso A hres hL hN).hom) ≫
        (derivedTensorIso A hres hK (kFlat_tensor A hL hN)).hom := by
  let := derivedMonoidal A hres
  let := kFlatQRestrictionMonoidal A hres
  rw [← mu_kFlatQRestriction A hres hK hL, ← mu_kFlatQRestriction A hres hL hN,
    ← mu_kFlatQRestriction A hres (kFlat_tensor A hK hL) hN,
    ← mu_kFlatQRestriction A hres hK (kFlat_tensor A hL hN)]
  exact Functor.LaxMonoidal.associativity (kFlatQRestriction A)
    ⟨K, hK⟩ ⟨L, hL⟩ ⟨N, hN⟩

end

end

end CochainComplex.KFlatMonoidal

namespace DCAG.Cohomology.MonoidalDerived

open DCAG.SheafOfModules.DerivedMonoidal

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (Mod R)]

attribute [local instance] DCAG.SheafOfModules.DerivedMonoidal.monoidalCategoryMod
  DCAG.SheafOfModules.DerivedMonoidal.symmetricCategoryMod
  DCAG.SheafOfModules.DerivedMonoidal.monoidalPreadditiveMod
  DCAG.SheafOfModules.DerivedMonoidal.monoidalClosedMod
  DCAG.SheafOfModules.DerivedMonoidal.monoidalComplexes

/-! ### The two constraint clauses -/

/-- On K-flat complexes, the comparison sends the Koszul symmetry to the braiding of `D(Mod(O))`. It
is reducible since it only abbreviates an equation. -/
abbrev BraidingComparison [MonoidalCategory (DerivedModules R)]
    [SymmetricCategory (DerivedModules R)] (cmp : Comparison R) : Prop :=
  ∀ (K L : Complexes R) (hK : KFlat R K) (hL : KFlat R L),
    (cmp K L hK hL).hom ≫ (DerivedCategory.Q (C := Mod R)).map (β_ K L).hom =
      (β_ ((DerivedCategory.Q (C := Mod R)).obj K)
          ((DerivedCategory.Q (C := Mod R)).obj L)).hom ≫ (cmp L K hL hK).hom

/-- On K-flat complexes, the comparison sends the associator of total tensor products to that of
`D(Mod(O))`. It is reducible since it only abbreviates an equation. -/
abbrev AssociatorComparison [MonoidalCategory (DerivedModules R)]
    (cmp : Comparison R) : Prop :=
  ∀ (K L N : Complexes R) (hK : KFlat R K) (hL : KFlat R L) (hN : KFlat R N),
    ((cmp K L hK hL).hom ▷ (DerivedCategory.Q (C := Mod R)).obj N) ≫
        (cmp (K ⊗ L) N
          (CochainComplex.KFlatMonoidal.kFlat_tensor (Mod R) hK hL) hN).hom ≫
        (DerivedCategory.Q (C := Mod R)).map (α_ K L N).hom =
      (α_ ((DerivedCategory.Q (C := Mod R)).obj K) ((DerivedCategory.Q (C := Mod R)).obj L)
          ((DerivedCategory.Q (C := Mod R)).obj N)).hom ≫
        ((DerivedCategory.Q (C := Mod R)).obj K ◁ (cmp L N hL hN).hom) ≫
        (cmp K (L ⊗ N) hK
          (CochainComplex.KFlatMonoidal.kFlat_tensor (Mod R) hL hN)).hom

/-! ### The statement -/

/-- A symmetric monoidal structure on the derived category of modules on a ringed site whose tensor
product is the derived tensor product, whose unit is the structure sheaf in degree zero, and whose
associativity and commutativity constraints are those of complexes. -/
public structure SymmetricMonoidalDerivedCategory where
  /-- The monoidal structure on `D(Mod(O))`. -/
  monoidal : MonoidalCategory (DerivedModules R)
  /-- The symmetric braiding on `D(Mod(O))`. -/
  symmetric : SymmetricCategory (DerivedModules R)
  /-- The isomorphism between the tensor product in `D(Mod(O))` of the images of two K-flat
  complexes and the image of their total tensor product. -/
  comparison : Comparison R
  /-- The isomorphism between the tensor unit of `D(Mod(O))` and the structure sheaf in degree
  zero. -/
  unitIso : UnitIso R
  /-- The comparison carries the braiding of complexes to the braiding of `D(Mod(O))`. -/
  braiding_comparison : BraidingComparison R comparison
  /-- The comparison carries the associator of complexes to the associator of `D(Mod(O))`. -/
  associator_comparison : AssociatorComparison R comparison

/-! ### The construction -/

/-- The derived category of modules on a ringed site is symmetric monoidal with the derived tensor
product. -/
def symmetricMonoidalDerivedSite : SymmetricMonoidalDerivedCategory R where
  monoidal := (symmetricMonoidalDerived R).monoidal
  symmetric := (symmetricMonoidalDerived R).symmetric
  comparison := (symmetricMonoidalDerived R).comparison
  unitIso := (symmetricMonoidalDerived R).unitIso
  braiding_comparison _ _ hK hL :=
    CochainComplex.KFlatMonoidal.braiding_derivedTensorIso (Mod R)
      (exists_kFlat_resolution R) hK hL
  associator_comparison _ _ _ hK hL hN :=
    CochainComplex.KFlatMonoidal.associator_derivedTensorIso (Mod R)
      (exists_kFlat_resolution R) hK hL hN

/-! ### The ringed space -/

open AlgebraicGeometry in
/-- The derived category of modules on a ringed space is symmetric monoidal with the derived tensor
product. -/
@[stacks 0FPB]
public def symmetricMonoidalDerivedCategory (X : RingedSpace.{u, u})
    [HasDerivedCategory.{d} (Mod X.sheaf)] :
    SymmetricMonoidalDerivedCategory X.sheaf :=
  symmetricMonoidalDerivedSite X.sheaf

open AlgebraicGeometry in
/-- The monoidal structure on the derived category of modules on a ringed space, with the
derived tensor product. -/
@[instance_reducible]
def derivedCategoryMonoidalCategory (X : RingedSpace.{u, u})
    [HasDerivedCategory.{d} (Mod X.sheaf)] :
    MonoidalCategory (DerivedModules X.sheaf) :=
  (symmetricMonoidalDerivedCategory X).monoidal

end DCAG.Cohomology.MonoidalDerived

end
