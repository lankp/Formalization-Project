/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedAssociatorToTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedAssociatorComparison
public import Preliminaries.CohomologyOnSites.InternalHom.DualityDescentDiagrams

/-!
# The associator of `D(O_X)` and total tensor products

Let `A`, `B`, `D` be complexes of modules on a ringed space `(X, O_X)`. The canonical morphisms
`Q(A) ⊗^L Q(B) ⟶ Q(Tot(A ⊗ B))` send the associator of the derived tensor product to the associator
of the total tensor products.

## Main definitions

* `DCAG.SheafOfModules.derivedToTensorHom`: the canonical morphism.

## Main results

* `DCAG.SheafOfModules.derivedAssociator_toTensor`: the statement above.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] DCAG.SheafOfModules.monoidalSpace'
  DCAG.SheafOfModules.symmetricSpace' DCAG.SheafOfModules.monoidalPreadditiveSpace'
  DCAG.SheafOfModules.monoidalClosedSpace'

variable [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)]

attribute [local instance 10000] CochainComplex.symmetricCategory
attribute [local instance 100000] monoidalCategoryStructComplexesAC

omit [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)] in
/-- The associator of total tensor products is natural in the three complexes. -/
theorem complexAssociator_naturality
    {A A' B B' D D' : CochainComplex (StructureSheafModules Rc) ℤ}
    (a : A' ⟶ A) (b : B' ⟶ B) (d : D' ⟶ D) :
    ((a ⊗ₘ b) ⊗ₘ d) ≫ (α_ A B D).hom = (α_ A' B' D').hom ≫ (a ⊗ₘ (b ⊗ₘ d)) :=
  @associator_naturality _ _
    (DCAG.Cohomology.MonoidalComplexesOfModules.cochainComplexMonoidalCategory Rc) _ _ _ _ _ _
    a b d

omit [(Tensor.sheafTensor.{u, u, u, u, u} Rc).Additive]
  [∀ M, ((Tensor.sheafTensor.{u, u, u, u, u} Rc).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (Tensor.sheafTensor Rc) (ComplexShape.up ℤ)] in
/-- The associator of total tensor products in `D(O_X)` is natural in the three complexes. -/
theorem complexAssociatorHomSpace_naturality
    {A A' B B' D D' : CochainComplex (StructureSheafModules Rc) ℤ}
    (a : A' ⟶ A) (b : B' ⟶ B) (d : D' ⟶ D) :
    DerivedCategory.Q.map ((a ⊗ₘ b) ⊗ₘ d) ≫ complexAssociatorHomSpace Rc A B D =
      complexAssociatorHomSpace Rc A' B' D' ≫ DerivedCategory.Q.map (a ⊗ₘ (b ⊗ₘ d)) := by
  rw [complexAssociatorHomSpace, complexAssociatorHomSpace, ← Functor.map_comp,
    ← Functor.map_comp, complexAssociator_naturality Rc a b d]

/-- The canonical morphism `Q(A) ⊗^L Q(B) ⟶ Q(Tot(A ⊗ B))`. -/
def derivedToTensorHom (A B : CochainComplex (StructureSheafModules Rc) ℤ) :
    ((derivedTensor Rc).obj (DerivedCategory.Q.obj A)).obj (DerivedCategory.Q.obj B) ⟶
      DerivedCategory.Q.obj ((A ⊗ B : CochainComplex (StructureSheafModules Rc) ℤ)) :=
  (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor A B

/-- On K-flat complexes, the canonical morphism is the comparison. -/
theorem derivedToTensorHom_eq_comparisonHom (A B : CochainComplex (StructureSheafModules Rc) ℤ)
    (hA : KFlat Rc A) (hB : KFlat Rc B) :
    derivedToTensorHom Rc A B = derivedTensorComparisonHom Rc A B hA hB := by
  rw [derivedToTensorHom, derivedTensorComparisonHom,
    (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor_eq_comparisonRight A B hB,
    (canonicalDerivedTensorProduct (ringedSite Rc)).comparisonRight_eq_comparison A B hA hB]
  rfl

/-- The canonical morphism is natural in both complexes. -/
theorem derivedToTensorHom_naturality {A A' B B' : CochainComplex (StructureSheafModules Rc) ℤ}
    (f : A ⟶ A') (g : B ⟶ B') :
    derivedWhiskerRight Rc (DerivedCategory.Q.map f) (DerivedCategory.Q.obj B) ≫
        derivedWhiskerLeft Rc (DerivedCategory.Q.obj A') (DerivedCategory.Q.map g) ≫
        derivedToTensorHom Rc A' B' =
      derivedToTensorHom Rc A B ≫ DerivedCategory.Q.map (f ⊗ₘ g) :=
  (canonicalDerivedTensorProduct (ringedSite Rc)).toTensor_naturality f g

/-- The canonical morphisms are compatible with the associators for K-flat complexes. -/
theorem derivedAssociator_toTensor_of_kFlat (A B D : CochainComplex (StructureSheafModules Rc) ℤ)
    (hA : KFlat Rc A) (hB : KFlat Rc B) (hD : KFlat Rc D) :
    derivedWhiskerRight Rc (derivedToTensorHom Rc A B) (DerivedCategory.Q.obj D) ≫
        derivedToTensorHom Rc (A ⊗ B) D ≫ complexAssociatorHomSpace Rc A B D =
      derivedAssociatorHom Rc (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
          (DerivedCategory.Q.obj D) ≫
        derivedWhiskerLeft Rc (DerivedCategory.Q.obj A) (derivedToTensorHom Rc B D) ≫
          derivedToTensorHom Rc A (B ⊗ D) := by
  rw [derivedToTensorHom_eq_comparisonHom Rc A B hA hB,
    derivedToTensorHom_eq_comparisonHom Rc B D hB hD,
    derivedToTensorHom_eq_comparisonHom Rc (A ⊗ B) D
      (DerivedMonoidal.kFlat_tensor_complexes Rc hA hB) hD,
    derivedToTensorHom_eq_comparisonHom Rc A (B ⊗ D) hA
      (DerivedMonoidal.kFlat_tensor_complexes Rc hB hD)]
  exact derivedAssociator_comparison Rc A B D hA hB hD

/-- The associator of `D(O_X)` is natural in the three variables. -/
theorem derivedAssociatorHom_naturality
    {A A' B B' D D' : DerivedCategory (StructureSheafModules Rc)}
    (a : A' ⟶ A) (b : B' ⟶ B) (d : D' ⟶ D) :
    derivedWhiskerRight Rc (derivedWhiskerRight Rc a B' ≫ derivedWhiskerLeft Rc A b) D' ≫
        derivedWhiskerLeft Rc _ d ≫ derivedAssociatorHom Rc A B D =
      derivedAssociatorHom Rc A' B' D' ≫ derivedWhiskerRight Rc a _ ≫
        derivedWhiskerLeft Rc A (derivedWhiskerRight Rc b D' ≫ derivedWhiskerLeft Rc B d) := by
  let := derivedMonoidalStructure Rc
  have h := associator_naturality a b d
  rw [tensorHom_def, tensorHom_def, tensorHom_def, tensorHom_def, Category.assoc] at h
  exact h

/-- Every complex is the target of a quasi-isomorphism from a K-flat complex. -/
private theorem exists_kFlat_isIso_Q_map (A : CochainComplex (StructureSheafModules Rc) ℤ) :
    ∃ (A' : CochainComplex (StructureSheafModules Rc) ℤ) (a : A' ⟶ A),
      KFlat Rc A' ∧ IsIso (DerivedCategory.Q.map a) := by
  obtain ⟨A', a, hA', h⟩ := DCAG.DerivedTensor.RingedSite.exists_kFlat_quasiIso Rc A
  exact ⟨A', a, hA', (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 h⟩

/-- For complexes `A`, `B`, `D`, the canonical morphisms `Q(A) ⊗^L Q(B) ⟶ Q(Tot(A ⊗ B))` send the
associator of `D(O_X)` to the associator of the total tensor products. -/
theorem derivedAssociator_toTensor (A B D : CochainComplex (StructureSheafModules Rc) ℤ) :
    derivedWhiskerRight Rc (derivedToTensorHom Rc A B) (DerivedCategory.Q.obj D) ≫
        derivedToTensorHom Rc (A ⊗ B) D ≫ complexAssociatorHomSpace Rc A B D =
      derivedAssociatorHom Rc (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
          (DerivedCategory.Q.obj D) ≫
        derivedWhiskerLeft Rc (DerivedCategory.Q.obj A) (derivedToTensorHom Rc B D) ≫
          derivedToTensorHom Rc A (B ⊗ D) := by
  obtain ⟨A', a, hA', _⟩ := exists_kFlat_isIso_Q_map Rc A
  obtain ⟨B', b, hB', _⟩ := exists_kFlat_isIso_Q_map Rc B
  obtain ⟨D', d, hD', _⟩ := exists_kFlat_isIso_Q_map Rc D
  exact DCAG.Cohomology.DualityDescent.assoc_descent (derivedTensor Rc) (DerivedCategory.Q.map a)
    (DerivedCategory.Q.map b)
    (DerivedCategory.Q.map d) (derivedToTensorHom Rc A B) (derivedToTensorHom Rc A' B')
    (DerivedCategory.Q.map (a ⊗ₘ b)) (derivedToTensorHom_naturality Rc a b)
    (derivedToTensorHom Rc B D) (derivedToTensorHom Rc B' D')
    (DerivedCategory.Q.map (b ⊗ₘ d)) (derivedToTensorHom_naturality Rc b d)
    (derivedToTensorHom Rc (A ⊗ B) D) (derivedToTensorHom Rc (A' ⊗ B') D')
    (DerivedCategory.Q.map ((a ⊗ₘ b) ⊗ₘ d)) (derivedToTensorHom_naturality Rc (a ⊗ₘ b) d)
    (derivedToTensorHom Rc A (B ⊗ D)) (derivedToTensorHom Rc A' (B' ⊗ D'))
    (DerivedCategory.Q.map (a ⊗ₘ (b ⊗ₘ d))) (derivedToTensorHom_naturality Rc a (b ⊗ₘ d))
    (complexAssociatorHomSpace Rc A B D) (complexAssociatorHomSpace Rc A' B' D')
    (complexAssociatorHomSpace_naturality Rc a b d)
    (derivedAssociatorHom Rc _ _ _) (derivedAssociatorHom Rc _ _ _)
    (derivedAssociatorHom_naturality Rc _ _ _)
    (derivedAssociator_toTensor_of_kFlat Rc A' B' D' hA' hB' hD')

end DCAG.SheafOfModules

end
