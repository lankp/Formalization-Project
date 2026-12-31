/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/DerivedTensorIsoNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages

/-!
# Naturality of the derived tensor product of K-flat complexes

For K-flat complexes `K` and `L` the class of `K ⊗ L` is the derived tensor product of the classes,
by `CochainComplex.KFlatMonoidal.derivedTensorIso`. This isomorphism is natural in `K`. If `K` is
not K-flat and `L` is, the two objects are still isomorphic, compatibly with a map from `K` to a
K-flat complex.

## Main results

* `CochainComplex.KFlatMonoidal.derivedTensorIso_hom_natural_left`: the first statement.
* `CochainComplex.KFlatMonoidal.exists_iso_whiskerRight_comp`: the second statement.
* `DCAG.SheafOfModules.DerivedMonoidal.exists_iso_whiskerRight_comp`: the second statement for
  sheaves of modules on a ringed site.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w v u

namespace CochainComplex.KFlatMonoidal

variable (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ A, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [SymmetricCategory (CochainComplex A ℤ)] [HasDerivedCategory.{w} A]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P ∧ QuasiIso f)

/-- The isomorphism `derivedTensorIso` is natural in the first of the two K-flat complexes. -/
theorem derivedTensorIso_hom_natural_left {K₁ K₂ L : CochainComplex A ℤ} (g : K₁ ⟶ K₂)
    (h₁ : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) K₁)
    (h₂ : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) K₂)
    (hL : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) L) :
    letI := derivedMonoidal A hres
    DerivedCategory.Q.map g ▷ DerivedCategory.Q.obj L ≫ (derivedTensorIso A hres h₂ hL).hom =
      (derivedTensorIso A hres h₁ hL).hom ≫ DerivedCategory.Q.map (g ▷ L) := by
  let := derivedMonoidal A hres
  let := kFlatQRestrictionMonoidal A hres
  rw [← mu_kFlatQRestriction A hres h₂ hL, ← mu_kFlatQRestriction A hres h₁ hL]
  exact Functor.LaxMonoidal.μ_natural_left (kFlatQRestriction A)
    (ObjectProperty.homMk g :
      (⟨K₁, h₁⟩ : (_root_.CochainComplex.KFlatBifunctor.kFlatComplexes
        (curriedTensor A)).FullSubcategory) ⟶ ⟨K₂, h₂⟩) ⟨L, hL⟩

/-- Let `j : K ⟶ K'` be a morphism of complexes, and let `K'` and `L` be K-flat. There is an
isomorphism `Q(K ⊗ L) ≅ Q(K) ⊗ Q(L)` that is compatible with `derivedTensorIso` for `K'` and `L`. -/
theorem exists_iso_whiskerRight_comp {K K' L : CochainComplex A ℤ} (j : K ⟶ K')
    (hK' : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) K')
    (hL : _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) L) :
    letI := derivedMonoidal A hres
    ∃ Θ : DerivedCategory.Q.obj (K ⊗ L) ≅ DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj L,
      Θ.hom ≫ (DerivedCategory.Q.map j ▷ DerivedCategory.Q.obj L) =
        DerivedCategory.Q.map (j ▷ L) ≫ (derivedTensorIso A hres hK' hL).inv := by
  let := derivedMonoidal A hres
  obtain ⟨P, p, hP, hp⟩ := hres K
  have hpL : IsIso (DerivedCategory.Q.map (p ▷ L)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := A) _).2
      (_root_.CochainComplex.KFlatBifunctor.quasiIso_of_kFlat (curriedTensor A) L hL p hp)
  have hpQ : IsIso (DerivedCategory.Q.map p) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := A) _).2 hp
  have hnat := derivedTensorIso_hom_natural_left A hres (p ≫ j) hP hK' hL
  refine ⟨(asIso (DerivedCategory.Q.map (p ▷ L))).symm ≪≫ (derivedTensorIso A hres hP hL).symm ≪≫
    whiskerRightIso (asIso (DerivedCategory.Q.map p)) _, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, whiskerRightIso_hom, asIso_hom,
    Category.assoc, ← comp_whiskerRight, ← Functor.map_comp]
  rw [← Iso.eq_comp_inv] at hnat
  rw [hnat, MonoidalCategory.comp_whiskerRight, Functor.map_comp]
  simp

end CochainComplex.KFlatMonoidal

namespace DCAG.SheafOfModules.DerivedMonoidal

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{w} (Mod R)]

/-- Let `j : K ⟶ K'` be a morphism of complexes of modules on a ringed site, and let `K'` and `L` be
K-flat. There is an isomorphism `Q(K ⊗ L) ≅ Q(K) ⊗ Q(L)` that is compatible with that for `K'` and
`L`. -/
theorem exists_iso_whiskerRight_comp {K K' L : Complexes R} (j : K ⟶ K') (hK' : KFlat R K')
    (hL : KFlat R L) :
    letI := derivedMonoidal R
    ∃ Θ : DerivedCategory.Q.obj (K ⊗ L) ≅ DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj L,
      Θ.hom ≫ (DerivedCategory.Q.map j ▷ DerivedCategory.Q.obj L) =
        DerivedCategory.Q.map (j ▷ L) ≫ ((symmetricMonoidalDerived R).comparison K' L hK' hL).inv :=
  CochainComplex.KFlatMonoidal.exists_iso_whiskerRight_comp (Mod R) (exists_kFlat_resolution R) j
    hK' hL

end DCAG.SheafOfModules.DerivedMonoidal
