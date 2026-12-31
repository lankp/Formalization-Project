/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalCohomology/Coreflection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.CategoryTheory.Abelian.Refinements
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection

/-!
# Coreflections from localization functors

Let `C` be a pretriangulated category and `F : C ⥤ C` a triangulated functor with a natural
transformation `η : 𝟭 C ⟶ F` such that `η` is invertible on the image of `F` and `F` inverts `η`.
Then the inclusion of the kernel of `F` has a right adjoint, given by the fiber of `η`.  The same
holds for the common kernel of a finite family of such functors, if each of them preserves the
kernels of the others.

An exact endofunctor of an abelian category with such a transformation induces one on the derived
category.

## Main definitions

* `Dualizing.Coreflection.complexUnit`: the transformation on cochain complexes, degree by degree.
* `Dualizing.Coreflection.derivedUnit`: the transformation on the derived category.

## Main results

* `Dualizing.Coreflection.exists_fiber_localization`: the fiber of `η` at `X` represents the
  morphisms to `X` from objects of the kernel of `F`.
* `Dualizing.Coreflection.exists_finite_localization_coreflection`: the same for a finite family.
* `Dualizing.Coreflection.isIso_derivedUnit_app_obj`,
  `Dualizing.Coreflection.isIso_map_derivedUnit_app`:
  the induced transformation has the two properties of `η`.

## References

* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Dualizing.Coreflection

section Triangulated

open CategoryTheory.Pretriangulated DCAG.LocalCohomology

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `F` be a triangulated endofunctor and `η : 𝟭 C ⟶ F` be invertible on the image of `F` and
inverted by `F`.  Then every `X` stands in a distinguished triangle `Y ⟶ X ⟶ F X ⟶ Y⟦1⟧` with
`F Y = 0`, and every morphism to `X` from an object `W` with `F W = 0` factors uniquely
through `Y`. -/
lemma exists_fiber_localization
    (F : C ⥤ C) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    (η : 𝟭 C ⟶ F) (hη : ∀ X, IsIso (η.app (F.obj X)))
    (hFη : ∀ X, IsIso (F.map (η.app X))) (X : C) :
    ∃ (T : Triangle C), T ∈ distTriang C ∧ T.obj₂ = X ∧
      T.obj₃ = F.obj X ∧ IsZero (F.obj T.obj₁) ∧
      ∀ W, IsZero (F.obj W) →
        Function.Bijective (fun g : W ⟶ T.obj₁ ↦ g ≫ T.mor₁) := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle (η.app X)
  let T := (Triangle.mk (η.app X) g h).invRotate
  have hT' : T ∈ distTriang C := inv_rot_of_distTriang _ hT
  refine ⟨T, hT', rfl, rfl, ?_, ?_⟩
  · exact Triangle.isZero₁_of_isIso₂ _ (F.map_distinguished _ hT') (hFη X)
  · intro W hW
    have hz : ∀ k : W ⟶ T.obj₃, k = 0 :=
      hom_eq_zero_of_localization F η hη hW
    have hz' : ∀ k : W ⟶ T.obj₃⟦(-1 : ℤ)⟧, k = 0 := fun k ↦
      (cancel_mono ((F.commShiftIso (-1)).app X).inv).1
        ((hom_eq_zero_of_localization F η hη hW _).trans zero_comp.symm)
    have hker : ∀ k : W ⟶ T.obj₁, k ≫ T.mor₁ = 0 → k = 0 := by
      intro k hk
      obtain ⟨k', hk'⟩ := Triangle.coyoneda_exact₂ T.invRotate
        (inv_rot_of_distTriang _ hT') k hk
      rw [hk', hz' k']
      exact zero_comp
    refine ⟨fun k l hkl ↦ sub_eq_zero.1 (hker _ ?_), fun k ↦ ?_⟩
    · rw [Preadditive.sub_comp, sub_eq_zero]
      exact hkl
    · obtain ⟨l, hl⟩ := Triangle.coyoneda_exact₂ T hT' k (hz _)
      exact ⟨l, hl.symm⟩

/-- Let `F i` be functors as in `exists_fiber_localization`, each of which preserves the kernels of
the others, and `s` a finite set of indices.  Then for every `X` there is `Y ⟶ X` with `F i Y = 0`
for all `i ∈ s`, through which every morphism to `X` from an object `W` with `F i W = 0` for all `i
∈ s` factors uniquely. -/
lemma exists_finite_localization_coreflection
    {ι : Type*} (F : ι → C ⥤ C) [∀ i, (F i).Additive]
    [∀ i, (F i).CommShift ℤ] [∀ i, (F i).IsTriangulated]
    (η : ∀ i, 𝟭 C ⟶ F i)
    (hη : ∀ i X, IsIso ((η i).app ((F i).obj X)))
    (hFη : ∀ i X, IsIso ((F i).map ((η i).app X)))
    (hpres : ∀ i j X, IsZero ((F j).obj X) →
      IsZero ((F j).obj ((F i).obj X))) (s : Finset ι) (X : C) :
    ∃ (Y : C) (a : Y ⟶ X), (∀ i ∈ s, IsZero ((F i).obj Y)) ∧
      ∀ W, (∀ i ∈ s, IsZero ((F i).obj W)) →
        Function.Bijective (fun g : W ⟶ Y ↦ g ≫ a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨X, 𝟙 X, by simp, ?_⟩
    intro W _
    exact ⟨fun _ _ h ↦ by simpa only [Category.comp_id] using h,
      fun g ↦ ⟨g, Category.comp_id g⟩⟩
  | @insert i s hi ih =>
    obtain ⟨U, b, hU, hb⟩ := ih
    obtain ⟨T, hT, h₂, h₃, hFT, ha⟩ := exists_fiber_localization (F i) (η i) (hη i) (hFη i) U
    let e : T.obj₂ ≅ U := eqToIso h₂
    refine ⟨T.obj₁, T.mor₁ ≫ e.hom ≫ b, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hFT
      · apply Triangle.isZero₁_of_isZero₂₃ _ ((F j).map_distinguished _ hT)
        · exact (hU j hj).of_iso ((F j).mapIso e)
        · exact (hpres i j U (hU j hj)).of_iso ((F j).mapIso (eqToIso h₃))
    · intro W hW
      have h₁ := ha W (hW i (Finset.mem_insert_self _ _))
      have h₂' : Function.Bijective (fun g : W ⟶ T.obj₂ ↦ g ≫ e.hom) :=
        ⟨fun _ _ h ↦ (cancel_mono e.hom).1 h,
          fun g ↦ ⟨g ≫ e.inv, by simp⟩⟩
      have h₃' := hb W (fun j hj ↦ hW j (Finset.mem_insert_of_mem hj))
      simpa only [Function.comp_def, Category.assoc] using h₃'.comp (h₂'.comp h₁)

end Triangulated

section DerivedUnit

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (η : 𝟭 C ⟶ F)

/-- The natural transformation `𝟭 ⟶ F` on cochain complexes that is `η` in each degree. -/
def complexUnit : 𝟭 (CochainComplex C ℤ) ⟶
    F.mapHomologicalComplex (ComplexShape.up ℤ) where
  app K := { f i := η.app (K.X i)
             comm' i j _ := (η.naturality (K.d i j)).symm }
  naturality {K L} f := by
    ext i
    exact η.naturality (f.f i)

/-- The natural transformation from the identity of the derived category to the functor induced by
an exact functor `F`, for `η : 𝟭 C ⟶ F`. -/
def derivedUnit : 𝟭 (DerivedCategory C) ⟶ F.mapDerivedCategory :=
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q (F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    (𝟭 (DerivedCategory C)) F.mapDerivedCategory
    (Functor.whiskerRight (complexUnit F η) DerivedCategory.Q)

/-- At a cochain complex `K` the transformation `derivedUnit F η` is the class of `complexUnit F η`,
followed by the isomorphism of the class of `F K` with the value of the induced functor. -/
lemma derivedUnit_app_Q (K : CochainComplex C ℤ) :
    (derivedUnit F η).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((complexUnit F η).app K) ≫
        F.mapDerivedCategoryFactors.inv.app K := by
  simp [derivedUnit, Localization.liftNatTrans_app, Localization.Lifting.iso]

/-- If a natural transformation is invertible at `Y`, then it is invertible at every `X ≅ Y`. -/
lemma isIso_app_of_iso {C' D : Type*} [Category C'] [Category D] {G H : C' ⥤ D}
    (τ : G ⟶ H) {X Y : C'} (e : X ≅ Y) (h : IsIso (τ.app Y)) : IsIso (τ.app X) := by
  rwa [NatTrans.isIso_app_iff_of_iso τ e]

/-- A natural transformation of functors on `DerivedCategory C` is invertible at every object if it
is invertible at every cochain complex. -/
private lemma isIso_app_of_forall_Q_obj {D : Type*} [Category D] {G H : DerivedCategory C ⥤ D}
    (τ : G ⟶ H) (h : ∀ K, IsIso (τ.app (DerivedCategory.Q.obj K))) (X : DerivedCategory C) :
    IsIso (τ.app X) :=
  isIso_app_of_iso τ (DerivedCategory.Q.objObjPreimageIso X).symm (h _)

/-- An object is zero exactly when its zero endomorphism is an isomorphism. -/
lemma isZero_iff_zero_isIso {D : Type*} [Category D] [HasZeroMorphisms D] (Y : D) :
    IsZero Y ↔ IsIso (0 : Y ⟶ Y) := by
  rw [IsZero.iff_id_eq_zero]
  exact ⟨fun h => (isIsoZeroSelfEquiv Y).symm h, fun h => isIsoZeroSelfEquiv Y h⟩

/-- An object of a derived category is zero exactly when all of its cohomology objects are. -/
lemma isZero_iff_homology
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C] (X : DerivedCategory C) :
    IsZero X ↔ ∀ i, IsZero ((DerivedCategory.homologyFunctor C i).obj X) := by
  rw [isZero_iff_zero_isIso, DerivedCategory.isIso_iff]
  simp only [Functor.map_zero, ← isZero_iff_zero_isIso]

/-- If `η` is invertible on the image of `F`, then `derivedUnit F η` is invertible on the image of
the induced functor. -/
lemma isIso_derivedUnit_app_obj
    (hη : ∀ X, IsIso (η.app (F.obj X))) (X : DerivedCategory C) :
    IsIso ((derivedUnit F η).app (F.mapDerivedCategory.obj X)) := by
  refine isIso_app_of_forall_Q_obj (Functor.whiskerLeft F.mapDerivedCategory (derivedUnit F η))
    (fun K ↦ ?_) X
  suffices h : IsIso ((derivedUnit F η).app
      (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K))) from
    isIso_app_of_iso (derivedUnit F η) (F.mapDerivedCategoryFactors.app K) h
  rw [derivedUnit_app_Q]
  have : IsIso ((complexUnit F η).app ((F.mapHomologicalComplex (.up ℤ)).obj K)) := by
    have : ∀ i, IsIso (((complexUnit F η).app
      ((F.mapHomologicalComplex (.up ℤ)).obj K)).f i) := fun i ↦ hη (K.X i)
    exact HomologicalComplex.Hom.isIso_of_components _
  infer_instance

/-- If `F` inverts `η`, then the induced functor inverts `derivedUnit F η`. -/
lemma isIso_map_derivedUnit_app
    (hη : ∀ X, IsIso (F.map (η.app X))) (X : DerivedCategory C) :
    IsIso (F.mapDerivedCategory.map ((derivedUnit F η).app X)) := by
  refine isIso_app_of_forall_Q_obj (Functor.whiskerRight (derivedUnit F η) F.mapDerivedCategory)
    (fun K ↦ ?_) X
  change IsIso (F.mapDerivedCategory.map ((derivedUnit F η).app (DerivedCategory.Q.obj K)))
  rw [derivedUnit_app_Q, Functor.map_comp]
  have : IsIso ((F.mapHomologicalComplex (.up ℤ)).map ((complexUnit F η).app K)) := by
    have : ∀ i, IsIso (((F.mapHomologicalComplex (.up ℤ)).map
      ((complexUnit F η).app K)).f i) := fun i ↦ hη (K.X i)
    exact HomologicalComplex.Hom.isIso_of_components _
  have : IsIso (F.mapDerivedCategory.map
      (DerivedCategory.Q.map ((complexUnit F η).app K))) := by
    apply (NatIso.isIso_map_iff F.mapDerivedCategoryFactors _).mpr
    change IsIso (DerivedCategory.Q.map
      ((F.mapHomologicalComplex (.up ℤ)).map ((complexUnit F η).app K)))
    infer_instance
  infer_instance

end DerivedUnit

end Dualizing.Coreflection
