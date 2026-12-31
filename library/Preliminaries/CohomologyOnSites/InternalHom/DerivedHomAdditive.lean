/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomAdditive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Center.Linear
import Preliminaries.Tags.StacksAttribute

/-!
# Derived internal Hom is additive and linear

Let `(C, O)` be a ringed site and `K` an object of `D(O)`. The functors `RSheafHom(K, -)` and
`RSheafHom(-, K)` are additive. The first takes multiplication by a global section of `O` to
multiplication by that section.

## Main results

* `AlgebraicGeometry.RingedSite.homMap_add_right`, `AlgebraicGeometry.RingedSite.homMap_add_left`:
  the morphisms of internal Hom complexes are additive in both variables.
* `AlgebraicGeometry.RingedSite.additive_derivedSheafHom_obj`,
  `AlgebraicGeometry.RingedSite.additive_derivedSheafHom_flip_obj`: the additivity.
* `AlgebraicGeometry.RingedSite.derivedSheafHom_map_globalSectionToEnd`: the linearity.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open scoped IsMulCommutative

open DCAG.SheafOfModules (globalSectionToEnd)
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

/-- A functor is additive if it is on the morphisms between chosen isomorphic copies of the objects.
-/
private lemma additive_of_representatives {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) (R : C → C) (e : ∀ M, R M ≅ M)
    (h : ∀ (M N : C) (f g : R M ⟶ R N), F.map (f + g) = F.map f + F.map g) : F.Additive := by
  refine ⟨fun {M N f g} ↦ ?_⟩
  have key : ∀ t : M ⟶ N, F.map t =
      F.map (e M).inv ≫ F.map ((e M).hom ≫ t ≫ (e N).inv) ≫ F.map (e N).hom := by
    intro t
    rw [← F.map_comp, ← F.map_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc]
  have hsum : (e M).hom ≫ (f + g) ≫ (e N).inv =
      ((e M).hom ≫ f ≫ (e N).inv) + ((e M).hom ≫ g ≫ (e N).inv) := by
    rw [Preadditive.add_comp, Preadditive.comp_add]
  rw [key (f + g), key f, key g, hsum, h M N, Preadditive.add_comp, Preadditive.comp_add]

/-- If `u`, `v`, `w` followed by a monomorphism are `c ≫ α`, `c ≫ β` and `c ≫ (α + β)`, then
`w = u + v`. -/
private lemma eq_add_of_mono {C : Type*} [Category C] [Preadditive C] {Y Z S T : C}
    {u v w : Y ⟶ Z} {c' : Z ⟶ T} [Mono c'] {c : Y ⟶ S} {α β : S ⟶ T}
    (hu : u ≫ c' = c ≫ α) (hv : v ≫ c' = c ≫ β)
    (hw : w ≫ c' = c ≫ (α + β)) : w = u + v := by
  refine (cancel_mono c').mp ?_
  rw [hw, Preadditive.comp_add, ← hu, ← hv, Preadditive.add_comp]

/-- An endomorphism is multiplication by `r` if it becomes so after a monomorphism. -/
private lemma eq_smul_id_of_mono {R : Type*} [Semiring R] {C : Type*} [Category C]
    [Preadditive C] [Linear R C] {Y T : C} {u : Y ⟶ Y} {c : Y ⟶ T} [Mono c] {r : R}
    (hu : u ≫ c = c ≫ (r • 𝟙 T)) : u = r • 𝟙 Y := by
  refine (cancel_mono c).mp ?_
  rw [hu, Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

/-- If `F` takes multiplication by `r` on `M` to multiplication by `r`, then it does so on every
object isomorphic to `M`. -/
theorem map_smul_id_of_iso {R : Type*} [Semiring R] {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] (F : C ⥤ D) (r : R) {M N : C}
    (e : M ≅ N) (h : F.map (r • 𝟙 M) = r • 𝟙 (F.obj M)) :
    F.map (r • 𝟙 N) = r • 𝟙 (F.obj N) := by
  have he : r • 𝟙 N = e.inv ≫ (r • 𝟙 M) ≫ e.hom := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]
  rw [he, F.map_comp, F.map_comp, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    ← F.map_comp, e.inv_hom_id, F.map_id]

/-- If `F` takes multiplication by `r` on `M` to multiplication by `r`, then so does every functor
isomorphic to `F`. -/
theorem map_smul_id_of_natIso {R : Type*} [Semiring R] {C D : Type*} [Category C]
    [Category D] [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] {F G : C ⥤ D}
    (e : F ≅ G) (r : R) (M : C) (h : F.map (r • 𝟙 M) = r • 𝟙 (F.obj M)) :
    G.map (r • 𝟙 M) = r • 𝟙 (G.obj M) := by
  refine (cancel_epi (e.hom.app M)).mp ?_
  rw [← e.hom.naturality, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Category.comp_id]

variable (X : RingedSite.{u, u, u})

/-- Sheaves of modules are linear over the center of their category. -/
abbrev linearCatCenterRingSheaf :
    Linear (CatCenter (SheafOfModules.{u} (ringSheaf X.O)))
      (SheafOfModules.{u} (ringSheaf X.O)) :=
  Linear.ofRingMorphism (RingHom.id _)

attribute [local instance] linearCatCenterRingSheaf

section Chain

variable
  {K K' M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- `homMap` is additive in the second morphism. -/
lemma homMap_add_right (k : K' ⟶ K) (m m' : M ⟶ M') :
    homMap X k (m + m') = homMap X k m + homMap X k m' := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SheafHomComplex.hom_ext _ fun U s ↦ ?_
  rw [HomologicalComplex.add_f_apply, add_val_app_apply, map_add]
  simp only [homMap_f, sectionsEquiv_homDegreeMap]
  ext p q hpq : 1
  rw [Cochain.add_v, cochainConj_v, cochainConj_v, cochainConj_v, ← Preadditive.comp_add,
    ← Preadditive.comp_add]
  rfl

/-- `homMap` is additive in the first morphism. -/
lemma homMap_add_left (k k' : K' ⟶ K) (m : M ⟶ M') :
    homMap X (k + k') m = homMap X k m + homMap X k' m :=
  HomologicalComplex.hom_ext _ _ fun n ↦ homDegreeMap_add_left X k.f k'.f m.f n

/-- The morphism of internal Hom complexes that multiplication by a global section on the target
induces is multiplication by that section. -/
lemma homMap_globalSectionToEnd
    (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (a : ((ringSheaf X.O).obj ⋙ forget RingCat).sections) :
    homMap X (𝟙 A)
        (globalSectionToEnd (ringSheaf X.O) a •
          𝟙 B) =
      globalSectionToEnd (ringSheaf X.O) a •
        𝟙 (sheafHomComplex X A B).obj := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ SheafHomComplex.hom_ext _ fun U s ↦ ?_
  rw [homMap_f, sectionsEquiv_homDegreeMap]
  refine Cochain.ext _ _ fun p q hpq ↦ over_hom_ext X fun W g x ↦ ?_
  refine Eq.trans ?_ ((sheafHomComplex X A B).sectionsEquiv_smul U
    (show (ringSheaf X.O).obj.obj (op U) from a.val (op U)) n p q hpq s g x).symm
  exact congrArg (fun r : (ringSheaf X.O).obj.obj (op W) ↦ r •
    (show (B.X q).val.obj (op W) from
      (((sheafHomComplex X A B).sectionsEquiv U n s).v p q hpq).val.app (op (Over.mk g)) x))
    (a.property g.op).symm

end Chain

section Derived

attribute [local instance] HasDerivedCategory.standard

/-- The isomorphism `derivedSheafHomComparison` is natural in the K-injective target. -/
theorem derivedSheafHomComparison_naturality_id_source
    (A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {B B' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [B.IsKInjective] [B'.IsKInjective] (φ : B ⟶ B') :
    ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map
          (DerivedCategory.Q.map φ) ≫ (derivedSheafHomComparison X A B').hom =
      (derivedSheafHomComparison X A B).hom ≫
        DerivedCategory.Q.map (homMap X (𝟙 A) φ) := by
  have h := derivedSheafHomComparison_naturality X (𝟙 A) φ
  rwa [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at h

/-- `RSheafHom(A, -)` is additive on morphisms between K-injective complexes. -/
private lemma derivedSheafHom_map_add_of_isKInjective
    (A : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    {B B' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [B.IsKInjective] [B'.IsKInjective]
    (f g : DerivedCategory.Q.obj B ⟶ DerivedCategory.Q.obj B') :
    ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map (f + g) =
      ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map f +
        ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map g := by
  obtain ⟨φ, rfl⟩ := exists_Q_map_eq_of_isKInjective X f
  obtain ⟨ψ, rfl⟩ := exists_Q_map_eq_of_isKInjective X g
  have hadd : DerivedCategory.Q.map (φ + ψ) =
      DerivedCategory.Q.map φ + DerivedCategory.Q.map ψ := DerivedCategory.Q.map_add
  have hQH : DerivedCategory.Q.map (homMap X (𝟙 A) (φ + ψ)) =
      DerivedCategory.Q.map (homMap X (𝟙 A) φ) +
        DerivedCategory.Q.map (homMap X (𝟙 A) ψ) := by
    rw [homMap_add_right]
    exact DerivedCategory.Q.map_add
  refine eq_add_of_mono (c' := (derivedSheafHomComparison X A B').hom)
    (derivedSheafHomComparison_naturality_id_source X A φ)
    (derivedSheafHomComparison_naturality_id_source X A ψ) ?_
  rw [← hadd, derivedSheafHomComparison_naturality_id_source, hQH]

/-- The functor `RSheafHom(A, -)` is additive. -/
instance additive_derivedSheafHom_obj
    (A : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedSheafHomBifunctor X).obj (op A)).Additive := by
  have hQ :
      ∀ A₀ : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ,
        ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A₀))).Additive := fun A₀ ↦
    additive_of_representatives _ (fun M ↦ DerivedCategory.Q.obj (kInjectiveModel X M))
      (fun M ↦ kInjectiveModelIso X M)
      (fun _ _ f g ↦ derivedSheafHom_map_add_of_isKInjective X A₀ f g)
  have := hQ (kInjectiveModel X A)
  exact Functor.additive_of_iso
    ((derivedSheafHomBifunctor X).mapIso (kInjectiveModelIso X A).symm.op)

/-- The isomorphism `derivedSheafHomComparison` is natural in the source. -/
theorem derivedSheafHomComparison_naturality_id_target
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [E.IsKInjective]
    {A A' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (φ : A' ⟶ A) :
    ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map φ).op).app
          (DerivedCategory.Q.obj E) ≫ (derivedSheafHomComparison X A' E).hom =
      (derivedSheafHomComparison X A E).hom ≫
        DerivedCategory.Q.map (homMap X φ (𝟙 E)) := by
  have h := derivedSheafHomComparison_naturality X φ (𝟙 E)
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h

/-- `RSheafHom(-, E)` is additive on morphisms to a K-injective complex. -/
private lemma derivedSheafHom_flip_map_add_of_isKInjective
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [E.IsKInjective]
    {A A' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [A.IsKInjective]
    (f g : DerivedCategory.Q.obj A' ⟶ DerivedCategory.Q.obj A) :
    ((derivedSheafHomBifunctor X).map (f + g).op).app (DerivedCategory.Q.obj E) =
      ((derivedSheafHomBifunctor X).map f.op).app (DerivedCategory.Q.obj E) +
        ((derivedSheafHomBifunctor X).map g.op).app (DerivedCategory.Q.obj E) := by
  obtain ⟨φ, rfl⟩ := exists_Q_map_eq_of_isKInjective X f
  obtain ⟨ψ, rfl⟩ := exists_Q_map_eq_of_isKInjective X g
  have hadd : DerivedCategory.Q.map (φ + ψ) =
      DerivedCategory.Q.map φ + DerivedCategory.Q.map ψ := DerivedCategory.Q.map_add
  have hQH : DerivedCategory.Q.map (homMap X (φ + ψ) (𝟙 E)) =
      DerivedCategory.Q.map (homMap X φ (𝟙 E)) +
        DerivedCategory.Q.map (homMap X ψ (𝟙 E)) := by
    rw [homMap_add_left]
    exact DerivedCategory.Q.map_add
  refine eq_add_of_mono (c' := (derivedSheafHomComparison X A' E).hom)
    (derivedSheafHomComparison_naturality_id_target X E φ)
    (derivedSheafHomComparison_naturality_id_target X E ψ) ?_
  rw [← hadd, derivedSheafHomComparison_naturality_id_target, hQH]

/-- The functor `RSheafHom(-, E)` is additive. -/
instance additive_derivedSheafHom_flip_obj
    (E : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedSheafHomBifunctor X).flip.obj E).Additive := by
  have hQ :
      ∀ (E₀ : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
        [E₀.IsKInjective],
        ((derivedSheafHomBifunctor X).flip.obj (DerivedCategory.Q.obj E₀)).Additive := fun E₀ _ ↦
    additive_of_representatives _
      (fun M ↦ op (DerivedCategory.Q.obj (kInjectiveModel X M.unop)))
      (fun M ↦ (kInjectiveModelIso X M.unop).op.symm)
      (fun _ _ f g ↦ derivedSheafHom_flip_map_add_of_isKInjective X E₀ f.unop g.unop)
  have := hQ (kInjectiveModel X E)
  exact Functor.additive_of_iso
    ((derivedSheafHomBifunctor X).flip.mapIso (kInjectiveModelIso X E))

/-- `RSheafHom(A, -)` takes multiplication by a global section on a K-injective complex to
multiplication by that section. -/
private lemma derivedSheafHom_map_globalSectionToEnd_model
    (a : ((ringSheaf X.O).obj ⋙ forget RingCat).sections)
    (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [B.IsKInjective] :
    ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map
        (globalSectionToEnd (ringSheaf X.O) a •
          𝟙 (DerivedCategory.Q.obj B)) =
      globalSectionToEnd (ringSheaf X.O) a •
        𝟙 (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).obj
          (DerivedCategory.Q.obj B)) := by
  have hQ : DerivedCategory.Q.map
      (globalSectionToEnd (ringSheaf X.O) a •
        𝟙 B) =
      globalSectionToEnd (ringSheaf X.O) a •
        𝟙 (DerivedCategory.Q.obj B) := by
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  have hQ2 : DerivedCategory.Q.map
      (homMap X (𝟙 A)
        (globalSectionToEnd (ringSheaf X.O) a •
          𝟙 B)) =
      globalSectionToEnd (ringSheaf X.O) a •
        𝟙 (DerivedCategory.Q.obj (sheafHomComplex X A B).obj) := by
    rw [homMap_globalSectionToEnd, Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
  refine eq_smul_id_of_mono (c := (derivedSheafHomComparison X A B).hom) ?_
  rw [← hQ, derivedSheafHomComparison_naturality_id_source, hQ2]

/-- The functor `RSheafHom(A, -)` takes multiplication by a global section of `O` to multiplication
by that section. -/
theorem derivedSheafHom_map_globalSectionToEnd
    (a : ((ringSheaf X.O).obj ⋙ forget RingCat).sections)
    (A M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedSheafHomBifunctor X).obj (op A)).map
        (globalSectionToEnd (ringSheaf X.O) a •
          𝟙 M) =
      globalSectionToEnd (ringSheaf X.O) a •
        𝟙 (((derivedSheafHomBifunctor X).obj (op A)).obj M) := by
  have hQ :
      ∀ (A₀ : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
        (N : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))),
        ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A₀))).map
          (globalSectionToEnd (ringSheaf X.O) a •
            𝟙 N) =
          globalSectionToEnd (ringSheaf X.O) a •
            𝟙 (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A₀))).obj N) :=
    fun A₀ N ↦
    map_smul_id_of_iso _ _ (kInjectiveModelIso X N)
      (derivedSheafHom_map_globalSectionToEnd_model X a A₀ (kInjectiveModel X N))
  exact map_smul_id_of_natIso
    ((derivedSheafHomBifunctor X).mapIso (kInjectiveModelIso X A).symm.op) _ M
    (hQ (kInjectiveModel X A) M)

end Derived

end AlgebraicGeometry.RingedSite

end
