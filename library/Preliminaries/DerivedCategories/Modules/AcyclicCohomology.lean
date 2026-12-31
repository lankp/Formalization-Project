/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations

/-!
# Triangulated functors on complexes with acyclic cohomology

Let $F \colon D(\mathcal{A}) \to D(\mathcal{B})$ be a triangulated functor and $E$ an object of
$D(\mathcal{A})$ with cohomology in the degrees $[a, b]$ such that $F(H^i(E)[0])$ has cohomology in
degree zero only, for every $i$. By the truncation triangles of $E$, the cohomology of $F(E)$ lies
in the degrees $[a, b]$, and $H^i(F(E)) \cong H^0(F(H^i(E)[0]))$ for every $i$.

## Main definitions

* `DerivedCategory.IsAcyclicFor`: the property that $F(M[0])$ has cohomology in degree zero only.
* `DerivedCategory.degreeZero`: the functor $M \mapsto H^0(F(M[0]))$.

## Main results

* `DerivedCategory.isGE_isLE_and_nonempty_homology_iso_of_isAcyclicFor`: the bounds and the
  isomorphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace DerivedCategory

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  (F : DerivedCategory A ⥤ DerivedCategory B)

/-- The object $M$ is acyclic for $F$: the cohomology of $F(M[0])$ is concentrated in degree
zero. -/
@[expose] def IsAcyclicFor (M : A) : Prop :=
  (F.obj ((singleFunctor A 0).obj M)).IsGE 0 ∧ (F.obj ((singleFunctor A 0).obj M)).IsLE 0

/-- The functor $M \mapsto H^0(F(M[0]))$. -/
@[expose] noncomputable def degreeZero : A ⥤ B :=
  singleFunctor A 0 ⋙ F ⋙ homologyFunctor B 0

variable {F} in
theorem IsAcyclicFor.of_iso {M N : A} (h : IsAcyclicFor F M) (e : M ≅ N) : IsAcyclicFor F N :=
  let e' := F.mapIso ((singleFunctor A 0).mapIso e)
  ⟨have := h.1; TStructure.t.isGE_of_iso e' 0, have := h.2; TStructure.t.isLE_of_iso e' 0⟩

/-- A zero object is carried to a zero object by $M \mapsto H^0(F(M[0]))$. -/
theorem isZero_degreeZero_obj [F.PreservesZeroMorphisms] {M : A} (hM : IsZero M) :
    IsZero ((degreeZero F).obj M) :=
  (homologyFunctor B 0).map_isZero (F.map_isZero ((singleFunctor A 0).map_isZero hM))

variable [F.CommShift ℤ]

/-- The case of an object with cohomology in one degree. -/
private theorem isGE_isLE_and_nonempty_iso_of_single (K : DerivedCategory A) (a : ℤ) [K.IsGE a]
    [K.IsLE a] (hK : IsAcyclicFor F ((homologyFunctor A a).obj K)) :
    (F.obj K).IsGE a ∧ (F.obj K).IsLE a ∧ Nonempty ((homologyFunctor B a).obj (F.obj K) ≅
      (degreeZero F).obj ((homologyFunctor A a).obj K)) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K a
  let eM : (homologyFunctor A a).obj K ≅ M :=
    (homologyFunctor A a).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso A a).app M
  let e₁ : K⟦a⟧ ≅ (singleFunctor A 0).obj ((homologyFunctor A a).obj K) :=
    (shiftFunctor _ a).mapIso e ≪≫ ((singleFunctors A).shiftIso a 0 a (by lia)).app M ≪≫
      (singleFunctor A 0).mapIso eM.symm
  let e₂ := (F.commShiftIso a).symm.app K ≪≫ F.mapIso e₁
  have := hK.1
  have := hK.2
  have h₁ : ((F.obj K)⟦a⟧).IsGE 0 := TStructure.t.isGE_of_iso e₂.symm 0
  have h₂ : ((F.obj K)⟦a⟧).IsLE 0 := TStructure.t.isLE_of_iso e₂.symm 0
  exact ⟨TStructure.t.isGE_of_shift _ a a 0, TStructure.t.isLE_of_shift _ a a 0,
    ⟨((homologyFunctor B 0).shiftIso a 0 a (by lia)).symm.app _ ≪≫ (homologyFunctor B 0).mapIso e₂⟩⟩

variable [F.IsTriangulated]

/-- The induction step. -/
private theorem isGE_isLE_and_nonempty_iso_of_triangle (T : Triangle (DerivedCategory A))
    (hT : T ∈ distTriang _) {a b : ℤ} (hab : a ≤ b) [T.obj₁.IsGE a] [T.obj₁.IsLE a]
    [T.obj₃.IsGE (a + 1)]
    (hE : ∀ i, IsAcyclicFor F ((homologyFunctor A i).obj T.obj₂))
    (h₃ : (∀ i, IsAcyclicFor F ((homologyFunctor A i).obj T.obj₃)) →
      (F.obj T.obj₃).IsGE (a + 1) ∧ (F.obj T.obj₃).IsLE b ∧ ∀ i, Nonempty
        ((homologyFunctor B i).obj (F.obj T.obj₃) ≅
          (degreeZero F).obj ((homologyFunctor A i).obj T.obj₃))) :
    (F.obj T.obj₂).IsGE a ∧ (F.obj T.obj₂).IsLE b ∧ ∀ i, Nonempty
      ((homologyFunctor B i).obj (F.obj T.obj₂) ≅
        (degreeZero F).obj ((homologyFunctor A i).obj T.obj₂)) := by
  have hFT := F.map_distinguished T hT
  have i₁ := isIso_homologyMap_mor₁_of_isGE₃ T hT a (a + 1) inferInstance (by lia)
  let e₁ := asIso ((homologyFunctor A a).map T.mor₁)
  let e₂ (i : ℤ) (hi : a < i) : (homologyFunctor A i).obj T.obj₂ ≅
      (homologyFunctor A i).obj T.obj₃ :=
    @asIso _ _ _ _ _ (isIso_homologyMap_mor₂_of_isLE₁ T hT i a inferInstance hi)
  obtain ⟨g₁, l₁, ⟨u₁⟩⟩ := isGE_isLE_and_nonempty_iso_of_single F T.obj₁ a ((hE a).of_iso e₁.symm)
  obtain ⟨g₃, l₃, u₃⟩ := h₃ fun i ↦ by
    by_cases hi : a < i
    · exact (hE i).of_iso (e₂ i hi)
    · have h0 := F.map_isZero ((singleFunctor A 0).map_isZero (isZero_of_isGE T.obj₃ (a + 1) i
        (by lia)))
      exact ⟨(isGE_iff _ _).2 fun j _ ↦ Functor.map_isZero _ h0,
        (isLE_iff _ _).2 fun j _ ↦ Functor.map_isZero _ h0⟩
  have hge : (F.obj T.obj₂).IsGE a := TStructure.t.isGE₂ _ hFT a g₁
    (have := g₃; TStructure.t.isGE_of_ge (F.obj T.obj₃) a (a + 1))
  refine ⟨hge, TStructure.t.isLE₂ _ hFT b
    (have := l₁; TStructure.t.isLE_of_le (F.obj T.obj₁) a b) l₃, fun i ↦ ?_⟩
  obtain hi | rfl | hi := lt_trichotomy i a
  · have : T.obj₂.IsGE a := TStructure.t.isGE₂ _ hT a inferInstance
      (TStructure.t.isGE_of_ge _ a (a + 1))
    exact ⟨(isZero_of_isGE _ a i hi).iso (isZero_degreeZero_obj F (isZero_of_isGE T.obj₂ a i hi))⟩
  · have := isIso_homologyMap_mor₁_of_isGE₃ _ hFT i (i + 1) g₃ (by lia)
    exact ⟨(asIso ((homologyFunctor B i).map (F.mapTriangle.obj T).mor₁)).symm ≪≫ u₁ ≪≫
      (degreeZero F).mapIso e₁⟩
  · have := isIso_homologyMap_mor₂_of_isLE₁ _ hFT i a l₁ hi
    exact ⟨asIso ((homologyFunctor B i).map (F.mapTriangle.obj T).mor₂) ≪≫ (u₃ i).some ≪≫
      (degreeZero F).mapIso (e₂ i hi).symm⟩

/-- Let $E$ have cohomology in the degrees $[a, b]$, and let every $H^i(E)$ be acyclic for the
triangulated functor $F$. Then $F(E)$ has cohomology in the degrees $[a, b]$, and
$H^i(F(E)) \cong H^0(F(H^i(E)[0]))$. -/
theorem isGE_isLE_and_nonempty_homology_iso_of_isAcyclicFor (E : DerivedCategory A) (a b : ℤ)
    [hGE : E.IsGE a] [hLE : E.IsLE b]
    (hE : ∀ i, IsAcyclicFor F ((homologyFunctor A i).obj E)) :
    (F.obj E).IsGE a ∧ (F.obj E).IsLE b ∧ ∀ i, Nonempty ((homologyFunctor B i).obj (F.obj E) ≅
      (degreeZero F).obj ((homologyFunctor A i).obj E)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b < a + n := ⟨(b + 1 - a).toNat, by lia⟩
  induction n generalizing E a with
  | zero =>
    have h0 : IsZero E := TStructure.t.isZero E b a (by lia)
    have h1 := F.map_isZero h0
    exact ⟨(isGE_iff _ _).2 fun i _ ↦ Functor.map_isZero _ h1,
      (isLE_iff _ _).2 fun i _ ↦ Functor.map_isZero _ h1,
      fun i ↦ ⟨(Functor.map_isZero _ h1).iso (isZero_degreeZero_obj F (Functor.map_isZero _ h0))⟩⟩
  | succ n ih =>
    by_cases hab : b < a
    · exact ih E a hE (by lia)
    let T := (TStructure.t.triangleLTGE (a + 1)).obj E
    have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished (a + 1) E
    have : T.obj₁.IsLE a := TStructure.t.isLE_truncLT_obj E (a + 1) a (by lia)
    have : T.obj₁.IsGE a := inferInstanceAs ((TStructure.t.truncLT (a + 1)).obj E |>.IsGE a)
    have : T.obj₃.IsGE (a + 1) := inferInstanceAs (TStructure.t.IsGE _ _)
    have : T.obj₃.IsLE b := inferInstanceAs ((TStructure.t.truncGE (a + 1)).obj E |>.IsLE b)
    exact isGE_isLE_and_nonempty_iso_of_triangle F T hT (by lia) hE
      fun h ↦ ih T.obj₃ (a + 1) h (by lia)

end DerivedCategory
