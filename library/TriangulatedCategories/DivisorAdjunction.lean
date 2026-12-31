/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.ProjectionFormulaComparisonMap
public import TriangulatedCategories.ProjectiveLineOverDivisor

/-!
# The right adjoint of the direct image from a divisor

Let $i_*$ be the direct image from a divisor with ideal $N$ and inverse ideal $M$, let $i^*$ be its
left and $i^\flat$ its right adjoint.  The triangle $N \to \mathcal{O} \to i_*i^*\mathcal{O}$ of the
unit determines the triangle $i_*i^\flat K \to K \to K \otimes M$ of the counit.

## Main results

* `DCAG.CayleyTrick.exists_distinguished_counit`: the triangle of the counit.
-/

@[expose] public noncomputable section

namespace DCAG.CayleyTrick

open CategoryTheory Limits Pretriangulated MonoidalCategory CategoricalPreliminaries

section Shift

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {g : D ⥤ C}
  [g.CommShift ℤ]

/-- If the direct image detects isomorphisms among the endomorphisms of $X$ whose image has a left
inverse, it does so for each shift of $X$. -/
theorem isIso_of_split_push_shift {X : D}
    (hs : ∀ s : X ⟶ X, (∃ t, g.map s ≫ t = 𝟙 _) → IsIso s) (n : ℤ) (s : X⟦n⟧ ⟶ X⟦n⟧)
    (t : g.obj (X⟦n⟧) ⟶ g.obj (X⟦n⟧)) (h : g.map s ≫ t = 𝟙 _) : IsIso s := by
  let κ := (g.commShiftIso n).app X
  let σ := (shiftFunctor D n).preimage s
  have hσ : σ⟦n⟧' = s := (shiftFunctor D n).map_preimage s
  have hκ : κ.hom ≫ (g.map σ)⟦n⟧' = g.map s ≫ κ.hom := by
    rw [← hσ]
    exact (g.commShiftIso_hom_naturality σ n).symm
  have : IsIso σ := hs σ ⟨(shiftFunctor C n).preimage (κ.inv ≫ t ≫ κ.hom), by
    refine (shiftFunctor C n).map_injective ?_
    rw [Functor.map_comp, Functor.map_preimage]
    refine Eq.trans ?_ ((shiftFunctor C n).map_id _).symm
    rw [← cancel_epi κ.hom, reassoc_of% hκ, Iso.hom_inv_id_assoc, reassoc_of% h]
    exact (Category.comp_id _).symm⟩
  rw [← hσ]
  infer_instance

end Shift

section Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The terms of a distinguished triangle can be replaced by isomorphic objects. -/
theorem exists_distinguished_of_iso {T : Triangle D} (hT : T ∈ distTriang D) {X Y Z : D}
    (x : X ≅ T.obj₁) (y : Y ≅ T.obj₂) (z : Z ≅ T.obj₃) :
    ∃ (u : X ⟶ Y) (v : Y ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk u v w ∈ distTriang D :=
  ⟨x.hom ≫ T.mor₁ ≫ y.inv, y.hom ≫ T.mor₂ ≫ z.inv, z.hom ≫ T.mor₃ ≫ x.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ x y z (by simp) (by simp)
      (by simp [← Functor.map_comp]))⟩

/-- **The cone of the unit $K \to i^\flat i_*K$.**  Let $K \to i^\flat i_*K \to F$ be a triangle.
Then $F$ is the cone of the unit if there is no nonzero morphism from $K$ to $F$ and each
endomorphism of $K$ whose direct image has a left inverse is invertible: the first morphism of the
triangle and the unit differ by an automorphism of $K$. -/
theorem nonempty_cone_unit_iso {g : D ⥤ C} {r : C ⥤ D} (adjr : g ⊣ r) {K F B : D}
    {s : K ⟶ r.obj (g.obj K)} {v : r.obj (g.obj K) ⟶ F} {w : F ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk s v w ∈ distTriang D) (h₀ : ∀ k : K ⟶ F, k = 0)
    (hs : ∀ k : K ⟶ K, (∃ t, g.map k ≫ t = 𝟙 _) → IsIso k) {b : r.obj (g.obj K) ⟶ B}
    {d : B ⟶ K⟦(1 : ℤ)⟧} (hB : Triangle.mk (adjr.unit.app K) b d ∈ distTriang D) :
    Nonempty (B ≅ F) := by
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ hT (adjr.unit.app K) (h₀ _)
  dsimp at k hk
  have : IsIso k := hs k ⟨g.map s ≫ adjr.counit.app _, by
    rw [← Functor.map_comp_assoc, ← hk, adjr.left_triangle_components]⟩
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism _ _ hB hT k (𝟙 _)
    ((Category.comp_id _).trans hk)
  have : IsIso c := isIso₃_of_isIso₁₂ (Triangle.homMk (Triangle.mk (adjr.unit.app K) b d)
    (Triangle.mk s v w) k (𝟙 _) c ((Category.comp_id _).trans hk) hc₁ hc₂) hB hT
      (inferInstanceAs (IsIso k)) (inferInstanceAs (IsIso (𝟙 _)))
  exact ⟨asIso c⟩

end Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {f : C ⥤ D} {g : D ⥤ C} [f.Monoidal] (adj : f ⊣ g)
  [∀ K M, IsIso (adj.projectionMap K M)] {r : C ⥤ D} (adjr : g ⊣ r) {N M : C}

section RightAdjoint

variable [SymmetricCategory D] [HasShift D ℤ] [∀ X : D, (tensorRight X).CommShift ℤ]
  (i₀ : r.obj (𝟙_ C) ≅ (f.obj M)⟦(-1 : ℤ)⟧)

include i₀ in
/-- If $i^\flat\mathcal{O} \cong i^*M[-1]$, then
$i_*i^\flat K \cong i_*(i^*K \otimes i^*M)[-1]$. -/
theorem nonempty_push_rightAdjoint [HasShift C ℤ] [g.CommShift ℤ] (K : C)
    [IsIso (adj.comparisonMap adjr K (𝟙_ C))] :
    Nonempty (g.obj (r.obj K) ≅ (g.obj (f.obj K ⊗ f.obj M))⟦(-1 : ℤ)⟧) :=
  ⟨g.mapIso ((asIso (adj.comparisonMap adjr K (𝟙_ C)) ≪≫ r.mapIso (ρ_ K)).symm ≪≫
    whiskerLeftIso _ i₀ ≪≫ β_ _ _ ≪≫
      ((tensorRight (f.obj K)).commShiftIso (-1 : ℤ)).app (f.obj M) ≪≫
        (shiftFunctor D (-1 : ℤ)).mapIso (β_ _ _)) ≪≫ (g.commShiftIso (-1 : ℤ)).app _⟩

variable [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [∀ X : D, (tensorRight X).IsTriangulated]

include i₀ in
/-- **The cohomology of $i^\flat i_*K$.**  Let the cone of $i^*i_*K \to K$ be
$i^*N \otimes K[2]$, and let $i^\flat\mathcal{O} \cong i^*M[-1]$.  Then there is a triangle
$K \to i^\flat i_*K \to K \otimes i^*M[-1]$. -/
theorem exists_distinguished_right_push {K Q : D} [IsIso (adj.comparisonMap adjr (g.obj K) (𝟙_ C))]
    {q : K ⟶ Q} {d : Q ⟶ (f.obj (g.obj K))⟦(1 : ℤ)⟧}
    (hQ : Triangle.mk (adj.counit.app K) q d ∈ distTriang D)
    (n : Q ≅ (f.obj N ⊗ K)⟦(2 : ℤ)⟧) (e : N ⊗ M ≅ 𝟙_ C) :
    ∃ (s : K ⟶ r.obj (g.obj K)) (v : r.obj (g.obj K) ⟶ (K ⊗ f.obj M)⟦(-1 : ℤ)⟧)
      (w : (K ⊗ f.obj M)⟦(-1 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧), Triangle.mk s v w ∈ distTriang D := by
  let T := tensorRight (f.obj M)
  let S := shiftFunctor D (-1 : ℤ)
  let k : (f.obj N ⊗ K) ⊗ f.obj M ≅ K := whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso K (Functor.Monoidal.μIso f _ _ ≪≫ f.mapIso e ≪≫
      (Functor.Monoidal.εIso f).symm) ≪≫ ρ_ K
  let x : S.obj (S.obj (Q ⊗ f.obj M)) ≅ K := S.mapIso (S.mapIso (T.mapIso n ≪≫
    (T.commShiftIso (2 : ℤ)).app _ ≪≫ (shiftFunctor D (2 : ℤ)).mapIso k)) ≪≫
      ((shiftFunctorAdd' D (-1 : ℤ) (-1) (-2) (by lia)).app _).symm ≪≫
        ((shiftEquiv D (2 : ℤ)).unitIso.app K).symm
  let y : r.obj (g.obj K) ≅ S.obj (f.obj (g.obj K) ⊗ f.obj M) :=
    (asIso (adj.comparisonMap adjr (g.obj K) (𝟙_ C)) ≪≫ r.mapIso (ρ_ (g.obj K))).symm ≪≫
      whiskerLeftIso _ i₀ ≪≫ β_ _ _ ≪≫
        ((tensorRight (f.obj (g.obj K))).commShiftIso (-1 : ℤ)).app (f.obj M) ≪≫ S.mapIso (β_ _ _)
  exact exists_distinguished_of_iso (inv_rot_of_distTriang _ (inv_rot_of_distTriang _
    (inv_rot_of_distTriang _ (inv_rot_of_distTriang _ (T.map_distinguished _ hQ))))) x.symm y
      (Iso.refl _)

end RightAdjoint

variable [SymmetricCategory C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ X : C, (tensorRight X).CommShift ℤ] [∀ X : C, (tensorRight X).IsTriangulated]
  (e : N ⊗ M ≅ 𝟙_ C) {a : N ⟶ 𝟙_ C} {b : g.obj (f.obj (𝟙_ C)) ⟶ N⟦(1 : ℤ)⟧}
  (hj : Triangle.mk a (adj.unit.app (𝟙_ C)) b ∈ distTriang C)

/-- The canonical morphism $\mathcal{O} \to M$ for an ideal $a \colon N \to \mathcal{O}$ with
inverse $M$. -/
def inverseIdealSection (e : N ⊗ M ≅ 𝟙_ C) (a : N ⟶ 𝟙_ C) : 𝟙_ C ⟶ M :=
  e.inv ≫ a ▷ M ≫ (λ_ M).hom

include hj in
/-- The ideal acts by zero on a direct image. -/
theorem whiskerRight_ideal_push (Y : D) : a ▷ g.obj Y = 0 := by
  obtain ⟨v, hT⟩ := exists_distinguished_unit adj hj (g.obj Y)
  have h : (a ▷ g.obj Y ≫ (λ_ _).hom) ≫ adj.unit.app (g.obj Y) = 0 :=
    comp_distTriang_mor_zero₁₂ _ hT
  have h' := congrArg (· ≫ g.map (adj.counit.app Y)) h
  simp only [Category.assoc, adj.right_triangle_components, zero_comp] at h'
  rw [← cancel_mono (λ_ (g.obj Y)).hom, zero_comp]
  exact (congrArg _ (Category.comp_id _)).symm.trans h'

include hj in
/-- A morphism from a direct image to the unit object vanishes in $M$. -/
theorem comp_inverseIdealSection_eq_zero {Y : D} (k : g.obj Y ⟶ 𝟙_ C) :
    k ≫ inverseIdealSection e a = 0 := by
  have h₁ : g.obj Y ◁ a = 0 := by
    rw [← cancel_epi (β_ N (g.obj Y)).hom, comp_zero, ← BraidedCategory.braiding_naturality_left,
      whiskerRight_ideal_push adj hj, zero_comp]
  have h₂ : g.obj Y ◁ (a ▷ M) = 0 := by
    have h : (g.obj Y ◁ a) ▷ M = 0 := by
      rw [h₁]
      exact (tensorRight M).map_zero _ _
    rw [← cancel_epi (α_ _ _ _).hom, comp_zero, ← associator_naturality_middle, h, zero_comp]
  have h₃ : k ≫ e.inv = (ρ_ _).inv ≫ g.obj Y ◁ e.inv ≫ k ▷ (N ⊗ M) ≫ (λ_ _).hom := by
    rw [whisker_exchange_assoc, leftUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc,
      Iso.inv_hom_id_assoc]
  rw [inverseIdealSection, reassoc_of% h₃, ← leftUnitor_naturality_assoc, ← whisker_exchange_assoc,
    reassoc_of% h₂]
  simp

section

variable [HasShift D ℤ] [g.CommShift ℤ]

include adj hj in
/-- The triangle $i_*(i^*M[-1]) \to \mathcal{O} \to M$. -/
theorem exists_distinguished_inverseIdealSection :
    ∃ (φ : g.obj ((f.obj M)⟦(-1 : ℤ)⟧) ⟶ 𝟙_ C) (d : M ⟶ (g.obj ((f.obj M)⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧),
      Triangle.mk φ (inverseIdealSection e a) d ∈ distTriang C := by
  obtain ⟨v, hT⟩ := exists_distinguished_unit adj hj M
  have hT₁ : Triangle.mk (inverseIdealSection e a) (adj.unit.app M) (v ≫ e.hom⟦(1 : ℤ)⟧') ∈
      distTriang C := isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e.symm (Iso.refl _)
        (Iso.refl _) (by simp [inverseIdealSection]) (by simp)
          (by simp [← Functor.map_comp]))
  let κ := (g.commShiftIso (-1 : ℤ)).app (f.obj M)
  refine ⟨κ.hom ≫ (Triangle.mk (inverseIdealSection e a) (adj.unit.app M)
    (v ≫ e.hom⟦(1 : ℤ)⟧')).invRotate.mor₁, (Triangle.mk (inverseIdealSection e a)
      (adj.unit.app M) (v ≫ e.hom⟦(1 : ℤ)⟧')).invRotate.mor₃ ≫ κ.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ (inv_rot_of_distTriang _ hT₁) _ ?_⟩
  exact Triangle.isoMk _ _ κ (Iso.refl _) (Iso.refl _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (((shiftFunctor C (1 : ℤ)).map_comp _ _).symm.trans
        ((congrArg _ κ.inv_hom_id).trans ((shiftFunctor C (1 : ℤ)).map_id _)))).trans
        (Category.comp_id _))).trans (Category.id_comp _).symm)

end

variable [Preadditive D] (h₀ : ∀ k : 𝟙_ D ⟶ r.obj (𝟙_ C), k = 0)

include adj adjr e h₀ in
/-- If $i^\flat\mathcal{O}$ has no sections, there is no nonzero morphism $i_*i^*M \to M$. -/
theorem eq_zero_of_push_pull_inverseIdeal (k : g.obj (f.obj M) ⟶ M) : k = 0 := by
  let c : g.obj (f.obj (𝟙_ C)) ⊗ M ≅ g.obj (f.obj M) := β_ _ _ ≪≫
    asIso (adj.projectionMap _ _) ≪≫ g.mapIso ((Functor.Monoidal.μIso f _ _) ≪≫ f.mapIso (ρ_ M))
  rw [← cancel_epi c.hom, comp_zero]
  refine eq_zero_of_forall_tensor_inverse (β_ _ _ ≪≫ e) (fun l ↦ ?_) _
  rw [← cancel_mono (β_ _ _ ≪≫ e).hom, zero_comp,
    ← cancel_epi (g.map (Functor.Monoidal.εIso f).hom), comp_zero]
  exact (adjr.homEquiv _ _).injective ((h₀ _).trans (h₀ _).symm)

variable [HasShift D ℤ] [g.CommShift ℤ] (i₀ : r.obj (𝟙_ C) ≅ (f.obj M)⟦(-1 : ℤ)⟧)
  (hs : ∀ s : f.obj M ⟶ f.obj M, (∃ t, g.map s ≫ t = 𝟙 _) → IsIso s)

include adj e hj h₀ i₀ hs in
/-- The triangle $i_*i^\flat\mathcal{O} \to \mathcal{O} \to M$ of the counit. -/
theorem exists_distinguished_counit_tensorUnit :
    ∃ h : M ⟶ (g.obj (r.obj (𝟙_ C)))⟦(1 : ℤ)⟧,
      Triangle.mk (adjr.counit.app (𝟙_ C)) (inverseIdealSection e a) h ∈ distTriang C := by
  obtain ⟨φ, d, hφ⟩ := exists_distinguished_inverseIdealSection adj e hj
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ _ hφ (adjr.counit.app (𝟙_ C))
    (comp_inverseIdealSection_eq_zero adj e hj _)
  dsimp only [Triangle.mk_mor₁, Triangle.mk_obj₁, Functor.comp_obj, Functor.id_obj] at t ht
  let ψ := adjr.homEquiv _ _ φ
  have hψ : g.map ψ ≫ adjr.counit.app (𝟙_ C) = φ :=
    (adjr.homEquiv_counit (g := ψ)).symm.trans (Equiv.symm_apply_apply _ _)
  have h₁ : (g.map ψ ≫ t - 𝟙 _) ≫ φ = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, ← ht, hψ, Category.id_comp, sub_self]
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₁ _ hφ ((g.map ψ ≫ t - 𝟙 _)⟦(1 : ℤ)⟧') (by
    dsimp only [Triangle.mk_mor₁]
    rw [← Functor.map_comp, h₁, Functor.map_zero])
  have hk₀ : k = 0 := by
    let κ : g.obj (f.obj M) ≅ (g.obj ((f.obj M)⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ :=
      g.mapIso ((shiftEquiv D (1 : ℤ)).counitIso.app _).symm ≪≫ (g.commShiftIso (1 : ℤ)).app _
    rw [← cancel_epi κ.hom, comp_zero]
    exact eq_zero_of_push_pull_inverseIdeal adj adjr e h₀ _
  have h₂ : g.map ψ ≫ t = 𝟙 _ := by
    rw [← sub_eq_zero]
    refine (shiftFunctor C (1 : ℤ)).map_injective ?_
    rw [hk, hk₀, zero_comp, Functor.map_zero]
  have := isIso_of_split_push_shift hs (-1) (ψ ≫ i₀.hom) (g.map i₀.inv ≫ t) (by
    rw [← Functor.map_comp_assoc, Category.assoc, i₀.hom_inv_id, Category.comp_id, h₂])
  have : IsIso ψ := IsIso.of_isIso_comp_right ψ i₀.hom
  refine ⟨d ≫ (g.map ψ)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hφ _ ?_⟩
  exact Triangle.isoMk _ _ (g.mapIso (asIso ψ)).symm (Iso.refl _) (Iso.refl _)
    (by simp [← hψ]) (by simp) (by simp)

include adj e hj h₀ i₀ hs in
/-- **The triangle of the counit for a divisor**: $i_*i^\flat K \to K \to K \otimes M$ is
distinguished if the comparison $i^*K \otimes i^\flat\mathcal{O} \to i^\flat K$ is invertible. -/
theorem exists_distinguished_counit (K : C) [IsIso (adj.comparisonMap adjr K (𝟙_ C))] :
    ∃ (m : K ⟶ K ⊗ M) (h : K ⊗ M ⟶ (g.obj (r.obj K))⟦(1 : ℤ)⟧),
      Triangle.mk (adjr.counit.app K) m h ∈ distTriang C := by
  obtain ⟨h, hT⟩ := exists_distinguished_counit_tensorUnit adj adjr e hj h₀ i₀ hs
  let c : f.obj K ⊗ r.obj (𝟙_ C) ≅ r.obj K :=
    asIso (adj.comparisonMap adjr K (𝟙_ C)) ≪≫ r.mapIso (ρ_ K)
  have hc : adj.projectionMap K (r.obj (𝟙_ C)) ≫ g.map c.hom ≫ adjr.counit.app K =
      K ◁ adjr.counit.app (𝟙_ C) ≫ (ρ_ K).hom := by
    have h : g.map (adj.comparisonMap adjr K (𝟙_ C)) ≫ adjr.counit.app _ =
        inv (adj.projectionMap K _) ≫ K ◁ adjr.counit.app _ :=
      (adjr.homEquiv_counit (g := adj.comparisonMap adjr K (𝟙_ C))).symm.trans
        (Equiv.symm_apply_apply _ _)
    have h' := adjr.counit.naturality (ρ_ K).hom
    dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h h'
    simp only [c, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
      h', reassoc_of% h, IsIso.hom_inv_id_assoc]
  let l : g.obj (r.obj (𝟙_ C)) ⊗ K ≅ g.obj (r.obj K) :=
    β_ _ _ ≪≫ asIso (adj.projectionMap K _) ≪≫ g.mapIso c
  have hl : l.hom ≫ adjr.counit.app K = adjr.counit.app (𝟙_ C) ▷ K ≫ (λ_ K).hom := by
    simp only [l, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc, hc]
    rw [← BraidedCategory.braiding_naturality_left_assoc]
    exact congrArg (_ ≫ ·) (braiding_rightUnitor K)
  let T := (tensorRight K).mapTriangle.obj (Triangle.mk (adjr.counit.app (𝟙_ C))
    (inverseIdealSection e a) h)
  refine ⟨(λ_ K).inv ≫ T.mor₂ ≫ (β_ _ _).hom, (β_ _ _).hom ≫ T.mor₃ ≫ l.hom⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ ((tensorRight K).map_distinguished _ hT) _ ?_⟩
  exact Triangle.isoMk _ _ l.symm (λ_ K).symm (β_ _ _)
    ((Iso.eq_inv_comp l).2 (by
      dsimp only [Triangle.mk_mor₁, Iso.symm_hom]
      rw [reassoc_of% hl, Iso.hom_inv_id, Category.comp_id]
      rfl)) (by simp [T]) (by simp [T, ← Functor.map_comp])

include hj in
/-- Let $C$ be the cone of the counit $i^*i_*K \to K$.  Then $i_*C \cong i_*(i^*N \otimes K)[2]$. -/
theorem nonempty_push_cone_counit [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [g.IsTriangulated] [IsTriangulated C] {K Q : D} {q : K ⟶ Q}
    {d : Q ⟶ (f.obj (g.obj K))⟦(1 : ℤ)⟧}
    (hQ : Triangle.mk (adj.counit.app K) q d ∈ distTriang D) :
    Nonempty (g.obj Q ≅ (g.obj (f.obj N ⊗ K))⟦(2 : ℤ)⟧) := by
  obtain ⟨v, hT⟩ := exists_distinguished_unit adj hj (g.obj K)
  obtain ⟨l⟩ := nonempty_iso_of_retraction (adj.right_triangle_components K)
    (inv_rot_of_distTriang _ (g.map_distinguished _ hQ)) (rot_of_distTriang _ hT)
  exact ⟨((shiftEquiv C (1 : ℤ)).counitIso.app _).symm ≪≫ (shiftFunctor C (1 : ℤ)).mapIso l ≪≫
    ((shiftFunctorAdd' C (1 : ℤ) 1 2 (by lia)).app _).symm ≪≫
      (shiftFunctor C (2 : ℤ)).mapIso (asIso (adj.projectionMap _ _))⟩

end DCAG.CayleyTrick
