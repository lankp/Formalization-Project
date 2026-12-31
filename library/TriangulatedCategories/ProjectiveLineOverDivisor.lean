/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.Categories.Adjunction.CounitHomExt
public import Preliminaries.Categories.Monoidal.InversePairs
public import Preliminaries.Categories.Monoidal.ProjectionFormulaComparisonMap
public import TriangulatedCategories.EquivalenceOn
public import TriangulatedCategories.SemiorthogonalComparison
public import TriangulatedCategories.Triangulated

/-!
# Semiorthogonal decompositions for a projective line bundle in a divisor

Let $\pi \colon H \to A$ be a morphism, $j \colon D \to H$ a divisor and $p \colon D \to Z$ a
projective line bundle over a closed subscheme of $A$.  The derived categories are symmetric
monoidal triangulated categories here, and the direct and inverse images are adjoint functors with
projection formula.  The functor $j_*p^*$ is fully faithful, and its image and that of $\pi^*$ are
the parts of a semiorthogonal decomposition.

## Main results

* `DCAG.CayleyTrick.isIso_comp_unit_of_cone`: the unit $G \to p_*j^\flat j_*p^*G$ is invertible if
  the cone of $p^*G \to j^\flat j_*p^*G$ is $p^*G \otimes \mathcal{N}[-1]$.
* `DCAG.CayleyTrick.extensionProduct_pull_divisorPart`: each object is an extension of some
  $j_*p^*G$ by some $\pi^*X \otimes L$.
* `DCAG.CayleyTrick.extensionProduct_divisorPart_pull`: each object is an extension of some
  $\pi^*X$ by some $j_*p^*G$.

## References

* [Orl05] D. Orlov, *Triangulated categories of singularities and equivalences between
  Landau–Ginzburg models*, Section 2.
* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Section 2.
-/

@[expose] public noncomputable section

namespace DCAG.CayleyTrick

open CategoryTheory Limits Pretriangulated MonoidalCategory CategoricalPreliminaries
  _root_.DCAG.Equivalence

section Retraction

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- If $r$ is a retraction of $s$, the fibre of $r$ is the cone of $s$. -/
theorem nonempty_iso_of_retraction {X Y F Q : C} {s : X ⟶ Y} {r : Y ⟶ X} (h : s ≫ r = 𝟙 X)
    {i : F ⟶ Y} {d : X ⟶ F⟦(1 : ℤ)⟧} (hF : Triangle.mk i r d ∈ distTriang C)
    {q : Y ⟶ Q} {e : Q ⟶ X⟦(1 : ℤ)⟧} (hQ : Triangle.mk s q e ∈ distTriang C) :
    Nonempty (F ≅ Q) := by
  have o := Triangulated.someOctahedron h hQ (rot_of_distTriang _ hF)
    (contractible_distinguished X)
  have h' := (Triangle.isZero₂_iff_isIso₃ _ o.mem).1 (isZero_zero C)
  exact ⟨(shiftFunctor C (1 : ℤ)).preimageIso (@asIso _ _ (F⟦(1 : ℤ)⟧) (Q⟦(1 : ℤ)⟧) _ h')⟩

/-- If there is no nonzero morphism from an object of $P$ to one of $U$, then the extensions of
objects of $U$ by objects of $P$ form a triangulated subcategory. -/
theorem isTriangulated_extensionProduct {P U : ObjectProperty C} [P.IsTriangulated]
    [U.IsTriangulated] [P.IsClosedUnderIsomorphisms] [U.IsClosedUnderIsomorphisms]
    (h : U ≤ P.rightOrthogonal) : (P.extensionProduct U).IsTriangulated := by
  have key : U.extensionProduct P ≤ P.extensionProduct U := by
    rintro X ⟨Y, Z, f, g, k, hT, hY, hZ⟩
    obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ _ hT (𝟙 Z)
      (by simpa using h _ (U.le_shift 1 _ hY) k hZ)
    obtain ⟨Q, q, e, hQ⟩ := distinguished_cocone_triangle s
    obtain ⟨i⟩ := nonempty_iso_of_retraction hs.symm hT hQ
    exact ⟨Z, Q, s, q, e, hQ, hZ, U.prop_of_iso i hY⟩
  have hP : P.extensionProduct P ≤ P := P.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl
  have hU : U.extensionProduct U ≤ U := U.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl
  have hE : (P.extensionProduct U).extensionProduct (P.extensionProduct U) ≤
      P.extensionProduct U := by
    rw [ObjectProperty.extensionProduct_assoc, ← ObjectProperty.extensionProduct_assoc U P U]
    refine (ObjectProperty.monotone_extensionProduct_right _
      (ObjectProperty.monotone_extensionProduct_left _ key)).trans ?_
    rw [ObjectProperty.extensionProduct_assoc P U U, ← ObjectProperty.extensionProduct_assoc]
    exact (ObjectProperty.monotone_extensionProduct_left _ hP).trans
      (ObjectProperty.monotone_extensionProduct_right _ hU)
  have : (P.extensionProduct U).IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦
    hE _ ⟨_, _, _, _, _, hT, h₁, h₃⟩
  have : (P.extensionProduct U).ContainsZero := by
    obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
    exact ⟨Z, hZ, ObjectProperty.le_extensionProduct_left _ _ hPZ⟩
  exact { }

end Retraction

section Unit

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- The left adjoint is bijective on the morphisms to $Y$ if the unit at $Y$ is invertible. -/
theorem bijective_map_of_isIso_unit (X Y : C) [IsIso (adj.unit.app Y)] :
    Function.Bijective (F.map : (X ⟶ Y) → _) := by
  have h : (F.map : (X ⟶ Y) → _) =
      (adj.homEquiv X (F.obj Y)).symm ∘ fun k ↦ k ≫ adj.unit.app Y := by
    ext k
    simp [adj.homEquiv_counit]
  rw [h]
  refine (Equiv.bijective _).comp ⟨fun k l h ↦ (cancel_mono _).1 h, fun k ↦ ?_⟩
  exact ⟨k ≫ inv (adj.unit.app Y), by simp⟩

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]

/-- The objects at which the unit of an adjunction of exact functors is invertible form a
triangulated subcategory.  So the unit is invertible on a subcategory if it is on generators. -/
theorem isIso_unit_of_generators {P S : ObjectProperty C}
    (hS : ∀ (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms], S ≤ Q → P ≤ Q)
    (h : ∀ X, S X → IsIso (adj.unit.app X)) (X : C) (hX : P X) : IsIso (adj.unit.app X) := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let τ : Trinatural (𝟭 C) (F ⋙ G) :=
    { adj.unit with
      comm_shift := fun X n ↦ NatTrans.shift_app_comm adj.unit n X
      triangle_lift := fun T hT ↦ ⟨Triangle.homMk _ _ (adj.unit.app _) (adj.unit.app _)
        (adj.unit.app _) (adj.unit.naturality _) (adj.unit.naturality _) (by
          have h₁ := adj.unit.naturality T.mor₃
          have h₂ := NatTrans.shift_app_comm adj.unit (1 : ℤ) T.obj₁
          dsimp at h₁ h₂ ⊢
          simp_all), rfl, rfl, rfl⟩ }
  exact hS τ.isoLocus h X hX

end Unit

section EssImage

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- A composition of equivalences between subcategories is one. -/
theorem isEquivalenceOn_comp {P : ObjectProperty C} {R : ObjectProperty D} {Q : ObjectProperty E}
    [Q.IsClosedUnderIsomorphisms] {F : C ⥤ D} {T : D ⥤ E} (hF : IsEquivalenceOn P R F)
    (hT : IsEquivalenceOn R Q T) : IsEquivalenceOn P Q (F ⋙ T) :=
  have := hF.choose_spec
  have := hT.choose_spec
  isEquivalenceOn_of_iso (R.lift (P.ι ⋙ F) (fun X ↦ hF.choose X.obj X.property) ⋙
    Q.lift (R.ι ⋙ T) (fun X ↦ hT.choose X.obj X.property)) (Iso.refl _)

/-- Let $F$ be fully faithful on $P$.  Then $T \circ F$ is an equivalence from $P$ to $Q$ if and
only if $T$ is one from the image of $P$ to $Q$. -/
theorem isEquivalenceOn_comp_iff_essImage {P : ObjectProperty C} {Q : ObjectProperty E}
    [Q.IsClosedUnderIsomorphisms] {F : C ⥤ D} {T : D ⥤ E}
    (hF : ∀ X Y, P Y → Function.Bijective (F.map : (X ⟶ Y) → _)) :
    IsEquivalenceOn P Q (F ⋙ T) ↔ IsEquivalenceOn (P.ι ⋙ F).essImage Q T := by
  constructor
  · refine fun h ↦ isEquivalenceOn_of_fullyFaithfulOn (fullyFaithfulOn_of_bijective ?_ ?_) ?_
    · rintro _ ⟨X, ⟨e⟩⟩
      exact Q.prop_of_iso (T.mapIso e) (h.prop_obj _ X.property)
    · rintro A B ⟨X, ⟨e⟩⟩ ⟨Y, ⟨f⟩⟩
      have hT := (Function.Bijective.of_comp_iff (T.map : (F.obj X.obj ⟶ F.obj Y.obj) → _)
        (hF X.obj Y.obj Y.property)).1 (h.fullyFaithfulOn.map_bijective X.property Y.property)
      have : (T.map : (A ⟶ B) → _) =
          ((T.mapIso e).homCongr (T.mapIso f)) ∘ T.map ∘ (e.homCongr f).symm := by
        ext k
        simp only [Function.comp_apply, Iso.homCongr_apply, Iso.homCongr_symm, Iso.symm_inv,
          Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
        rw [← T.map_comp_assoc, ← T.map_comp]
        simp
      rw [this]
      exact (Equiv.bijective _).comp (hT.comp (Equiv.bijective _))
    · intro Y hY
      obtain ⟨X, hX, e⟩ := h.exists_iso hY
      exact ⟨F.obj X, ⟨⟨X, hX⟩, ⟨Iso.refl _⟩⟩, e⟩
  · have hP {X : C} (hX : P X) : (P.ι ⋙ F).essImage (F.obj X) := ⟨⟨X, hX⟩, ⟨Iso.refl _⟩⟩
    refine fun h ↦ isEquivalenceOn_of_fullyFaithfulOn (fullyFaithfulOn_of_bijective
      (fun X hX ↦ h.prop_obj _ (hP hX)) fun X Y hX hY ↦
        (h.fullyFaithfulOn.map_bijective (hP hX) (hP hY)).comp (hF X Y hY)) fun Y hY ↦ ?_
    obtain ⟨_, ⟨X, ⟨e⟩⟩, ⟨f⟩⟩ := h.exists_iso hY
    exact ⟨X.obj, X.property, ⟨f ≪≫ (T.mapIso e).symm⟩⟩

end EssImage

section Bundle

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [SymmetricCategory C] [SymmetricCategory D] {f : C ⥤ D} {g : D ⥤ C} [f.Monoidal] (adj : f ⊣ g)
  [∀ K M, IsIso (adj.projectionMap K M)]

/-- The projection formula. -/
def pushTensorIso (K : D) (M : C) : g.obj K ⊗ M ≅ g.obj (K ⊗ f.obj M) :=
  β_ _ _ ≪≫ asIso (adj.projectionMap M K) ≪≫ g.mapIso (β_ _ _)

/-- The projection formula for a fixed second factor, as an isomorphism of functors. -/
def pushTensorNatIso (M : C) : g ⋙ tensorRight M ≅ tensorRight (f.obj M) ⋙ g :=
  NatIso.ofComponents (fun K ↦ pushTensorIso adj K M) fun k ↦ by
    simp [pushTensorIso, adj.whiskerLeft_projectionMap_assoc, ← Functor.map_comp]

/-- The direct image of an inverse image twisted by $L$. -/
def pushPullTensorIso (M : C) (L : D) : g.obj (f.obj M ⊗ L) ≅ M ⊗ g.obj L :=
  (asIso (adj.projectionMap M L)).symm

/-- The direct image of an inverse image twisted by $L$, as a functor. -/
def pushPullTensorNatIso (L : D) : f ⋙ tensorRight L ⋙ g ≅ tensorRight (g.obj L) :=
  NatIso.ofComponents (fun M ↦ pushPullTensorIso adj M L) fun k ↦ by
    simp [pushPullTensorIso, IsIso.eq_inv_comp, ← adj.projectionMap_whiskerRight_assoc]

omit [SymmetricCategory D] in
include adj in
/-- The direct image of $f^*M \otimes L$ is zero if that of $L$ is. -/
theorem isZero_push_pull_tensor [Preadditive C] [∀ X : C, (tensorRight X).Additive] {L : D}
    (h : IsZero (g.obj L)) (M : C) : IsZero (g.obj (f.obj M ⊗ L)) :=
  ((tensorRight M).map_isZero h).of_iso (pushPullTensorIso adj M L ≪≫ β_ _ _)

omit [SymmetricCategory C] [SymmetricCategory D] [∀ K M, IsIso (adj.projectionMap K M)] in
/-- The unit of the adjunction at $K$ is the tensor product of $K$ with the unit at the unit
object. -/
theorem unit_app_tensorUnit_whisker (K : C) :
    K ◁ adj.unit.app (𝟙_ C) ≫ adj.projectionMap K (f.obj (𝟙_ C)) =
      adj.unit.app (K ⊗ 𝟙_ C) ≫ g.map (Functor.OplaxMonoidal.δ f K (𝟙_ C)) := by
  apply DCAG.Adjunction.hom_ext_of_map_comp_counit adj
  simp only [Functor.map_comp, Category.assoc, adj.map_projectionMap_comp_counit]
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
  simp

end Bundle

section Twist

variable {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]

omit [SymmetricCategory D] in
/-- Cancelling two inverse factors is natural. -/
theorem whiskerRight_whiskerRight_tensorCancelIso_hom {L L' A B : D} (e : L ⊗ L' ≅ 𝟙_ D)
    (m : A ⟶ B) : (m ▷ L) ▷ L' ≫ (tensorCancelIso e).hom = (tensorCancelIso e).hom ≫ m := by
  simp only [tensorCancelIso, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc,
    associator_naturality_left_assoc]
  rw [← whisker_exchange_assoc, rightUnitor_naturality]

/-- Let $L$ and $L'$ be inverse. If there is no nonzero morphism $X \to Y \otimes L'$, there is none
$X \otimes L \to Y$. -/
theorem eq_zero_of_forall_tensor_inverse [HasZeroMorphisms D]
    [∀ X : D, (tensorRight X).PreservesZeroMorphisms] {L L' X Y : D} (e : L ⊗ L' ≅ 𝟙_ D)
    (h : ∀ k : X ⟶ Y ⊗ L', k = 0) (k : X ⊗ L ⟶ Y) : k = 0 := by
  have h₁ : k ▷ L' = 0 := by
    rw [← cancel_epi (tensorCancelIso e).inv, h (_ ≫ _), comp_zero]
  have h₂ : (k ▷ L') ▷ L = 0 := by
    rw [h₁]
    exact (tensorRight L).map_zero _ _
  rw [← cancel_epi (tensorCancelIso (β_ L' L ≪≫ e)).hom,
    ← whiskerRight_whiskerRight_tensorCancelIso_hom, h₂, zero_comp, comp_zero]

/-- The tensor product with an invertible object is an equivalence. -/
theorem isEquivalenceOn_tensorRight {L L' : D} (e : L ⊗ L' ≅ 𝟙_ D) (P : ObjectProperty D)
    (h : ∀ X, P X → P (X ⊗ L)) (h' : ∀ X, P X → P (X ⊗ L')) :
    IsEquivalenceOn P P (tensorRight L) := by
  have : (tensorRight L).IsEquivalence :=
    (HasInverse.tensorRightEquivalence ⟨L', e, β_ _ _ ≪≫ e⟩).isEquivalence_functor
  exact isEquivalenceOn_of_fullyFaithfulOn (fullyFaithfulOn_of_bijective h fun X Y _ _ ↦
    (Functor.FullyFaithful.ofFullyFaithful _).map_bijective X Y)
    fun Y hY ↦ ⟨Y ⊗ L', h' Y hY, ⟨(tensorCancelIso (β_ _ _ ≪≫ e)).symm⟩⟩

end Twist

section Triangles

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [SymmetricCategory C] [SymmetricCategory D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  [∀ X : C, (tensorRight X).CommShift ℤ] [∀ X : C, (tensorRight X).IsTriangulated]
  [∀ X : D, (tensorRight X).CommShift ℤ] [∀ X : D, (tensorRight X).IsTriangulated]
  {f : C ⥤ D} {g : D ⥤ C} [f.Monoidal] (adj : f ⊣ g)
  [∀ K M, IsIso (adj.projectionMap K M)]

omit [HasShift D ℤ] [Preadditive D] in
omit [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [(X : D) → (tensorRight X).CommShift ℤ] in
omit [SymmetricCategory D] [∀ (X : D), (tensorRight X).IsTriangulated] in
/-- If $N \to \mathcal{O} \to g_*\mathcal{O}$ is a distinguished triangle, then so is
$N \otimes K \to K \to g_*f^*K$. -/
theorem exists_distinguished_unit {N : C} {a : N ⟶ 𝟙_ C} {b : g.obj (f.obj (𝟙_ C)) ⟶ N⟦(1 : ℤ)⟧}
    (h : Triangle.mk a (adj.unit.app (𝟙_ C)) b ∈ distTriang C) (K : C) :
    ∃ v : g.obj (f.obj K) ⟶ (N ⊗ K)⟦(1 : ℤ)⟧,
      Triangle.mk (a ▷ K ≫ (λ_ K).hom) (adj.unit.app K) v ∈ distTriang C := by
  have hT := (tensorRight K).map_distinguished _ h
  let e : g.obj (f.obj (𝟙_ C)) ⊗ K ≅ g.obj (f.obj K) := β_ _ _ ≪≫
    asIso (adj.projectionMap _ _) ≪≫ g.mapIso ((Functor.Monoidal.μIso f _ _) ≪≫ f.mapIso (ρ_ K))
  have he : adj.unit.app (𝟙_ C) ▷ K ≫ e.hom = (λ_ K).hom ≫ adj.unit.app K := by
    have := unit_app_tensorUnit_whisker adj K
    have h₂ : adj.unit.app (𝟙_ C) ▷ K ≫ (β_ _ K).hom = (β_ _ K).hom ≫ K ◁ adj.unit.app (𝟙_ C) := by
      simp
    simp only [e, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom,
      reassoc_of% h₂, reassoc_of% this, ← Functor.map_comp, Functor.Monoidal.δ_μ_assoc]
    refine (congrArg (_ ≫ ·) (adj.unit_naturality (ρ_ K).hom)).trans ?_
    rw [← Category.assoc]
    exact congrArg (· ≫ _) (braiding_rightUnitor K)
  refine ⟨e.inv ≫ ((tensorRight K).mapTriangle.obj
    (Triangle.mk a (adj.unit.app (𝟙_ C)) b)).mor₃, isomorphic_distinguished _ hT _ ?_⟩
  exact Triangle.isoMk _ _ (Iso.refl _) (λ_ K).symm e.symm (by simp)
    (by simp [Iso.comp_inv_eq, he]) (by simp)

variable [g.CommShift ℤ] [g.IsTriangulated]
variable [∀ M : C, IsIso (adj.unit.app M)]

include adj in
/-- **Beilinson's theorem on a projective line bundle.**  If $\mathbf{R}g_*L^{-1} = 0$ and
$\mathbf{R}g_*K = 0 = \mathbf{R}g_*(K \otimes L)$ only for $K = 0$, then each $K$ with
$\mathbf{R}g_*K = 0$ is of the form $f^*M \otimes L^{-1}$. -/
theorem exists_iso_pull_tensor {L L' : D} (e : L ⊗ L' ≅ 𝟙_ D) (h : IsZero (g.obj L'))
    (hL : ∀ K, IsZero (g.obj K) → IsZero (g.obj (K ⊗ L)) → IsZero K) {K : D}
    (hK : IsZero (g.obj K)) : ∃ M, Nonempty (K ≅ f.obj M ⊗ L') := by
  let K' := K ⊗ L
  obtain ⟨Q, a, b, hT⟩ := distinguished_cocone_triangle (adj.counit.app K')
  have hi : IsIso (g.map (adj.counit.app K')) :=
    IsIso.of_isIso_fac_left (adj.right_triangle_components K')
  have h₁ : IsZero (g.obj Q) :=
    (Triangle.isZero₃_iff_isIso₁ _ (g.map_distinguished _ hT)).2 hi
  have h₂ : IsZero (g.obj (Q ⊗ L')) := by
    refine (Triangle.isZero₃_iff_isIso₁ _ (g.map_distinguished _
      ((tensorRight L').map_distinguished _ hT))).2 ?_
    exact ⟨0, (isZero_push_pull_tensor adj h _).eq_of_src _ _,
      (hK.of_iso (g.mapIso (tensorCancelIso e))).eq_of_src _ _⟩
  have hQ : IsZero (Q ⊗ L') := hL _ h₂ (h₁.of_iso (g.mapIso (tensorCancelIso (β_ _ _ ≪≫ e))))
  have hQ' : IsZero Q :=
    ((tensorRight L).map_isZero hQ).of_iso (tensorCancelIso (β_ _ _ ≪≫ e)).symm
  have : IsIso (adj.counit.app K') := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hQ'
  exact ⟨g.obj K', ⟨(tensorCancelIso e).symm ≪≫
    whiskerRightIso (asIso (adj.counit.app K')).symm L'⟩⟩

end Triangles

section Divisor

variable {A Z H D : Type*} [Category* A] [Category* Z] [Category* H] [Category* D]
  [MonoidalCategory A] [MonoidalCategory Z] [MonoidalCategory H] [MonoidalCategory D]
  [SymmetricCategory A] [SymmetricCategory Z] [SymmetricCategory H] [SymmetricCategory D]
  [HasZeroObject A] [HasShift A ℤ] [Preadditive A] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated A] [HasZeroObject Z] [HasShift Z ℤ] [Preadditive Z]
  [∀ n : ℤ, (shiftFunctor Z n).Additive] [Pretriangulated Z]
  [HasZeroObject H] [HasShift H ℤ] [Preadditive H] [∀ n : ℤ, (shiftFunctor H n).Additive]
  [Pretriangulated H] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [∀ X : A, (tensorRight X).CommShift ℤ] [∀ X : A, (tensorRight X).IsTriangulated]
  [∀ X : Z, (tensorRight X).CommShift ℤ] [∀ X : Z, (tensorRight X).IsTriangulated]
  [∀ X : H, (tensorRight X).CommShift ℤ] [∀ X : H, (tensorRight X).IsTriangulated]
  [∀ X : D, (tensorRight X).CommShift ℤ] [∀ X : D, (tensorRight X).IsTriangulated]
  {p : Z ⥤ D} {p' : D ⥤ Z} [p.Monoidal] (adjp : p ⊣ p') [∀ K M, IsIso (adjp.projectionMap K M)]
  {j : H ⥤ D} {j' : D ⥤ H} [j.Monoidal] (adjj : j ⊣ j') [∀ K M, IsIso (adjj.projectionMap K M)]
  {π : A ⥤ H} {π' : H ⥤ A} [π.Monoidal] (adjπ : π ⊣ π') [∀ K M, IsIso (adjπ.projectionMap K M)]
  {r : H ⥤ D} (adjr : j' ⊣ r) {i' : Z ⥤ A} (sq : j' ⋙ π' ≅ p' ⋙ i')
  [p.CommShift ℤ] [p.IsTriangulated] [p'.CommShift ℤ] [p'.IsTriangulated]
  [j.CommShift ℤ] [j.IsTriangulated] [j'.CommShift ℤ] [j'.IsTriangulated]
  [π.CommShift ℤ] [π.IsTriangulated] [π'.CommShift ℤ] [π'.IsTriangulated]
  [i'.PreservesZeroMorphisms]
  {L L' M M' : H} {ℓ ℓ' : Z} (eL : L ⊗ L' ≅ 𝟙_ H) (eM : M ⊗ M' ≅ 𝟙_ H)
  (c : j.obj M ≅ p.obj ℓ ⊗ j.obj L') (c' : j.obj M' ≅ p.obj ℓ' ⊗ j.obj L)

section Fibre

variable {a : M' ⟶ 𝟙_ H} {b : j'.obj (j.obj (𝟙_ H)) ⟶ M'⟦(1 : ℤ)⟧}
  (hj : Triangle.mk a (adjj.unit.app (𝟙_ H)) b ∈ distTriang H)
  (hi : ∀ K, IsZero (i'.obj K) → IsZero K)

omit [MonoidalCategory A] [MonoidalCategory Z] [HasShift Z ℤ]
  [(X : D) → (tensorRight X).CommShift ℤ] in
omit [HasZeroObject A] [Pretriangulated A] [HasZeroObject Z]
  [∀ (n : ℤ), (shiftFunctor Z n).Additive] [Pretriangulated Z]
  [(X : A) → (tensorRight X).CommShift ℤ] [(X : Z) → (tensorRight X).CommShift ℤ]
  [∀ (X : D), (tensorRight X).IsTriangulated] in
omit [SymmetricCategory A] [SymmetricCategory Z] [∀ (X : A), (tensorRight X).IsTriangulated]
  [∀ (X : Z), (tensorRight X).IsTriangulated] [p'.CommShift ℤ] [p'.IsTriangulated]
  [j.CommShift ℤ] [j.IsTriangulated] [π'.IsTriangulated] in
include sq hj hi in
/-- Let $F$ be the fibre of $j^*j_*Y \to Y$ for a divisor $j$ with ideal $M^{-1}$.  If
$p_*(Y \otimes j^*(M^{-1} \otimes X)) = 0$, then $p_*(F \otimes j^*X) = 0$. -/
theorem isZero_push_fibre_tensor [IsTriangulated H] {Y F : D} {u : F ⟶ j.obj (j'.obj Y)}
    {v : Y ⟶ F⟦(1 : ℤ)⟧} (hF : Triangle.mk u (adjj.counit.app Y) v ∈ distTriang D) (X : H)
    (h : IsZero (p'.obj (Y ⊗ j.obj (M' ⊗ X)))) : IsZero (p'.obj (F ⊗ j.obj X)) := by
  obtain ⟨v', hT⟩ := exists_distinguished_unit adjj hj (j'.obj Y)
  obtain ⟨e⟩ := nonempty_iso_of_retraction (adjj.right_triangle_components Y)
    (j'.map_distinguished _ hF) (rot_of_distTriang _ hT)
  have h₁ : IsZero (π'.obj ((M' ⊗ j'.obj Y) ⊗ X)) := by
    refine IsZero.of_iso (i'.map_isZero h) (π'.mapIso ?_ ≪≫ sq.app _)
    exact whiskerRightIso (β_ _ _) X ≪≫ α_ _ _ _ ≪≫ pushTensorIso adjj Y (M' ⊗ X)
  refine hi _ (IsZero.of_iso ?_ ((sq.app _).symm ≪≫
    π'.mapIso ((pushTensorIso adjj F X).symm ≪≫ whiskerRightIso e X)))
  exact ((shiftFunctor A (1 : ℤ)).map_isZero h₁).of_iso
    (((tensorRight X ⋙ π').commShiftIso (1 : ℤ)).app (M' ⊗ j'.obj Y))

variable (hp : IsZero (p'.obj (j.obj L')))

omit [HasShift H ℤ] [Preadditive H] [HasShift D ℤ] [Preadditive D] in
omit [HasZeroObject H] [∀ (n : ℤ), (shiftFunctor H n).Additive] [Pretriangulated H]
  [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [(X : H) → (tensorRight X).CommShift ℤ] [(X : D) → (tensorRight X).CommShift ℤ] in
omit [SymmetricCategory H] [SymmetricCategory D] [∀ (X : H), (tensorRight X).IsTriangulated]
  [∀ (X : D), (tensorRight X).IsTriangulated] [p.CommShift ℤ] [p.IsTriangulated]
  [p'.CommShift ℤ] [p'.IsTriangulated] [j.CommShift ℤ] [j.IsTriangulated] in
include adjp c' eL hp in
/-- $p_*(p^*G \otimes j^*(M^{-1} \otimes L^{-2})) = 0$. -/
theorem isZero_push_pull_restrict_ideal (G : Z) :
    IsZero (p'.obj (p.obj G ⊗ j.obj (M' ⊗ (L' ⊗ L')))) := by
  let eL' : j.obj L ⊗ j.obj L' ≅ 𝟙_ D :=
    Functor.Monoidal.μIso j _ _ ≪≫ j.mapIso eL ≪≫ (Functor.Monoidal.εIso j).symm
  refine IsZero.of_iso (isZero_push_pull_tensor adjp hp (G ⊗ ℓ')) (p'.mapIso ?_)
  exact whiskerLeftIso _ ((Functor.Monoidal.μIso j _ _).symm ≪≫
    (c' ⊗ᵢ (Functor.Monoidal.μIso j _ _).symm) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _
      ((α_ _ _ _).symm ≪≫ whiskerRightIso eL' _ ≪≫ λ_ _)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (Functor.Monoidal.μIso p _ _) _

end Fibre

variable (hp : IsZero (p'.obj (j.obj L')))

omit [MonoidalCategory H] [HasShift H ℤ] [Preadditive H] [HasShift D ℤ] [Preadditive D] in
omit [HasZeroObject H] [∀ (n : ℤ), (shiftFunctor H n).Additive] [Pretriangulated H]
  [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [(X : H) → (tensorRight X).CommShift ℤ] [(X : D) → (tensorRight X).CommShift ℤ] in
omit [SymmetricCategory H] [SymmetricCategory D] [∀ (X : H), (tensorRight X).IsTriangulated]
  [∀ (X : D), (tensorRight X).IsTriangulated] [j.Monoidal] [p.CommShift ℤ] [p.IsTriangulated]
  [p'.CommShift ℤ] [p'.IsTriangulated] [j.CommShift ℤ] [j.IsTriangulated] in
include adjp hp c in
/-- $p_*(p^*G \otimes \mathcal{N}) = 0$ for the normal bundle $\mathcal{N}$ of the divisor. -/
theorem isZero_push_pull_normal (G : Z) : IsZero (p'.obj (p.obj G ⊗ j.obj M)) :=
  (isZero_push_pull_tensor adjp hp (G ⊗ ℓ)).of_iso (p'.mapIso (whiskerLeftIso _ c ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.μIso p _ _) _))

variable (hi : ∀ K, IsZero (i'.obj K) → IsZero K) [∀ K : Z, IsIso (adjp.unit.app K)]

omit [MonoidalCategory H] [HasShift H ℤ] [Preadditive H] in
omit [HasZeroObject H] [∀ (n : ℤ), (shiftFunctor H n).Additive] [Pretriangulated H]
  [(X : H) → (tensorRight X).CommShift ℤ] [(X : D) → (tensorRight X).CommShift ℤ] in
omit [SymmetricCategory H] [SymmetricCategory D] [∀ (X : H), (tensorRight X).IsTriangulated]
  [∀ (X : D), (tensorRight X).IsTriangulated] [j.Monoidal] [p.CommShift ℤ] [p.IsTriangulated]
  [j.CommShift ℤ] [j.IsTriangulated] in
omit [j'.CommShift ℤ] [j'.IsTriangulated] in
include hp c in
/-- If the cone of $p^*G \to j^\flat j_*p^*G$ is $p^*G \otimes \mathcal{N}[-1]$, for the normal
bundle $\mathcal{N}$ of the divisor, then the unit $G \to p_*j^\flat j_*p^*G$ is an isomorphism. -/
theorem isIso_comp_unit_of_cone {G : Z} {B : D} {u : r.obj (j'.obj (p.obj G)) ⟶ B}
    {v : B ⟶ (p.obj G)⟦(1 : ℤ)⟧} (hB : Triangle.mk (adjr.unit.app (p.obj G)) u v ∈ distTriang D)
    (e : B ≅ (p.obj G ⊗ j.obj M)⟦(-1 : ℤ)⟧) : IsIso ((adjp.comp adjr).unit.app G) := by
  have : IsIso (p'.map (adjr.unit.app (p.obj G))) :=
    (Triangle.isZero₃_iff_isIso₁ _ (p'.map_distinguished _ hB)).1
      (((shiftFunctor Z (-1 : ℤ)).map_isZero (isZero_push_pull_normal adjp c hp G)).of_iso
        (p'.mapIso e ≪≫ (p'.commShiftIso (-1 : ℤ)).app _))
  rw [Adjunction.comp_unit_app]
  infer_instance

section Fibre

variable {a : M' ⟶ 𝟙_ H} {b : j'.obj (j.obj (𝟙_ H)) ⟶ M'⟦(1 : ℤ)⟧}
  (hj : Triangle.mk a (adjj.unit.app (𝟙_ H)) b ∈ distTriang H)
  (hL : ∀ K, IsZero (p'.obj K) → IsZero (p'.obj (K ⊗ j.obj L)) → IsZero K)

omit [MonoidalCategory A] in
omit [HasZeroObject A] [Pretriangulated A] [(X : A) → (tensorRight X).CommShift ℤ] in
omit [SymmetricCategory A] [∀ (X : A), (tensorRight X).IsTriangulated] [p.CommShift ℤ]
  [p.IsTriangulated] [j.CommShift ℤ] [j.IsTriangulated] [π'.IsTriangulated] in
omit [∀ (K : Z), IsIso (adjp.unit.app K)] in
include adjp adjj adjr sq hj hi hp c' eL in
/-- The functor $p_*(j^*(-) \otimes L^{-2})$ is an equivalence on the objects $j_*p^*G$. -/
theorem isEquivalenceOn_push_restrict_tensor [IsTriangulated H] (BZ : ObjectProperty Z)
    [BZ.IsClosedUnderIsomorphisms] (hu : ∀ G, BZ G → IsIso ((adjp.comp adjr).unit.app G)) {δ' : Z}
    (eδ : p'.obj (j.obj (L' ⊗ L')) ⊗ δ' ≅ 𝟙_ Z)
    (hδ : ∀ G, BZ G → BZ (G ⊗ p'.obj (j.obj (L' ⊗ L')))) (hδ' : ∀ G, BZ G → BZ (G ⊗ δ')) :
    IsEquivalenceOn (BZ.ι ⋙ p ⋙ j').essImage BZ (j ⋙ tensorRight (j.obj (L' ⊗ L')) ⋙ p') := by
  let T := tensorRight (j.obj (L' ⊗ L')) ⋙ p'
  let β : p ⋙ j' ⋙ j ⋙ T ⟶ p ⋙ T := Functor.whiskerRight (Functor.whiskerLeft p adjj.counit) T
  have hβ : IsIso β := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun G ↦ ?_
    obtain ⟨F, u, v, hF⟩ := distinguished_cocone_triangle₁ (adjj.counit.app (p.obj G))
    refine (Triangle.isZero₁_iff_isIso₂ _ (T.map_distinguished _ hF)).1 ?_
    exact isZero_push_fibre_tensor adjj sq hj hi hF _
      (isZero_push_pull_restrict_ideal adjp eL c' hp G)
  let γ : p ⋙ j' ⋙ j ⋙ T ≅ tensorRight (p'.obj (j.obj (L' ⊗ L'))) :=
    asIso β ≪≫ pushPullTensorNatIso adjp _
  refine (isEquivalenceOn_comp_iff_essImage (F := p ⋙ j')
    fun X Y hY ↦ have := hu Y hY; bijective_map_of_isIso_unit (adjp.comp adjr) X Y).1 ?_
  have h := isEquivalenceOn_tensorRight eδ BZ hδ hδ'
  refine isEquivalenceOn_of_fullyFaithfulOn (fullyFaithfulOn_of_bijective
    (fun G hG ↦ BZ.prop_of_iso (γ.app G).symm (hδ G hG)) fun X Y hX hY ↦ ?_) fun Y hY ↦ ?_
  · have : ((p ⋙ j' ⋙ j ⋙ T).map : (X ⟶ Y) → _) = ((γ.app X).homCongr (γ.app Y)).symm ∘
        (tensorRight (p'.obj (j.obj (L' ⊗ L')))).map := by
      ext k
      exact (NatIso.naturality_2 γ k).symm
    exact this ▸ (Equiv.bijective _).comp (h.fullyFaithfulOn.map_bijective hX hY)
  · obtain ⟨X, hX, ⟨e⟩⟩ := h.exists_iso hY
    exact ⟨X, hX, ⟨e ≪≫ (γ.app X).symm⟩⟩

variable (BZ : ObjectProperty Z) [BZ.IsTriangulated]
  (BH : ObjectProperty H) [BH.IsTriangulated] [BH.IsClosedUnderIsomorphisms]

/-- The objects $j_*p^*G$ for $G$ in a given subcategory. -/
abbrev divisorPart (p : Z ⥤ D) (j' : D ⥤ H) (BZ : ObjectProperty Z) : ObjectProperty H :=
  (BZ.ι ⋙ p ⋙ j').essImage

omit [MonoidalCategory Z] [MonoidalCategory H] [MonoidalCategory D] [HasShift Z ℤ]
  [Preadditive Z] [HasShift H ℤ] [Preadditive H] [HasShift D ℤ] [Preadditive D] in
omit [HasZeroObject Z] [∀ (n : ℤ), (shiftFunctor Z n).Additive] [Pretriangulated Z]
  [HasZeroObject H] [∀ (n : ℤ), (shiftFunctor H n).Additive] [Pretriangulated H]
  [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [(X : Z) → (tensorRight X).CommShift ℤ] [(X : H) → (tensorRight X).CommShift ℤ]
  [(X : D) → (tensorRight X).CommShift ℤ] [p.Monoidal] in
omit [SymmetricCategory Z] [SymmetricCategory H] [SymmetricCategory D]
  [∀ (X : Z), (tensorRight X).IsTriangulated] [∀ (X : H), (tensorRight X).IsTriangulated]
  [∀ (X : D), (tensorRight X).IsTriangulated]
  [∀ (K : Z) (M : D), IsIso (adjp.projectionMap K M)] [p.CommShift ℤ] [p.IsTriangulated]
  [p'.CommShift ℤ] [p'.IsTriangulated] [j'.CommShift ℤ] [j'.IsTriangulated]
  [∀ (K : Z), IsIso (adjp.unit.app K)] [BZ.IsTriangulated] in
/-- The functor $j_*p^*$ is full on a subcategory on which the unit is invertible. -/
theorem full_push_pull (hu : ∀ G, BZ G → IsIso ((adjp.comp adjr).unit.app G)) :
    (BZ.ι ⋙ p ⋙ j').Full where
  map_surjective {X Y} k := by
    have := hu Y.obj Y.property
    obtain ⟨l, hl⟩ := (bijective_map_of_isIso_unit (adjp.comp adjr) X.obj Y.obj).2 k
    exact ⟨ObjectProperty.homMk l, hl⟩

omit [MonoidalCategory A] [HasShift A ℤ] [HasShift H ℤ] [Preadditive H] [HasShift D ℤ]
  [Preadditive D] in
omit [HasZeroObject A] [∀ (n : ℤ), (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasZeroObject H] [∀ (n : ℤ), (shiftFunctor H n).Additive] [Pretriangulated H]
  [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [(X : A) → (tensorRight X).CommShift ℤ] [(X : H) → (tensorRight X).CommShift ℤ]
  [(X : D) → (tensorRight X).CommShift ℤ] in
omit [SymmetricCategory A] [∀ (X : A), (tensorRight X).IsTriangulated]
  [∀ (X : H), (tensorRight X).IsTriangulated] [∀ (X : D), (tensorRight X).IsTriangulated]
  [p.CommShift ℤ] [p.IsTriangulated] [p'.CommShift ℤ] [p'.IsTriangulated] [j.CommShift ℤ]
  [j.IsTriangulated] [j'.CommShift ℤ] [j'.IsTriangulated] [π'.CommShift ℤ] [π'.IsTriangulated]
  [∀ (K : Z), IsIso (adjp.unit.app K)] [BZ.IsTriangulated] in
include sq hp adjp adjj in
/-- $\pi_*(j_*p^*G \otimes L^{-1}) = 0$. -/
theorem isZero_push_divisorPart_tensor {K : H} (hK : divisorPart p j' BZ K) :
    IsZero (π'.obj (K ⊗ L')) := by
  obtain ⟨G, ⟨e⟩⟩ := hK
  exact IsZero.of_iso (i'.map_isZero (isZero_push_pull_tensor adjp hp G.obj))
    (π'.mapIso (whiskerRightIso e.symm _ ≪≫ pushTensorIso adjj (p.obj G.obj) L') ≪≫ sq.app _)

variable (hr' : ∀ K, Nonempty (j'.obj (r.obj K) ≅ (j'.obj (j.obj K ⊗ j.obj M))⟦(-1 : ℤ)⟧))

omit [MonoidalCategory A] [MonoidalCategory Z] [MonoidalCategory H] [HasShift Z ℤ]
  [Preadditive H] [HasShift D ℤ] [Preadditive D] in
omit [HasZeroObject A] [Pretriangulated A] [HasZeroObject Z]
  [∀ (n : ℤ), (shiftFunctor Z n).Additive] [Pretriangulated Z] [HasZeroObject H]
  [∀ (n : ℤ), (shiftFunctor H n).Additive] [Pretriangulated H] [HasZeroObject D]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [(X : A) → (tensorRight X).CommShift ℤ] [(X : Z) → (tensorRight X).CommShift ℤ]
  [(X : H) → (tensorRight X).CommShift ℤ] [(X : D) → (tensorRight X).CommShift ℤ] in
omit [SymmetricCategory A] [SymmetricCategory Z] [SymmetricCategory H] [SymmetricCategory D]
  [∀ (X : A), (tensorRight X).IsTriangulated] [∀ (X : Z), (tensorRight X).IsTriangulated]
  [∀ (X : H), (tensorRight X).IsTriangulated] [∀ (X : D), (tensorRight X).IsTriangulated]
  [j.Monoidal] [p'.CommShift ℤ] [p'.IsTriangulated] [j.CommShift ℤ] [j.IsTriangulated]
  [j'.CommShift ℤ] [j'.IsTriangulated] [π'.IsTriangulated] in
include sq hi hr' in
/-- The right adjoint $p_*j^\flat$ of $j_*p^*$ and $p_*(j^*(-) \otimes j^*M)$ vanish on the same
objects. -/
theorem isZero_push_right_iff (K : H) :
    IsZero (p'.obj (r.obj K)) ↔ IsZero (p'.obj (j.obj K ⊗ j.obj M)) := by
  obtain ⟨e⟩ := hr' K
  have e' : i'.obj (p'.obj (r.obj K)) ≅ (i'.obj (p'.obj (j.obj K ⊗ j.obj M)))⟦(-1 : ℤ)⟧ :=
    (sq.app _).symm ≪≫ π'.mapIso e ≪≫ (π'.commShiftIso (-1 : ℤ)).app _ ≪≫
      (shiftFunctor A (-1 : ℤ)).mapIso (sq.app _)
  refine ⟨fun h ↦ hi _ ?_, fun h ↦ hi _ (((shiftFunctor A (-1 : ℤ)).map_isZero
    (i'.map_isZero h)).of_iso e')⟩
  exact ((shiftFunctor A (1 : ℤ)).map_isZero ((i'.map_isZero h).of_iso e'.symm)).of_iso
    ((shiftEquiv A (1 : ℤ)).counitIso.app _).symm

omit [Preadditive H] [HasShift D ℤ] [Preadditive D] in
omit [HasZeroObject H] [∀ (n : ℤ), (shiftFunctor H n).Additive] [Pretriangulated H]
  [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [(X : H) → (tensorRight X).CommShift ℤ] [(X : D) → (tensorRight X).CommShift ℤ] in
omit [∀ (X : H), (tensorRight X).IsTriangulated] [∀ (X : D), (tensorRight X).IsTriangulated]
  [p'.CommShift ℤ] [p'.IsTriangulated] [j.CommShift ℤ] [j.IsTriangulated] [j'.CommShift ℤ]
  [j'.IsTriangulated] [π'.IsTriangulated] in
omit [p.CommShift ℤ] [p.IsTriangulated] [π.CommShift ℤ] [π.IsTriangulated]
  [∀ (K : Z), IsIso (adjp.unit.app K)] in
include sq hi hr' c hp adjp adjj adjπ in
/-- The right adjoint of $j_*p^*$ vanishes on the inverse images from $A$. -/
theorem isZero_push_right_pull (X : A) : IsZero (p'.obj (r.obj (π.obj X))) := by
  refine (isZero_push_right_iff sq hi hr' _).2 (hi _ ?_)
  have h : IsZero (π'.obj (j'.obj (j.obj M))) := IsZero.of_iso
    (i'.map_isZero ((isZero_push_pull_tensor adjp hp ℓ).of_iso (p'.mapIso c))) (sq.app _)
  exact (isZero_push_pull_tensor adjπ h X).of_iso ((sq.app _).symm ≪≫ π'.mapIso
    (j'.mapIso (β_ _ _) ≪≫ (pushTensorIso adjj _ _).symm ≪≫ β_ _ _))

omit [MonoidalCategory Z] [MonoidalCategory H] [MonoidalCategory D] [HasShift Z ℤ]
  [Preadditive Z] [HasShift H ℤ] [HasShift D ℤ] [Preadditive D] in
omit [HasZeroObject Z] [∀ (n : ℤ), (shiftFunctor Z n).Additive] [Pretriangulated Z]
  [HasZeroObject H] [∀ (n : ℤ), (shiftFunctor H n).Additive] [Pretriangulated H]
  [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [(X : Z) → (tensorRight X).CommShift ℤ] [(X : H) → (tensorRight X).CommShift ℤ]
  [(X : D) → (tensorRight X).CommShift ℤ] [p.Monoidal] in
omit [SymmetricCategory Z] [SymmetricCategory H] [SymmetricCategory D]
  [∀ (X : Z), (tensorRight X).IsTriangulated] [∀ (X : H), (tensorRight X).IsTriangulated]
  [∀ (X : D), (tensorRight X).IsTriangulated]
  [∀ (K : Z) (M : D), IsIso (adjp.projectionMap K M)] [p.CommShift ℤ] [p.IsTriangulated]
  [p'.CommShift ℤ] [p'.IsTriangulated] [j'.CommShift ℤ] [j'.IsTriangulated]
  [∀ (K : Z), IsIso (adjp.unit.app K)] [BZ.IsTriangulated] in
include adjp adjr in
/-- There is no nonzero morphism from $j_*p^*G$ to $K$ if $p_*j^\flat K = 0$. -/
theorem rightOrthogonal_divisorPart_of_isZero {K : H} (hK : IsZero (p'.obj (r.obj K))) :
    (divisorPart p j' BZ).rightOrthogonal K := by
  rintro X k ⟨G, ⟨e⟩⟩
  rw [← cancel_epi e.hom, comp_zero]
  exact ((adjp.comp adjr).homEquiv _ _).injective (hK.eq_of_tgt _ _)

variable [r.CommShift ℤ] [r.IsTriangulated] [∀ X : A, IsIso (adjπ.unit.app X)]
  (hBL : ∀ K, BH K → BH (K ⊗ L)) (hBL' : ∀ K, BH K → BH (K ⊗ L'))
  (hBπ : ∀ K, BH K → BH (π.obj (π'.obj K))) (hBΦ : ∀ G, BZ G → BH (j'.obj (p.obj G)))
  (hBr : ∀ K, BH K → BZ (p'.obj (r.obj K)))
  (hu : ∀ G, BZ G → IsIso ((adjp.comp adjr).unit.app G))
  (gen : ∀ R, BH R → (divisorPart p j' BZ).rightOrthogonal R → IsZero (π'.obj (R ⊗ L')) → IsZero R)

omit [MonoidalCategory A] in
omit [(X : A) → (tensorRight X).CommShift ℤ] [(X : D) → (tensorRight X).CommShift ℤ] in
omit [SymmetricCategory A] [∀ (X : A), (tensorRight X).IsTriangulated]
  [∀ (X : D), (tensorRight X).IsTriangulated] [π.Monoidal] [p.CommShift ℤ] [p.IsTriangulated]
  [j.CommShift ℤ] [j.IsTriangulated] [j'.CommShift ℤ] [j'.IsTriangulated]
  [∀ (K : Z), IsIso (adjp.unit.app K)] [BZ.IsTriangulated] in
omit [∀ (K : A) (M : H), IsIso (adjπ.projectionMap K M)] [π.CommShift ℤ] [π.IsTriangulated] in
include adjp adjj adjr adjπ sq hu hp eL hBL hBL' hBπ hBΦ hBr gen in
/-- **Orlov's decomposition** ([Orl05, Proposition 2.10]): each object is an extension of some
$j_*p^*G$ by some $\pi^*X \otimes L$. -/
theorem extensionProduct_pull_divisorPart {K : H} (hK : BH K) :
    (π ⋙ tensorRight L).essImage.extensionProduct (divisorPart p j' BZ) K := by
  let K' := K ⊗ L'
  obtain ⟨Q, a₁, b₁, hT⟩ := distinguished_cocone_triangle (adjπ.counit.app K')
  have hQ : IsZero (π'.obj Q) := (Triangle.isZero₃_iff_isIso₁ _ (π'.map_distinguished _ hT)).2
    (IsIso.of_isIso_fac_left (adjπ.right_triangle_components K'))
  have hBQ : BH Q := BH.ext_of_isTriangulatedClosed₃ _ hT (hBπ _ (hBL' _ hK)) (hBL' _ hK)
  let κ : K' ⊗ L ≅ K := tensorCancelIso (β_ _ _ ≪≫ eL)
  let adjΦ := adjp.comp adjr
  obtain ⟨R, a₂, b₂, hR⟩ := distinguished_cocone_triangle (adjΦ.counit.app (Q ⊗ L))
  have hP : divisorPart p j' BZ ((p ⋙ j').obj ((r ⋙ p').obj (Q ⊗ L))) :=
    ⟨⟨_, hBr _ (hBL _ hBQ)⟩, ⟨Iso.refl _⟩⟩
  have hR₀ : IsZero R := by
    refine gen R (BH.ext_of_isTriangulatedClosed₃ _ hR (hBΦ _ (hBr _ (hBL _ hBQ))) (hBL _ hBQ))
      (rightOrthogonal_divisorPart_of_isZero adjp adjr BZ ?_) ?_
    · have : IsIso (adjΦ.unit.app ((r ⋙ p').obj (Q ⊗ L))) := hu _ (hBr _ (hBL _ hBQ))
      exact (Triangle.isZero₃_iff_isIso₁ _ ((r ⋙ p').map_distinguished _ hR)).2
        (IsIso.of_isIso_fac_left (adjΦ.right_triangle_components (Q ⊗ L)))
    · refine (Triangle.isZero₃_iff_isIso₁ _ ((tensorRight L' ⋙ π').map_distinguished _ hR)).2 ?_
      exact ⟨0, (isZero_push_divisorPart_tensor adjp adjj sq hp BZ hP).eq_of_src _ _,
        (hQ.of_iso (π'.mapIso (tensorCancelIso eL))).eq_of_src _ _⟩
  have : IsIso (adjΦ.counit.app (Q ⊗ L)) := (Triangle.isZero₃_iff_isIso₁ _ hR).1 hR₀
  refine ⟨_, _, _, _, _, isomorphic_distinguished _ ((tensorRight L).map_distinguished _ hT)
      (Triangle.mk (adjπ.counit.app K' ▷ L ≫ κ.hom) (κ.inv ≫ a₁ ▷ L)
        ((tensorRight L).mapTriangle.obj (Triangle.mk (adjπ.counit.app K') a₁ b₁)).mor₃) ?_,
    (π ⋙ tensorRight L).obj_mem_essImage (π'.obj K'),
    (divisorPart p j' BZ).prop_of_iso (asIso (adjΦ.counit.app (Q ⊗ L))) hP⟩
  exact Triangle.isoMk _ _ (Iso.refl _) κ.symm (Iso.refl _) (by simp) (by simp) (by simp)

omit [(X : D) → (tensorRight X).CommShift ℤ] in
omit [∀ (X : D), (tensorRight X).IsTriangulated] [j.CommShift ℤ] [j.IsTriangulated]
  [∀ (K : Z), IsIso (adjp.unit.app K)] in
include adjp adjj adjr adjπ sq hi hr' hu hp eL c hBL hBL' hBπ hBΦ hBr gen in
/-- **The decomposition in negative degrees** ([JL22, Section 2]): each object is an extension of
some $\pi^*X$ by some $j_*p^*G$.  The hypothesis `hrot` is the rotation functor: for $G'$ in a class
that generates, $j_*p^*G' \otimes L^{-1}[2]$ is the left mutation of some $j_*p^*G$ through the
inverse images from $A$. -/
theorem extensionProduct_divisorPart_pull [IsTriangulated H] {S : ObjectProperty Z}
    (hS : ∀ (Q : ObjectProperty Z) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms], S ≤ Q → BZ ≤ Q)
    (hrot : ∀ G', S G' → ∃ (G : Z) (X : A) (f : π.obj X ⟶ j'.obj (p.obj G))
      (g : j'.obj (p.obj G) ⟶ (j'.obj (p.obj G') ⊗ L')⟦(2 : ℤ)⟧)
      (h : (j'.obj (p.obj G') ⊗ L')⟦(2 : ℤ)⟧ ⟶ (π.obj X)⟦(1 : ℤ)⟧),
      BZ G ∧ Triangle.mk f g h ∈ distTriang H) {K : H} (hK : BH K) :
    (divisorPart p j' BZ).extensionProduct π.essImage K := by
  have := full_push_pull adjp adjr BZ hu
  have : IsIso adjπ.unit := NatIso.isIso_of_isIso_app _
  have := adjπ.fullyFaithfulLOfIsIsoUnit.full
  have hE := isTriangulated_extensionProduct (P := divisorPart p j' BZ) (U := π.essImage) (by
    rintro Y ⟨X, ⟨e⟩⟩ V k hV
    rw [← cancel_mono e.inv, zero_comp]
    exact rightOrthogonal_divisorPart_of_isZero adjp adjr BZ
      (isZero_push_right_pull adjp adjj adjπ sq c hp hi hr' X) _ hV)
  set E := (divisorPart p j' BZ).extensionProduct π.essImage
  have hEΦ : divisorPart p j' BZ ≤ E := ObjectProperty.le_extensionProduct_left _
  have hEπ : π.essImage ≤ E := ObjectProperty.le_extensionProduct_right _
  have hQ : BZ ≤ E.inverseImage (p ⋙ j' ⋙ tensorRight L') := hS _ fun G' hG' ↦ by
    obtain ⟨G, X, f, g, h, hG, hT⟩ := hrot G' hG'
    have h₂ : E ((j'.obj (p.obj G') ⊗ L')⟦(2 : ℤ)⟧) := E.ext_of_isTriangulatedClosed₃ _ hT
      (hEπ _ (π.obj_mem_essImage X)) (hEΦ _ ⟨⟨G, hG⟩, ⟨Iso.refl _⟩⟩)
    exact E.prop_of_iso ((shiftEquiv H (2 : ℤ)).unitIso.app _).symm (E.le_shift (-2) _ h₂)
  obtain ⟨V, Q, f, g, h, hT, ⟨X, ⟨x⟩⟩, ⟨G, ⟨e⟩⟩⟩ := extensionProduct_pull_divisorPart adjp adjj
    adjπ adjr sq eL hp BZ BH hBL hBL' hBπ hBΦ hBr hu gen (hBL _ hK)
  exact E.prop_of_iso (tensorCancelIso eL) (E.ext_of_isTriangulatedClosed₂ _
    ((tensorRight L').map_distinguished _ hT)
    (E.prop_of_iso ((tensorCancelIso eL).symm ≪≫ whiskerRightIso x _)
      (hEπ _ (π.obj_mem_essImage X)))
    (E.prop_of_iso (whiskerRightIso e _) (hQ _ G.property)))

section Points

variable (Q : ObjectProperty H) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
  (hQ : divisorPart p j' BZ ≤ Q) (hQ' : (π ⋙ tensorRight L).essImage ≤ Q)

omit [MonoidalCategory A] [MonoidalCategory Z] [MonoidalCategory D] [HasShift A ℤ]
  [Preadditive A] in
omit [HasZeroObject A] [∀ (n : ℤ), (shiftFunctor A n).Additive] [Pretriangulated A]
  [(X : A) → (tensorRight X).CommShift ℤ] [(X : Z) → (tensorRight X).CommShift ℤ]
  [(X : D) → (tensorRight X).CommShift ℤ] in
omit [SymmetricCategory A] [SymmetricCategory Z] [SymmetricCategory D]
  [∀ (X : A), (tensorRight X).IsTriangulated] [∀ (X : Z), (tensorRight X).IsTriangulated]
  [∀ (X : D), (tensorRight X).IsTriangulated] [p.Monoidal] [π.Monoidal] [π.CommShift ℤ]
  [π.IsTriangulated] [BZ.IsTriangulated] in
include eL hQ hQ' in
/-- A triangulated subcategory with all $j_*p^*G$ and all $\pi^*X \otimes L$ contains all
$j_*p^*G \otimes L$, by the rotation functor. -/
theorem prop_push_pull_tensor {S : ObjectProperty Z}
    (hS : ∀ (Q : ObjectProperty Z) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms], S ≤ Q → BZ ≤ Q)
    (hrot : ∀ G, S G → ∃ (G' : Z) (X : A) (f : π.obj X ⟶ j'.obj (p.obj G))
      (g : j'.obj (p.obj G) ⟶ (j'.obj (p.obj G') ⊗ L')⟦(2 : ℤ)⟧)
      (h : (j'.obj (p.obj G') ⊗ L')⟦(2 : ℤ)⟧ ⟶ (π.obj X)⟦(1 : ℤ)⟧),
      BZ G' ∧ Triangle.mk f g h ∈ distTriang H) {G : Z} (hG : BZ G) :
    Q (j'.obj (p.obj G) ⊗ L) := by
  suffices h : BZ ≤ Q.inverseImage (p ⋙ j' ⋙ tensorRight L) from h _ hG
  refine hS _ fun G hG ↦ ?_
  obtain ⟨G', X, f, g, h, hG', hT⟩ := hrot G hG
  refine Q.ext_of_isTriangulatedClosed₂ _ ((tensorRight L).map_distinguished _ hT)
    (hQ' _ ((π ⋙ tensorRight L).obj_mem_essImage X)) ?_
  exact Q.prop_of_iso ((shiftFunctor H (2 : ℤ)).mapIso (tensorCancelIso (β_ _ _ ≪≫ eL)).symm ≪≫
    (((tensorRight L).commShiftIso (2 : ℤ)).app _).symm)
      (Q.le_shift 2 _ (hQ _ ⟨⟨G', hG'⟩, ⟨Iso.refl _⟩⟩))

omit [(X : H) → (tensorRight X).CommShift ℤ] in
omit [∀ (X : H), (tensorRight X).IsTriangulated] [p.CommShift ℤ] [p.IsTriangulated]
  [j.CommShift ℤ] [j.IsTriangulated] [∀ (K : Z), IsIso (adjp.unit.app K)] [BZ.IsTriangulated] in
include adjp adjj eL hp hL hQ in
/-- Let the subcategory contain all $j_*p^*G$ and all $j_*p^*G \otimes L$.  Then it contains all
$j_*K$, by Beilinson's theorem on the projective line bundle over $Z$. -/
theorem prop_push [∀ K : Z, IsIso (adjp.unit.app K)] (BD : ObjectProperty D) [BD.IsTriangulated]
    [BD.IsClosedUnderIsomorphisms] [BZ.IsClosedUnderIsomorphisms]
    (hBD : ∀ K, BD K → BD (K ⊗ j.obj L)) (hBD' : ∀ K, BD K → BD (K ⊗ j.obj L'))
    (hBp : ∀ G, BZ G → BD (p.obj G)) (hBp' : ∀ K, BD K → BZ (p'.obj K))
    (hQL : ∀ G, BZ G → Q (j'.obj (p.obj G) ⊗ L)) {K : D} (hK : BD K) : Q (j'.obj K) := by
  let e : j.obj L ⊗ j.obj L' ≅ 𝟙_ D :=
    Functor.Monoidal.μIso j _ _ ≪≫ j.mapIso eL ≪≫ (Functor.Monoidal.εIso j).symm
  let K' := K ⊗ j.obj L'
  obtain ⟨C, a, b, hT⟩ := distinguished_cocone_triangle (adjp.counit.app K')
  have hC : IsZero (p'.obj C) := (Triangle.isZero₃_iff_isIso₁ _ (p'.map_distinguished _ hT)).2
    (IsIso.of_isIso_fac_left (adjp.right_triangle_components K'))
  obtain ⟨M, ⟨m⟩⟩ := exists_iso_pull_tensor adjp e hp hL hC
  let m' : C ⊗ j.obj L ≅ p.obj M := whiskerRightIso m _ ≪≫ tensorCancelIso (β_ _ _ ≪≫ e)
  have hM₀ := hBp _ (hBp' _ (hBD' _ hK))
  have hM : BZ M := by
    have h := hBp' _ (hBD _ (BD.ext_of_isTriangulatedClosed₃ _ hT hM₀ (hBD' _ hK)))
    exact BZ.prop_of_iso (p'.mapIso m' ≪≫ (asIso (adjp.unit.app M)).symm) h
  have hT' := j'.map_distinguished _ ((tensorRight (j.obj L)).map_distinguished _ hT)
  refine Q.prop_of_iso (j'.mapIso (tensorCancelIso (β_ _ _ ≪≫ e))) (Q.ext_of_isTriangulatedClosed₂ _
    hT' (Q.prop_of_iso (pushTensorIso adjj _ L) (hQL _ (hBp' _ (hBD' _ hK)))) ?_)
  exact Q.prop_of_iso (j'.mapIso m'.symm) (hQ _ ⟨⟨M, hM⟩, ⟨Iso.refl _⟩⟩)

omit [MonoidalCategory A] [MonoidalCategory Z] [MonoidalCategory D] [Preadditive D] in
omit [HasZeroObject A] [Pretriangulated A] [HasZeroObject D]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  [(X : A) → (tensorRight X).CommShift ℤ] [(X : Z) → (tensorRight X).CommShift ℤ]
  [(X : D) → (tensorRight X).CommShift ℤ] [π.Monoidal] in
omit [SymmetricCategory A] [SymmetricCategory Z] [SymmetricCategory D]
  [∀ (X : A), (tensorRight X).IsTriangulated] [∀ (X : Z), (tensorRight X).IsTriangulated]
  [∀ (X : D), (tensorRight X).IsTriangulated] [p.Monoidal]
  [∀ (K : A) (M : H), IsIso (adjπ.projectionMap K M)] [p.IsTriangulated] [j'.IsTriangulated]
  [π.CommShift ℤ] [π.IsTriangulated] [π'.IsTriangulated] [∀ (X : A), IsIso (adjπ.unit.app X)] in
include adjπ eL in
/-- Suppose that the objects $E_i$ lie in each triangulated subcategory with all $j_*p^*G$ and all
$\pi^*X \otimes L$, and that an object $R$ with only zero morphisms from the shifts of the $E_i$ is
zero.  Then $R = 0$ if it is right orthogonal to all $j_*p^*G$ and $\pi^*X \otimes L$. -/
theorem isZero_of_forall_prop {ι : Type*} (E : ι → H)
    (hE : ∀ (Q : ObjectProperty H) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms],
      divisorPart p j' BZ ≤ Q → (π ⋙ tensorRight L).essImage ≤ Q → ∀ i, Q (E i)) {R : H}
    (hspan : (∀ i (n : ℤ) (k : (E i)⟦n⟧ ⟶ R), k = 0) → IsZero R)
    (hR : (divisorPart p j' BZ).rightOrthogonal R) (hR' : IsZero (π'.obj (R ⊗ L'))) : IsZero R := by
  let Q := ((ObjectProperty.singleton R).shiftClosure ℤ).leftOrthogonal
  have : (divisorPart p j' BZ).IsStableUnderShift ℤ :=
    { isStableUnderShiftBy n := ⟨fun K ⟨G, ⟨e⟩⟩ ↦ ⟨⟨G.obj⟦n⟧, BZ.le_shift n _ G.property⟩,
        ⟨((p ⋙ j').commShiftIso n).app G.obj ≪≫ (shiftFunctor H n).mapIso e⟩⟩⟩ }
  have hQ : divisorPart p j' BZ ≤ Q := by
    rintro K hK Y k ⟨W, n, y, hW⟩
    obtain rfl := (ObjectProperty.singleton_iff _ _).1 hW
    exact (cancel_mono y.hom).1 (((divisorPart p j' BZ).rightOrthogonal.le_shift n _ hR
      (k ≫ y.hom) hK).trans zero_comp.symm)
  have hQ' : (π ⋙ tensorRight L).essImage ≤ Q := by
    rintro K ⟨X, ⟨e⟩⟩ Y k ⟨W, n, y, hW⟩
    obtain rfl := (ObjectProperty.singleton_iff _ _).1 hW
    have h : IsZero (π'.obj (R⟦n⟧ ⊗ L')) := ((shiftFunctor A n).map_isZero hR').of_iso
      (((tensorRight L' ⋙ π').commShiftIso n).app R)
    rw [← cancel_epi e.hom, ← cancel_mono y.hom, comp_zero, zero_comp, Category.assoc]
    exact eq_zero_of_forall_tensor_inverse eL
      (fun m ↦ (adjπ.homEquiv _ _).injective (h.eq_of_tgt _ _)) _
  exact hspan fun i n k ↦ Q.le_shift n _ (hE Q hQ hQ' i) k
    (ObjectProperty.le_shiftClosure _ _ (ObjectProperty.singleton_iff _ _ |>.2 rfl))

end Points

end Fibre

end Divisor

end DCAG.CayleyTrick
