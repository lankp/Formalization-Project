/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.CompatibleLifts
import FourierMukai.ForStacks.Algebra.Homology.MappingConeColimit
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.OfSequence
import StacksFrontier.Homology.Injectives.KInjective.FunctorialResolution
import StacksFrontier.Homology.QuasiIsoColimit

/-!
# The cone of a morphism between sequential colimits

Let `M₀ ⟶ M₁ ⟶ ⋯` be a sequence of monomorphisms and `K₀ ⟶ K₁ ⟶ ⋯` a sequence of complexes in a
Grothendieck abelian category, and let `θ : colim M ⟶ colim K` be a morphism of the derived
category.  If the morphisms from the `Mₛ` into `colim K` come from the terms of the sequence `K`,
then the triangle on `θ` is the colimit of a sequence of triangles on morphisms `Mₛ ⟶ Kᵣ₍ₛ₎`.

## Main results

* `DerivedCategory.exists_sequence_distTriang_of_colimit`: the statement above.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex Pretriangulated CochainComplex

universe w

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A]

instance (n : ℤ) (J : Type*) [Category* J] :
    PreservesColimitsOfShape J (CochainComplex.singleFunctor A n) :=
  inferInstanceAs (PreservesColimitsOfShape J (single A (.up ℤ) n))

section MappingCone

variable [HasDerivedCategory A] {X₁ X₂ Y₁ Y₂ : CochainComplex A ℤ} (φ₁ : X₁ ⟶ Y₁) {φ₂ : X₂ ⟶ Y₂}
  {a : X₁ ⟶ X₂} {b : Y₁ ⟶ Y₂}

/-- The third morphism `cone(φ) ⟶ X[1]` of the triangle of a morphism of complexes, in the derived
category. -/
noncomputable def mappingConeδ : Q.obj (mappingCone φ₁) ⟶ (Q.obj X₁)⟦(1 : ℤ)⟧ :=
  (Q.mapTriangle.obj (mappingCone.triangle φ₁)).mor₃

/-- The triangle of a morphism of complexes, with its second and third objects replaced by
isomorphic ones. -/
theorem distinguished_of_iso_mappingCone {Y : DerivedCategory A} {θ : Q.obj X₁ ⟶ Y}
    (e : Y ≅ Q.obj Y₁) {Z : DerivedCategory A} (e' : Z ≅ Q.obj (mappingCone φ₁))
    (h : θ ≫ e.hom = Q.map φ₁) :
    Triangle.mk θ (e.hom ≫ Q.map (mappingCone.inr φ₁) ≫ e'.inv) (e'.hom ≫ mappingConeδ φ₁) ∈
      distTriang (DerivedCategory A) :=
  isomorphic_distinguished _ (mappingCone_triangle_distinguished φ₁) _
    (Triangle.isoMk _ _ (Iso.refl _) e e' (h.trans (Category.id_comp _).symm)
      (show (e.hom ≫ Q.map (mappingCone.inr φ₁) ≫ e'.inv) ≫ e'.hom =
        e.hom ≫ Q.map (mappingCone.inr φ₁) by simp)
      (show (e'.hom ≫ mappingConeδ φ₁) ≫ (𝟙 (Q.obj X₁))⟦(1 : ℤ)⟧' = e'.hom ≫ mappingConeδ φ₁ by
        simp))

variable {φ₁}

theorem Q_map_inr_comp_mapOfHomotopy (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) :
    Q.map (mappingCone.inr φ₁) ≫ Q.map (mappingCone.mapOfHomotopy H) =
      Q.map b ≫ Q.map (mappingCone.inr φ₂) := by
  rw [← Functor.map_comp, ← Functor.map_comp, mappingCone.triangleMapOfHomotopy_comm₂]

theorem mappingConeδ_comp_shift_map (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) :
    mappingConeδ φ₁ ≫ (Q.map a)⟦(1 : ℤ)⟧' =
      Q.map (mappingCone.mapOfHomotopy H) ≫ mappingConeδ φ₂ := by
  let π₁ : mappingCone φ₁ ⟶ X₁⟦(1 : ℤ)⟧ := (mappingCone.triangle φ₁).mor₃
  let π₂ : mappingCone φ₂ ⟶ X₂⟦(1 : ℤ)⟧ := (mappingCone.triangle φ₂).mor₃
  have h : mappingCone.mapOfHomotopy H ≫ π₂ = π₁ ≫ a⟦(1 : ℤ)⟧' :=
    mappingCone.triangleMapOfHomotopy_comm₃ H
  change (Q.map π₁ ≫ (Q.commShiftIso (1 : ℤ)).hom.app X₁) ≫ (Q.map a)⟦(1 : ℤ)⟧' =
    Q.map (mappingCone.mapOfHomotopy H) ≫ Q.map π₂ ≫ (Q.commShiftIso (1 : ℤ)).hom.app X₂
  rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (Q.map π₁ ≫ ·) ((Q.commShiftIso (1 : ℤ)).hom.naturality a).symm

/-- The morphism of mapping cones induced by a homotopy, on the second morphisms of the triangles of
`distinguished_of_iso_mappingCone`. -/
theorem iso_hom_comp_inr_comp (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) {P₁ P₂ Z : DerivedCategory A}
    (e₁ : P₁ ≅ Q.obj Y₁) (e₂ : P₂ ≅ Q.obj Y₂) (e : Z ≅ Q.obj (mappingCone φ₂)) {p : P₁ ⟶ P₂}
    (hp : p ≫ e₂.hom = e₁.hom ≫ Q.map b) {i : Q.obj (mappingCone φ₁) ⟶ Z}
    (hi : i ≫ e.hom = Q.map (mappingCone.mapOfHomotopy H)) :
    (e₁.hom ≫ Q.map (mappingCone.inr φ₁) ≫ (Iso.refl _).inv) ≫ i =
      p ≫ e₂.hom ≫ Q.map (mappingCone.inr φ₂) ≫ e.inv := by
  rw [← cancel_mono e.hom]
  simp [hi, Q_map_inr_comp_mapOfHomotopy H, reassoc_of% hp]

/-- The morphism of mapping cones induced by a homotopy, on the third morphisms of the triangles of
`distinguished_of_iso_mappingCone`. -/
theorem iso_hom_comp_mappingConeδ_comp (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) {Z : DerivedCategory A}
    (e : Z ≅ Q.obj (mappingCone φ₂)) {i : Q.obj (mappingCone φ₁) ⟶ Z}
    (hi : i ≫ e.hom = Q.map (mappingCone.mapOfHomotopy H)) :
    ((Iso.refl _).hom ≫ mappingConeδ φ₁) ≫ (Q.map a)⟦(1 : ℤ)⟧' = i ≫ e.hom ≫ mappingConeδ φ₂ := by
  rw [reassoc_of% hi, ← mappingConeδ_comp_shift_map H]
  simp

end MappingCone

variable [IsGrothendieckAbelian.{w} A] [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
  [HasDerivedCategory A]

/-- **The triangle of a morphism between sequential colimits as a colimit of triangles.**  Let
`M₀ ⟶ M₁ ⟶ ⋯` be a sequence of monomorphisms and `K₀ ⟶ K₁ ⟶ ⋯` a sequence of complexes, and let
`θ : colim M ⟶ colim K` be a morphism of the derived category.  Suppose that the morphisms from
`Mₛ` and from `Mₛ[1]` to `colim K` factor through some `Kᵣ`, and that a morphism `Mₛ ⟶ Kᵣ` which
vanishes in `colim K` vanishes in some `Kᵣ'`.  Then there are `r₀ < r₁ < ⋯`, a sequence of complexes
`N₀ ⟶ N₁ ⟶ ⋯`, triangles `Mₛ ⟶ Kᵣ₍ₛ₎ ⟶ Nₛ ⟶ Mₛ[1]` and a triangle `colim M ⟶ colim K ⟶ colim N ⟶`
on `θ` to which they map by the morphisms into the colimits. -/
theorem exists_sequence_distTriang_of_colimit (K : ℕ ⥤ CochainComplex A ℤ) (M : ℕ ⥤ A)
    [∀ s, Mono (M.map (homOfLE (Nat.le_succ s)))]
    (θ : Q.obj ((CochainComplex.singleFunctor A 0).obj (colimit M)) ⟶ Q.obj (colimit K))
    (hfac : ∀ n : ℤ, n = 0 ∨ n = -1 → ∀ (s r : ℕ)
      (z : Q.obj ((CochainComplex.singleFunctor A n).obj (M.obj s)) ⟶ Q.obj (colimit K)),
      ∃ (r' : ℕ) (_ : r ≤ r')
        (w : Q.obj ((CochainComplex.singleFunctor A n).obj (M.obj s)) ⟶ Q.obj (K.obj r')),
          w ≫ Q.map (colimit.ι K r') = z)
    (hzero : ∀ (s r : ℕ)
      (w : Q.obj ((CochainComplex.singleFunctor A 0).obj (M.obj s)) ⟶ Q.obj (K.obj r)),
      w ≫ Q.map (colimit.ι K r) = 0 → ∃ (r' : ℕ) (h : r ≤ r'), w ≫ Q.map (K.map (homOfLE h)) = 0) :
    ∃ (r : ℕ → ℕ) (_ : StrictMono r) (N : ℕ ⥤ CochainComplex A ℤ)
      (β : ∀ s, Q.obj ((CochainComplex.singleFunctor A 0).obj (M.obj s)) ⟶ Q.obj (K.obj (r s)))
      (i : ∀ s, Q.obj (K.obj (r s)) ⟶ Q.obj (N.obj s))
      (δ : ∀ s, Q.obj (N.obj s) ⟶
        (Q.obj ((CochainComplex.singleFunctor A 0).obj (M.obj s)))⟦(1 : ℤ)⟧)
      (i' : Q.obj (colimit K) ⟶ Q.obj (colimit N))
      (δ' : Q.obj (colimit N) ⟶
        (Q.obj ((CochainComplex.singleFunctor A 0).obj (colimit M)))⟦(1 : ℤ)⟧),
      (∀ s, Triangle.mk (β s) (i s) (δ s) ∈ distTriang (DerivedCategory A)) ∧
      Triangle.mk θ i' δ' ∈ distTriang (DerivedCategory A) ∧
      (∀ s, β s ≫ Q.map (colimit.ι K (r s)) =
        Q.map ((CochainComplex.singleFunctor A 0).map (colimit.ι M s)) ≫ θ) ∧
      (∀ s, i s ≫ Q.map (colimit.ι N s) = Q.map (colimit.ι K (r s)) ≫ i') ∧
      ∀ s, δ s ≫ (Q.map ((CochainComplex.singleFunctor A 0).map (colimit.ι M s)))⟦(1 : ℤ)⟧' =
        Q.map (colimit.ι N s) ≫ δ' := by
  let R := Stacks.Injectives.kInjectiveResolutionFunctor A
  let η : 𝟭 _ ⟶ R := Stacks.Injectives.kInjectiveResolutionInclusion A
  let G := K ⋙ R
  let I := R.obj (colimit K)
  let c (r : ℕ) : G.obj r ⟶ I := R.map (colimit.ι K r)
  have hG (r : ℕ) : (G.obj r).IsKInjective := inferInstanceAs (R.obj _).IsKInjective
  have hGi (r : ℕ) (n : ℤ) : Injective ((G.obj r).X n) :=
    inferInstanceAs (Injective ((R.obj _).X n))
  have hc {r r' : ℕ} (h : r ≤ r') : G.map (homOfLE h) ≫ c r' = c r := by
    simp [G, c, ← Functor.map_comp]
  let e (L : CochainComplex A ℤ) : Q.obj L ≅ Q.obj (R.obj L) := asIso (Q.map (η.app L))
  have he {L L' : CochainComplex A ℤ} (f : L ⟶ L') :
      Q.map f ≫ (e L').hom = (e L).hom ≫ Q.map (R.map f) := by
    simp only [e, asIso_hom, ← Functor.map_comp]
    exact congrArg Q.map (η.naturality f)
  have h₀ (n : ℤ) (hn : n = 0 ∨ n = -1) (s : ℕ) :
      LiftsCocycles G c (M.obj s) (n - 1) n (n + 1) :=
    liftsCocycles_of_exists_fac c (by lia) rfl fun r z ↦ by
      obtain ⟨r', h, w, hw⟩ := hfac n hn s r (z ≫ (e _).inv)
      exact ⟨r', h, w ≫ (e _).hom, by
        rw [Category.assoc, ← he, reassoc_of% hw, Iso.inv_hom_id, Category.comp_id]⟩
  have h₂ (s : ℕ) : DetectsCoboundaries G c (M.obj s) (-1) 0 1 :=
    detectsCoboundaries_of_exists_eq_zero c rfl rfl fun r w hw ↦ by
      obtain ⟨r', h, hr'⟩ := hzero s r (w ≫ (e _).inv) (by
        rw [← cancel_mono (e _).hom, Category.assoc, Category.assoc, he, Iso.inv_hom_id_assoc,
          hw, zero_comp])
      refine ⟨r', h, ?_⟩
      have := hr' =≫ (e _).hom
      rwa [Category.assoc, Category.assoc, he, Iso.inv_hom_id_assoc, zero_comp] at this
  obtain ⟨t, ht⟩ := Q_map_surjective_of_isKInjective _ I (θ ≫ (e _).hom)
  obtain ⟨r, hr, b, k, H⟩ := exists_compatible_lifts hc M (colimit.ι M)
    (fun s ↦ colimit.w M _) (h₀ 0 (.inl rfl)) (h₀ (-1) (.inr rfl)) h₂ (toCocycle t)
    (toCocycle_comp_d t 1)
  -- the system of morphisms of complexes `Mₛ ⟶ Gᵣ₍ₛ₎`, homotopic to `t`
  let F := CochainComplex.singleFunctor A 0
  let G' := hr.monotone.functor ⋙ G
  let β : M ⋙ F ⟶ G' := NatTrans.ofSequence (fun s ↦ fromSingle rfl (b s) (H s).1) fun s ↦
    toCocycle_injective (by
      have := (H s).2.2.1
      refine (toCocycle_singleFunctor_map_comp _ _).trans ?_
      rwa [toCocycle_fromSingle, toCocycle_comp, toCocycle_fromSingle])
  let a (s : ℕ) : F.obj (M.obj s) ⟶ F.obj (colimit M) := F.map (colimit.ι M s)
  -- the colimit of the `Gᵣ₍ₛ₎` is quasi-isomorphic to `I`
  let γ : G' ⟶ (Functor.const ℕ).obj I :=
    { app s := c (r s)
      naturality _ _ f :=
        (hc (hr.monotone (leOfHom f))).trans (Category.comp_id _).symm }
  let u : colimit G' ⟶ I := colimit.desc G' ⟨I, γ⟩
  have hιu (s : ℕ) : colimit.ι G' s ≫ u = c (r s) := colimit.ι_desc _ _
  have : hr.monotone.functor.Final :=
    hr.monotone.final_functor_iff.2 fun s ↦ ⟨s, hr.le_apply⟩
  have : QuasiIso u := by
    let ζ : hr.monotone.functor ⋙ K ⟶ G' := Functor.whiskerLeft _ (Functor.whiskerLeft K η)
    have : QuasiIso (colimMap ζ) := Stacks.HomologyColimit.quasiIso_colimMap ζ fun s ↦
      inferInstanceAs (QuasiIso (η.app (K.obj (r s))))
    have hζ : colimMap ζ ≫ u = (Functor.Final.colimitIso hr.monotone.functor K).hom ≫
        η.app (colimit K) := colimit.hom_ext fun s ↦ by
      rw [ι_colimMap_assoc, hιu, Functor.Final.ι_colimitIso_hom_assoc]
      exact (η.naturality (colimit.ι K (r s))).symm
    have : QuasiIso (colimMap ζ ≫ u) := by
      rw [hζ]
      have : QuasiIso (η.app (colimit K)) :=
        inferInstanceAs (QuasiIso ((Stacks.Injectives.kInjectiveResolutionInclusion A).app _))
      infer_instance
    exact quasiIso_of_comp_left (colimMap ζ) u
  have hk (s : ℕ) :
      toCocycle (β.app s ≫ colimit.ι G' s ≫ u) = toCocycle (a s ≫ t) + k s ≫ I.d (-1) 0 := by
    rw [hιu, toCocycle_comp, toCocycle_singleFunctor_map_comp, ← (H s).2.1]
    exact congrArg (· ≫ (c (r s)).f 0) (toCocycle_fromSingle (rfl : (0 : ℤ) + 1 = 1) (b s) (H s).1)
  let h (s : ℕ) : Homotopy (β.app s ≫ colimit.ι G' s ≫ u) (a s ≫ t) :=
    homotopyFromSingle rfl _ _ (k s) (hk s)
  let κ : mappingConeFunctor β ⟶ (Functor.const ℕ).obj (mappingCone t) :=
    NatTrans.ofSequence (fun s ↦ mappingCone.mapOfHomotopy (h s)) fun s ↦
      (mappingCone_map_comp_mapOfHomotopy β a (fun s ↦ colimit.ι G' s ≫ u) h
        (homOfLE (Nat.le_succ s)) (by simp [a, ← Functor.map_comp]) (by simp)
        (fun p q ↦ singleFunctor_map_f_comp_homotopyFromSingle_hom rfl (hk (s + 1)) (hk s)
          (M.map (homOfLE (Nat.le_succ s))) (H s).2.2.2 p q)).trans (Category.comp_id _).symm
  let N := mappingConeFunctor β
  let v : colimit N ⟶ mappingCone t := colimit.desc N ⟨_, κ⟩
  have hv (s : ℕ) : colimit.ι N s ≫ v = mappingCone.mapOfHomotopy (h s) := colimit.ι_desc _ _
  have : QuasiIso v := quasiIso_of_isColimit_mappingConeFunctor β
    (isColimitOfPreserves F (colimit.isColimit M)) (colimit.isColimit G') (colimit.isColimit N)
    u h v hv
  have : IsIso (Q.map v) := inferInstance
  have hQv (s : ℕ) : Q.map (colimit.ι N s) ≫ (asIso (Q.map v)).hom =
      Q.map (mappingCone.mapOfHomotopy (h s)) :=
    (Functor.map_comp _ _ _).symm.trans (congrArg Q.map (hv s))
  refine ⟨r, hr, N, fun s ↦ Q.map (β.app s) ≫ (e (K.obj (r s))).inv,
    fun s ↦ (e (K.obj (r s))).hom ≫ Q.map (mappingCone.inr (β.app s)) ≫ (Iso.refl _).inv,
    fun s ↦ (Iso.refl _).hom ≫ mappingConeδ (β.app s),
    (e _).hom ≫ Q.map (mappingCone.inr t) ≫ (asIso (Q.map v)).inv,
    (asIso (Q.map v)).hom ≫ mappingConeδ t,
    fun s ↦ distinguished_of_iso_mappingCone _ (e _) (Iso.refl _) (by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]),
    distinguished_of_iso_mappingCone t (e _) (asIso (Q.map v)) ht.symm,
    fun s ↦ ?_,
    fun s ↦ iso_hom_comp_inr_comp (h s) (e (K.obj (r s))) (e _) _ (by rw [he, hιu]) (hQv s),
    fun s ↦ iso_hom_comp_mappingConeδ_comp (h s) _ (hQv s)⟩
  have hβ : Q.map (β.app s) ≫ Q.map (c (r s)) = Q.map (a s) ≫ Q.map t := by
    rw [← hιu, ← Functor.map_comp, ← Functor.map_comp, Q_map_eq_of_homotopy _ (h s)]
  rw [← cancel_mono (e _).hom, Category.assoc, Category.assoc, Category.assoc, he,
    Iso.inv_hom_id_assoc, ← ht]
  exact hβ

end DerivedCategory
