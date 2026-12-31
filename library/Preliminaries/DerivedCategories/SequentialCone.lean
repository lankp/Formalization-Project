/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Preliminaries.DerivedCategories.CompatibleLifts
public import Preliminaries.HomologicalAlgebra.MappingConeColimit
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.MoreOnAlgebra.QuasiIsoColimit

/-!
# The cone of a morphism between sequential colimits

Let `M₀ ⟶ M₁ ⟶ ⋯` be a sequence of monomorphisms and `K₀ ⟶ K₁ ⟶ ⋯` a sequence of complexes in a
Grothendieck abelian category, and let `θ : colim M ⟶ colim K` be a morphism of the derived
category.  If the morphisms from the `Mₛ` into `colim K` come from the terms of the sequence `K`,
then the triangle on `θ` is the colimit of a sequence of triangles on morphisms `Mₛ ⟶ Kᵣ₍ₛ₎`.

## Main results

* `DerivedCategory.exists_sequence_distTriang_of_colimit`: the statement above.
-/

@[expose] public section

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

/-- For a square of complexes with sides `φ₁`, `φ₂`, `a`, `b` commuting up to a homotopy, the
induced morphism of cones restricts to `b` along the inclusions `Y₁ ⟶ cone(φ₁)` and `Y₂ ⟶ cone(φ₂)`,
in the derived category. -/
theorem Q_map_inr_comp_mapOfHomotopy (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) :
    Q.map (mappingCone.inr φ₁) ≫ Q.map (mappingCone.mapOfHomotopy H) =
      Q.map b ≫ Q.map (mappingCone.inr φ₂) := by
  rw [← Functor.map_comp, ← Functor.map_comp, mappingCone.triangleMapOfHomotopy_comm₂]

/-- For a square of complexes with sides `φ₁`, `φ₂`, `a`, `b` commuting up to a homotopy, the
induced morphism of cones is compatible with the third morphisms `cone(φ₁) ⟶ X₁[1]` and
`cone(φ₂) ⟶ X₂[1]` of the triangles and with `a[1]`, in the derived category. -/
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
private theorem iso_hom_comp_inr_comp (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) {P₁ P₂ Z : DerivedCategory A}
    (e₁ : P₁ ≅ Q.obj Y₁) (e₂ : P₂ ≅ Q.obj Y₂) (e : Z ≅ Q.obj (mappingCone φ₂)) {p : P₁ ⟶ P₂}
    (hp : p ≫ e₂.hom = e₁.hom ≫ Q.map b) {i : Q.obj (mappingCone φ₁) ⟶ Z}
    (hi : i ≫ e.hom = Q.map (mappingCone.mapOfHomotopy H)) :
    (e₁.hom ≫ Q.map (mappingCone.inr φ₁) ≫ (Iso.refl _).inv) ≫ i =
      p ≫ e₂.hom ≫ Q.map (mappingCone.inr φ₂) ≫ e.inv := by
  rw [← cancel_mono e.hom]
  simp [hi, Q_map_inr_comp_mapOfHomotopy H, reassoc_of% hp]

/-- The morphism of mapping cones induced by a homotopy, on the third morphisms of the triangles of
`distinguished_of_iso_mappingCone`. -/
private theorem iso_hom_comp_mappingConeδ_comp (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂))
    {Z : DerivedCategory A} (e : Z ≅ Q.obj (mappingCone φ₂)) {i : Q.obj (mappingCone φ₁) ⟶ Z}
    (hi : i ≫ e.hom = Q.map (mappingCone.mapOfHomotopy H)) :
    ((Iso.refl _).hom ≫ mappingConeδ φ₁) ≫ (Q.map a)⟦(1 : ℤ)⟧' = i ≫ e.hom ≫ mappingConeδ φ₂ := by
  rw [reassoc_of% hi, ← mappingConeδ_comp_shift_map H]
  simp

/-- The morphism of mapping cones induced by a homotopy, on the first morphisms of the triangles of
`distinguished_of_iso_mappingCone`. -/
private theorem comp_iso_inv_comp (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) {P₁ P₂ : DerivedCategory A}
    (e₁ : P₁ ≅ Q.obj Y₁) (e₂ : P₂ ≅ Q.obj Y₂) {p : P₁ ⟶ P₂}
    (hp : p ≫ e₂.hom = e₁.hom ≫ Q.map b) {θ : Q.obj X₂ ⟶ P₂} (hθ : θ ≫ e₂.hom = Q.map φ₂) :
    (Q.map φ₁ ≫ e₁.inv) ≫ p = Q.map a ≫ θ := by
  rw [← cancel_mono e₂.hom, Category.assoc, Category.assoc, Category.assoc, hp,
    Iso.inv_hom_id_assoc, hθ, ← Functor.map_comp, ← Functor.map_comp, Q_map_eq_of_homotopy _ H]

end MappingCone

variable [IsGrothendieckAbelian.{w} A] [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A]
  [HasDerivedCategory A]

open DCAG.Injectives

variable {L L' : CochainComplex A ℤ}

/-! ### Sequences of K-injective resolutions

Let `R` be AxiomMath's functor of K-injective resolutions. -/

variable (L) in
/-- The isomorphism `Q(L) ≅ Q(R L)` of the derived category given by the K-injective resolution
`L ⟶ R L` of AxiomMath's `kInjectiveResolutionFunctor`. -/
noncomputable def isoKInjectiveResolution :
    Q.obj L ≅ Q.obj ((kInjectiveResolutionFunctor A).obj L) :=
  asIso (Q.map ((kInjectiveResolutionInclusion A).app L))

omit [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A] in
variable (L) in
/-- The isomorphism `Q(L) ≅ Q(R L)` is the image in the derived category of the K-injective
resolution `L ⟶ R L`. -/
theorem isoKInjectiveResolution_hom :
    (isoKInjectiveResolution L).hom = Q.map ((kInjectiveResolutionInclusion A).app L) :=
  rfl

omit [HasColimitsOfShape ℕ A] [HasExactColimitsOfShape ℕ A] in
/-- The isomorphisms `Q(L) ≅ Q(R L)` are natural in `L`. -/
theorem Q_map_comp_isoKInjectiveResolution_hom (f : L ⟶ L') :
    Q.map f ≫ (isoKInjectiveResolution L').hom =
      (isoKInjectiveResolution L).hom ≫ Q.map ((kInjectiveResolutionFunctor A).map f) := by
  rw [isoKInjectiveResolution_hom, isoKInjectiveResolution_hom]
  simp only [← Functor.map_comp]
  exact congrArg Q.map ((kInjectiveResolutionInclusion A).naturality f)

omit [HasExactColimitsOfShape ℕ A] in
private theorem liftsCocycles_kInjectiveResolution (K : ℕ ⥤ CochainComplex A ℤ) (X : A) (n : ℤ)
    (hfac : ∀ (r : ℕ) (z : Q.obj ((CochainComplex.singleFunctor A n).obj X) ⟶ Q.obj (colimit K)),
      ∃ (r' : ℕ) (_ : r ≤ r') (w : Q.obj ((CochainComplex.singleFunctor A n).obj X) ⟶
        Q.obj (K.obj r')), w ≫ Q.map (colimit.ι K r') = z) :
    LiftsCocycles (K ⋙ kInjectiveResolutionFunctor A)
      (fun r ↦ (kInjectiveResolutionFunctor A).map (colimit.ι K r)) X (n - 1) n (n + 1) :=
  have (r : ℕ) : ((K ⋙ kInjectiveResolutionFunctor A).obj r).IsKInjective :=
    inferInstanceAs ((kInjectiveResolutionFunctor A).obj _).IsKInjective
  liftsCocycles_of_exists_fac _ (by lia) rfl fun r z ↦ by
    obtain ⟨r', h, w, hw⟩ := hfac r (z ≫ (isoKInjectiveResolution _).inv)
    exact ⟨r', h, w ≫ (isoKInjectiveResolution _).hom, by
      rw [Category.assoc, ← Q_map_comp_isoKInjectiveResolution_hom, reassoc_of% hw,
        Iso.inv_hom_id, Category.comp_id]⟩

omit [HasExactColimitsOfShape ℕ A] in
private theorem detectsCoboundaries_kInjectiveResolution (K : ℕ ⥤ CochainComplex A ℤ) (X : A)
    (hzero : ∀ (r : ℕ) (w : Q.obj ((CochainComplex.singleFunctor A 0).obj X) ⟶ Q.obj (K.obj r)),
      w ≫ Q.map (colimit.ι K r) = 0 → ∃ (r' : ℕ) (h : r ≤ r'), w ≫ Q.map (K.map (homOfLE h)) = 0) :
    DetectsCoboundaries (K ⋙ kInjectiveResolutionFunctor A)
      (fun r ↦ (kInjectiveResolutionFunctor A).map (colimit.ι K r)) X (-1) 0 1 :=
  have (r : ℕ) : ((K ⋙ kInjectiveResolutionFunctor A).obj r).IsKInjective :=
    inferInstanceAs ((kInjectiveResolutionFunctor A).obj _).IsKInjective
  detectsCoboundaries_of_exists_eq_zero _ rfl rfl fun r w hw ↦ by
    obtain ⟨r', h, hr'⟩ := hzero r (w ≫ (isoKInjectiveResolution _).inv) (by
      rw [← cancel_mono (isoKInjectiveResolution _).hom, Category.assoc, Category.assoc,
        Q_map_comp_isoKInjectiveResolution_hom, Iso.inv_hom_id_assoc, hw, zero_comp])
    refine ⟨r', h, ?_⟩
    have := hr' =≫ (isoKInjectiveResolution _).hom
    rwa [Category.assoc, Category.assoc, Q_map_comp_isoKInjectiveResolution_hom,
      Iso.inv_hom_id_assoc, zero_comp] at this

omit [IsGrothendieckAbelian.{w} A] [HasExactColimitsOfShape ℕ A] [HasDerivedCategory A] in
/-- Compatible lifts of the cocycle of `t : colim M ⟶ I` as morphisms of complexes `Mₛ ⟶ Gᵣ₍ₛ₎`. -/
private theorem exists_natTrans_toCocycle_eq {G : ℕ ⥤ CochainComplex A ℤ} {I : CochainComplex A ℤ}
    {c : ∀ r, G.obj r ⟶ I} (hc : ∀ {r r' : ℕ} (h : r ≤ r'), G.map (homOfLE h) ≫ c r' = c r)
    [∀ r n, Injective ((G.obj r).X n)] [∀ n, Injective (I.X n)] (M : ℕ ⥤ A)
    [∀ s, Mono (M.map (homOfLE (Nat.le_succ s)))]
    (h₀ : ∀ s, LiftsCocycles G c (M.obj s) (-1) 0 1)
    (h₁ : ∀ s, LiftsCocycles G c (M.obj s) (-2) (-1) 0)
    (h₂ : ∀ s, DetectsCoboundaries G c (M.obj s) (-1) 0 1)
    (t : (CochainComplex.singleFunctor A 0).obj (colimit M) ⟶ I) :
    ∃ (r : ℕ → ℕ) (hr : StrictMono r)
      (β : M ⋙ CochainComplex.singleFunctor A 0 ⟶ hr.monotone.functor ⋙ G)
      (k : ∀ s, M.obj s ⟶ I.X (-1)),
      (∀ s, toCocycle (β.app s ≫ c (r s)) =
        toCocycle ((CochainComplex.singleFunctor A 0).map (colimit.ι M s) ≫ t) +
          k s ≫ I.d (-1) 0) ∧ ∀ s, M.map (homOfLE (Nat.le_succ s)) ≫ k (s + 1) = k s := by
  obtain ⟨r, hr, b, k, H⟩ := exists_compatible_lifts hc M (colimit.ι M)
    (fun s ↦ colimit.w M _) h₀ h₁ h₂ (toCocycle t) (toCocycle_comp_d t 1)
  let β : M ⋙ CochainComplex.singleFunctor A 0 ⟶ hr.monotone.functor ⋙ G :=
    NatTrans.ofSequence (fun s ↦ fromSingle rfl (b s) (H s).1) fun s ↦ toCocycle_injective (by
      have := (H s).2.2.1
      refine (toCocycle_singleFunctor_map_comp _ _).trans ?_
      rwa [toCocycle_fromSingle, toCocycle_comp, toCocycle_fromSingle])
  refine ⟨r, hr, β, k, fun s ↦ ?_, fun s ↦ (H s).2.2.2⟩
  rw [toCocycle_comp, toCocycle_singleFunctor_map_comp, ← (H s).2.1]
  exact congrArg (· ≫ (c (r s)).f 0) (toCocycle_fromSingle (rfl : (0 : ℤ) + 1 = 1) (b s) (H s).1)

omit [HasDerivedCategory A] in
/-- For a cofinal sequence `r`, the colimit of the resolutions of the `Kᵣ₍ₛ₎` is quasi-isomorphic to
the resolution of `colim K`. -/
private theorem exists_quasiIso_colimit_kInjectiveResolution (K : ℕ ⥤ CochainComplex A ℤ)
    {r : ℕ → ℕ} (hr : StrictMono r) :
    ∃ u : colimit (hr.monotone.functor ⋙ K ⋙ kInjectiveResolutionFunctor A) ⟶
        (kInjectiveResolutionFunctor A).obj (colimit K),
      QuasiIso u ∧ ∀ s, colimit.ι (hr.monotone.functor ⋙ K ⋙ kInjectiveResolutionFunctor A) s ≫ u =
        (kInjectiveResolutionFunctor A).map (colimit.ι K (r s)) := by
  let R := kInjectiveResolutionFunctor A
  let η : 𝟭 _ ⟶ R := kInjectiveResolutionInclusion A
  let G' := hr.monotone.functor ⋙ K ⋙ R
  let u : colimit G' ⟶ R.obj (colimit K) := colimit.desc G' ⟨_,
    { app s := R.map (colimit.ι K (r s))
      naturality _ _ f := (R.map_comp _ _).symm.trans ((congrArg R.map
        (colimit.w K (hr.monotone.functor.map f))).trans (Category.comp_id _).symm) }⟩
  have hιu (s : ℕ) : colimit.ι G' s ≫ u = R.map (colimit.ι K (r s)) := colimit.ι_desc _ _
  have : hr.monotone.functor.Final :=
    hr.monotone.final_functor_iff.2 fun s ↦ ⟨s, hr.le_apply⟩
  let ζ : hr.monotone.functor ⋙ K ⟶ G' := Functor.whiskerLeft _ (Functor.whiskerLeft K η)
  have : QuasiIso (colimMap ζ) := DCAG.HomologyColimit.quasiIso_colimMap ζ fun s ↦
    inferInstanceAs (QuasiIso (η.app (K.obj (r s))))
  have hζ : colimMap ζ ≫ u = (Functor.Final.colimitIso hr.monotone.functor K).hom ≫
      η.app (colimit K) := colimit.hom_ext fun s ↦ by
    rw [ι_colimMap_assoc, hιu, Functor.Final.ι_colimitIso_hom_assoc]
    exact (η.naturality (colimit.ι K (r s))).symm
  have : QuasiIso (colimMap ζ ≫ u) := by
    rw [hζ]
    have : QuasiIso (η.app (colimit K)) :=
      inferInstanceAs (QuasiIso ((kInjectiveResolutionInclusion A).app _))
    infer_instance
  exact ⟨u, quasiIso_of_comp_left (colimMap ζ) u, hιu⟩

omit [IsGrothendieckAbelian.{w} A] [HasDerivedCategory A] in
/-- Compatible homotopies from `β` to `t` give a quasi-isomorphism from the colimit of the mapping
cones of `β` to the mapping cone of `t`. -/
private theorem exists_quasiIso_colimit_mappingConeFunctor {M : ℕ ⥤ A}
    {G : ℕ ⥤ CochainComplex A ℤ} {I : CochainComplex A ℤ}
    (β : M ⋙ CochainComplex.singleFunctor A 0 ⟶ G) (u : colimit G ⟶ I) [QuasiIso u]
    (t : (CochainComplex.singleFunctor A 0).obj (colimit M) ⟶ I) (k : ∀ s, M.obj s ⟶ I.X (-1))
    (hk : ∀ s, toCocycle (β.app s ≫ colimit.ι G s ≫ u) =
      toCocycle ((CochainComplex.singleFunctor A 0).map (colimit.ι M s) ≫ t) + k s ≫ I.d (-1) 0)
    (hk' : ∀ s, M.map (homOfLE (Nat.le_succ s)) ≫ k (s + 1) = k s) :
    ∃ (h : ∀ s, Homotopy (β.app s ≫ colimit.ι G s ≫ u)
        ((CochainComplex.singleFunctor A 0).map (colimit.ι M s) ≫ t))
      (v : colimit (mappingConeFunctor β) ⟶ mappingCone t), QuasiIso v ∧
        ∀ s, colimit.ι (mappingConeFunctor β) s ≫ v = mappingCone.mapOfHomotopy (h s) := by
  let F := CochainComplex.singleFunctor A 0
  let a (s : ℕ) : F.obj (M.obj s) ⟶ F.obj (colimit M) := F.map (colimit.ι M s)
  let h (s : ℕ) : Homotopy (β.app s ≫ colimit.ι G s ≫ u) (a s ≫ t) :=
    homotopyFromSingle rfl _ _ (k s) (hk s)
  let κ : mappingConeFunctor β ⟶ (Functor.const ℕ).obj (mappingCone t) :=
    NatTrans.ofSequence (fun s ↦ mappingCone.mapOfHomotopy (h s)) fun s ↦
      (mappingCone_map_comp_mapOfHomotopy β a (fun s ↦ colimit.ι G s ≫ u) h
        (homOfLE (Nat.le_succ s)) ((F.map_comp _ _).symm.trans (congrArg _ (colimit.w M _)))
        (by simp)
        (fun p q ↦ singleFunctor_map_f_comp_homotopyFromSingle_hom rfl (hk (s + 1)) (hk s)
          (M.map (homOfLE (Nat.le_succ s))) (hk' s) p q)).trans (Category.comp_id _).symm
  let v : colimit (mappingConeFunctor β) ⟶ mappingCone t := colimit.desc _ ⟨_, κ⟩
  have hv (s : ℕ) : colimit.ι (mappingConeFunctor β) s ≫ v = mappingCone.mapOfHomotopy (h s) :=
    colimit.ι_desc _ _
  exact ⟨h, v, quasiIso_of_isColimit_mappingConeFunctor β
    (isColimitOfPreserves F (colimit.isColimit M)) (colimit.isColimit G)
    (colimit.isColimit (mappingConeFunctor β)) u h v hv, hv⟩

/-- The sequence of mapping cones with its quasi-isomorphism to the mapping cone of `t`. -/
private theorem exists_quasiIso_mappingCone_of_colimit (K : ℕ ⥤ CochainComplex A ℤ) (M : ℕ ⥤ A)
    [∀ s, Mono (M.map (homOfLE (Nat.le_succ s)))]
    (hfac : ∀ n : ℤ, n = 0 ∨ n = -1 → ∀ (s r : ℕ)
      (z : Q.obj ((CochainComplex.singleFunctor A n).obj (M.obj s)) ⟶ Q.obj (colimit K)),
      ∃ (r' : ℕ) (_ : r ≤ r')
        (w : Q.obj ((CochainComplex.singleFunctor A n).obj (M.obj s)) ⟶ Q.obj (K.obj r')),
          w ≫ Q.map (colimit.ι K r') = z)
    (hzero : ∀ (s r : ℕ)
      (w : Q.obj ((CochainComplex.singleFunctor A 0).obj (M.obj s)) ⟶ Q.obj (K.obj r)),
      w ≫ Q.map (colimit.ι K r) = 0 → ∃ (r' : ℕ) (h : r ≤ r'), w ≫ Q.map (K.map (homOfLE h)) = 0)
    (t : (CochainComplex.singleFunctor A 0).obj (colimit M) ⟶
      (kInjectiveResolutionFunctor A).obj (colimit K)) :
    ∃ (r : ℕ → ℕ) (hr : StrictMono r) (β : M ⋙ CochainComplex.singleFunctor A 0 ⟶
        hr.monotone.functor ⋙ K ⋙ kInjectiveResolutionFunctor A)
      (u : colimit (hr.monotone.functor ⋙ K ⋙ kInjectiveResolutionFunctor A) ⟶
        (kInjectiveResolutionFunctor A).obj (colimit K))
      (h : ∀ s, Homotopy (β.app s ≫ colimit.ι _ s ≫ u)
        ((CochainComplex.singleFunctor A 0).map (colimit.ι M s) ≫ t))
      (v : colimit (mappingConeFunctor β) ⟶ mappingCone t), QuasiIso v ∧
      (∀ s, colimit.ι (hr.monotone.functor ⋙ K ⋙ kInjectiveResolutionFunctor A) s ≫ u =
        (kInjectiveResolutionFunctor A).map (colimit.ι K (r s))) ∧
      ∀ s, colimit.ι (mappingConeFunctor β) s ≫ v = mappingCone.mapOfHomotopy (h s) := by
  let R := kInjectiveResolutionFunctor A
  have hG (r : ℕ) (n : ℤ) : Injective (((K ⋙ R).obj r).X n) :=
    inferInstanceAs (Injective ((R.obj _).X n))
  obtain ⟨r, hr, β, k, hk, hk'⟩ := exists_natTrans_toCocycle_eq (G := K ⋙ R)
    (c := fun r ↦ R.map (colimit.ι K r)) (fun h ↦ by simp [← Functor.map_comp]) M
    (fun s ↦ liftsCocycles_kInjectiveResolution K _ 0 (hfac 0 (.inl rfl) s))
    (fun s ↦ liftsCocycles_kInjectiveResolution K _ (-1) (hfac (-1) (.inr rfl) s))
    (fun s ↦ detectsCoboundaries_kInjectiveResolution K _ (hzero s)) t
  obtain ⟨u, hu, hιu⟩ := exists_quasiIso_colimit_kInjectiveResolution K hr
  obtain ⟨h, v, hv, hιv⟩ := exists_quasiIso_colimit_mappingConeFunctor β u t k
    (fun s ↦ by rw [hιu]; exact hk s) hk'
  exact ⟨r, hr, β, u, h, v, hv, hιu, hιv⟩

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
  let R := kInjectiveResolutionFunctor A
  let e (L : CochainComplex A ℤ) : Q.obj L ≅ Q.obj (R.obj L) := isoKInjectiveResolution L
  obtain ⟨t, ht⟩ := Q_map_surjective_of_isKInjective _ (R.obj (colimit K)) (θ ≫ (e _).hom)
  obtain ⟨r, hr, β, u, h, v, hvq, hu, hv⟩ :=
    exists_quasiIso_mappingCone_of_colimit K M hfac hzero t
  let N := mappingConeFunctor β
  have hQv (s : ℕ) : Q.map (colimit.ι N s) ≫ (asIso (Q.map v)).hom =
      Q.map (mappingCone.mapOfHomotopy (h s)) :=
    (Functor.map_comp _ _ _).symm.trans (congrArg Q.map (hv s))
  have hb (s : ℕ) : Q.map (colimit.ι K (r s)) ≫ (e _).hom =
      (e (K.obj (r s))).hom ≫ Q.map (colimit.ι (hr.monotone.functor ⋙ K ⋙ R) s ≫ u) := by
    rw [Q_map_comp_isoKInjectiveResolution_hom, hu]
  exact ⟨r, hr, N, fun s ↦ Q.map (β.app s) ≫ (e (K.obj (r s))).inv,
    fun s ↦ (e (K.obj (r s))).hom ≫ Q.map (mappingCone.inr (β.app s)) ≫ (Iso.refl _).inv,
    fun s ↦ (Iso.refl _).hom ≫ mappingConeδ (β.app s),
    (e _).hom ≫ Q.map (mappingCone.inr t) ≫ (asIso (Q.map v)).inv,
    (asIso (Q.map v)).hom ≫ mappingConeδ t,
    fun s ↦ distinguished_of_iso_mappingCone _ (e _) (Iso.refl _) (by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]),
    distinguished_of_iso_mappingCone t (e _) (asIso (Q.map v)) ht.symm,
    fun s ↦ comp_iso_inv_comp (h s) (e _) (e _) (hb s) ht.symm,
    fun s ↦ iso_hom_comp_inr_comp (h s) (e (K.obj (r s))) (e _) _ (hb s) (hQv s),
    fun s ↦ iso_hom_comp_mappingConeδ_comp (h s) _ (hQv s)⟩

end DerivedCategory
