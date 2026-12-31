/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/DerivedAdjunction.lean
StacksFrontier/Homology/HomComplex/DerivedAdjunctionHomMapTail.lean
StacksFrontier/Homology/HomComplex/DerivedAdjunctionTensorPrefix.lean
StacksFrontier/Homology/HomComplex/DerivedAdjunctionTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Tensor–Hom adjunctions on the derived category

A tensor–Hom adjunction on `D(R)` consists of an associative and symmetric tensor product and an
internal Hom with natural bijections `Hom(K, RHom(L, M)) ≅ Hom(K ⊗ᴸ L, M)`.  This module contains
what follows from the adjunction alone.

## Main definitions

* `DCAG.DerivedHom.DerivedHomAdjunction`: a tensor–Hom adjunction on `D(R)`.
* `DCAG.DerivedHom.DerivedHomAdjunction.evaluation`: the map `RHom(L, M) ⊗ᴸ L ⟶ M`.
* `DCAG.DerivedHom.DerivedHomAdjunction.internalCurryMor`: the map
  `RHom(L, M) ⊗ᴸ K ⟶ RHom(RHom(K, L), M)`.
* `DCAG.DerivedHom.DerivedHomAdjunction.curryIso`: the isomorphism
  `RHom(K, RHom(L, M)) ≅ RHom(K ⊗ᴸ L, M)`.

## Main results

* `DCAG.DerivedHom.DerivedHomAdjunction.homEquiv_comp_hom_map`: the bijection is natural in all
  three variables.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0A65](https://stacks.math.columbia.edu/tag/0A65)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v w

namespace DCAG.DerivedHom

/-- A tensor–Hom adjunction on `D(R)`: an associative and symmetric tensor product and an internal
Hom, with natural bijections `Hom(K, RHom(L, M)) ≅ Hom(K ⊗ᴸ L, M)`. -/
structure DerivedHomAdjunction (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{v} R)] where
  /-- The tensor product `K ⊗ᴸ L`. -/
  tensor : DerivedCategory (ModuleCat.{v} R) × DerivedCategory (ModuleCat.{v} R) ⥤
    DerivedCategory (ModuleCat.{v} R)
  /-- The tensor product is associative. -/
  tensorAssoc (K L M : DerivedCategory (ModuleCat.{v} R)) :
    tensor.obj (tensor.obj (K, L), M) ≅ tensor.obj (K, tensor.obj (L, M))
  /-- The tensor product is symmetric. -/
  tensorSwap (K L : DerivedCategory (ModuleCat.{v} R)) :
    tensor.obj (K, L) ≅ tensor.obj (L, K)
  /-- The associativity is natural. -/
  tensorAssoc_naturality {K K' L L' M M' : DerivedCategory (ModuleCat.{v} R)}
      (f : K ⟶ K') (g : L ⟶ L') (h : M ⟶ M') :
    tensor.map (tensor.map (f, g), h) ≫ (tensorAssoc K' L' M').hom =
      (tensorAssoc K L M).hom ≫ tensor.map (f, tensor.map (g, h))
  /-- The symmetry is natural. -/
  tensorSwap_naturality {K K' L L' : DerivedCategory (ModuleCat.{v} R)}
      (f : K ⟶ K') (g : L ⟶ L') :
    tensor.map (f, g) ≫ (tensorSwap K' L').hom =
      (tensorSwap K L).hom ≫ tensor.map (g, f)
  /-- The internal Hom `RHom(L, M)`, contravariant in `L`. -/
  hom : (DerivedCategory (ModuleCat.{v} R))ᵒᵖ × DerivedCategory (ModuleCat.{v} R) ⥤
    DerivedCategory (ModuleCat.{v} R)
  /-- The bijection `Hom(K, RHom(L, M)) ≅ Hom(K ⊗ᴸ L, M)`. -/
  homEquiv (K L M : DerivedCategory (ModuleCat.{v} R)) :
    (K ⟶ hom.obj (Opposite.op L, M)) ≃+ (tensor.obj (K, L) ⟶ M)
  /-- The bijection is natural in `K`. -/
  homEquiv_naturality_left {K K' L M : DerivedCategory (ModuleCat.{v} R)}
      (f : K' ⟶ K) (a : K ⟶ hom.obj (Opposite.op L, M)) :
    homEquiv K' L M (f ≫ a) =
      tensor.map (f, 𝟙 L) ≫ homEquiv K L M a
  /-- The bijection is natural in `L`. -/
  homEquiv_dinaturality {K L L' M : DerivedCategory (ModuleCat.{v} R)}
      (g : L' ⟶ L) (a : K ⟶ hom.obj (Opposite.op L, M)) :
    homEquiv K L' M (a ≫ hom.map (g.op, 𝟙 M)) =
      tensor.map (𝟙 K, g) ≫ homEquiv K L M a
  /-- The bijection is natural in `M`. -/
  homEquiv_naturality_right {K L M M' : DerivedCategory (ModuleCat.{v} R)}
      (g : M ⟶ M') (a : K ⟶ hom.obj (Opposite.op L, M)) :
    homEquiv K L M' (a ≫ hom.map (𝟙 (Opposite.op L), g)) =
      homEquiv K L M a ≫ g

namespace DerivedHomAdjunction

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (d : DerivedHomAdjunction R)

/-- The evaluation `RHom(L, M) ⊗ᴸ L ⟶ M`, the transpose of the identity. -/
def evaluation (L M : DerivedCategory (ModuleCat.{v} R)) :
    d.tensor.obj (d.hom.obj (Opposite.op L, M), L) ⟶ M :=
  d.homEquiv _ L M (𝟙 _)

/-- The map `RHom(L, M) ⊗ᴸ K ⟶ RHom(RHom(K, L), M)`, the transpose of two evaluations. -/
def internalCurryMor (K L M : DerivedCategory (ModuleCat.{v} R)) :
    d.tensor.obj (d.hom.obj (Opposite.op L, M), K) ⟶
      d.hom.obj (Opposite.op (d.hom.obj (Opposite.op K, L)), M) :=
  let A := d.hom.obj (Opposite.op L, M)
  let B := d.hom.obj (Opposite.op K, L)
  (d.homEquiv (d.tensor.obj (A, K)) B M).symm
    ((d.tensorAssoc A K B).hom ≫
      d.tensor.map (show (A, d.tensor.obj (K, B)) ⟶ (A, d.tensor.obj (B, K)) from
        (𝟙 A, (d.tensorSwap K B).hom)) ≫
      d.tensor.map (show (A, d.tensor.obj (B, K)) ⟶ (A, L) from
        (𝟙 A, d.evaluation K L)) ≫ d.evaluation L M)

/-- The tensor bifunctor preserves identity pairs. -/
theorem tensor_map_id (A B : DerivedCategory (ModuleCat.{v} R)) :
    d.tensor.map (show (A, B) ⟶ (A, B) from (𝟙 A, 𝟙 B)) = 𝟙 (d.tensor.obj (A, B)) :=
  d.tensor.map_id (A, B)

/-- The tensor bifunctor preserves composition of pairs. -/
@[reassoc] theorem tensor_map_comp {A B C D E F : DerivedCategory (ModuleCat.{v} R)}
    (f : A ⟶ B) (g : C ⟶ D) (h : B ⟶ E) (k : D ⟶ F) :
    d.tensor.map (show (A, C) ⟶ (B, D) from (f, g)) ≫
      d.tensor.map (show (B, D) ⟶ (E, F) from (h, k)) =
      d.tensor.map (show (A, C) ⟶ (E, F) from (f ≫ h, g ≫ k)) :=
  (d.tensor.map_comp (show (A, C) ⟶ (B, D) from (f, g))
    (show (B, D) ⟶ (E, F) from (h, k))).symm

/-- The internal Hom preserves composition of pairs. -/
@[reassoc] theorem hom_map_comp_hom_map
    {L₁ L₂ L₃ M₁ M₂ M₃ : DerivedCategory (ModuleCat.{v} R)} (a₁ : L₂ ⟶ L₁) (b₁ : M₁ ⟶ M₂)
    (a₂ : L₃ ⟶ L₂) (b₂ : M₂ ⟶ M₃) :
    d.hom.map (show (Opposite.op L₁, M₁) ⟶ (Opposite.op L₂, M₂) from (a₁.op, b₁)) ≫
        d.hom.map (show (Opposite.op L₂, M₂) ⟶ (Opposite.op L₃, M₃) from (a₂.op, b₂)) =
      d.hom.map (show (Opposite.op L₁, M₁) ⟶ (Opposite.op L₃, M₃) from
        ((a₂ ≫ a₁).op, b₁ ≫ b₂)) :=
  (d.hom.map_comp (show (Opposite.op L₁, M₁) ⟶ (Opposite.op L₂, M₂) from (a₁.op, b₁))
    (show (Opposite.op L₂, M₂) ⟶ (Opposite.op L₃, M₃) from (a₂.op, b₂))).symm

/-- Evaluation is dinatural in its source. -/
@[reassoc] theorem evaluation_naturality_left {L L' M : DerivedCategory (ModuleCat.{v} R)}
    (f : L' ⟶ L) :
    d.tensor.map (d.hom.map (f.op, 𝟙 M), 𝟙 L') ≫ d.evaluation L' M =
      d.tensor.map (show (d.hom.obj (Opposite.op L, M), L') ⟶
        (d.hom.obj (Opposite.op L, M), L) from
        (𝟙 (d.hom.obj (Opposite.op L, M)), f)) ≫ d.evaluation L M := by
  rw [evaluation, ← d.homEquiv_naturality_left, Category.comp_id]
  simpa only [evaluation, Category.id_comp] using d.homEquiv_dinaturality f (𝟙 _)

/-- Evaluation is natural in its target. -/
@[reassoc] theorem evaluation_naturality_right {L M M' : DerivedCategory (ModuleCat.{v} R)}
    (f : M ⟶ M') :
    d.tensor.map (d.hom.map (𝟙 (Opposite.op L), f), 𝟙 L) ≫ d.evaluation L M' =
      d.evaluation L M ≫ f := by
  rw [evaluation, ← d.homEquiv_naturality_left, Category.comp_id]
  simpa only [evaluation, Category.id_comp] using d.homEquiv_naturality_right f (𝟙 _)

attribute [reassoc] tensorAssoc_naturality tensorSwap_naturality

/-- `internalCurryMor` is natural in `K`. -/
theorem internalCurryMor_naturality_left {K K' L M : DerivedCategory (ModuleCat.{v} R)}
    (f : K ⟶ K') :
    d.tensor.map (𝟙 (d.hom.obj (Opposite.op L, M)), f) ≫ d.internalCurryMor K' L M =
      d.internalCurryMor K L M ≫ d.hom.map ((d.hom.map (f.op, 𝟙 L)).op, 𝟙 M) := by
  apply (d.homEquiv _ _ M).injective
  rw [d.homEquiv_naturality_left, d.homEquiv_dinaturality]
  simp only [internalCurryMor, AddEquiv.apply_symm_apply]
  rw [d.tensorAssoc_naturality_assoc]
  have h := d.tensorAssoc_naturality (𝟙 (d.hom.obj (Opposite.op L, M))) (𝟙 K)
    (d.hom.map (show (Opposite.op K', L) ⟶ (Opposite.op K, L) from (f.op, 𝟙 L)))
  rw [d.tensor_map_id] at h
  rw [reassoc_of% h]
  simp only [← Category.assoc, d.tensor_map_comp, Category.comp_id]
  congr 2
  simp only [Category.assoc]
  rw [d.tensorSwap_naturality_assoc, d.tensorSwap_naturality_assoc,
    d.evaluation_naturality_left]

/-- `internalCurryMor` is natural in `M`. -/
theorem internalCurryMor_naturality_right {K L M M' : DerivedCategory (ModuleCat.{v} R)}
    (f : M ⟶ M') :
    d.tensor.map (d.hom.map (𝟙 (Opposite.op L), f), 𝟙 K) ≫ d.internalCurryMor K L M' =
      d.internalCurryMor K L M ≫
        d.hom.map (𝟙 (Opposite.op (d.hom.obj (Opposite.op K, L))), f) := by
  apply (d.homEquiv _ _ M').injective
  rw [d.homEquiv_naturality_left, d.homEquiv_naturality_right]
  simp only [internalCurryMor, AddEquiv.apply_symm_apply]
  rw [d.tensorAssoc_naturality_assoc, d.tensor_map_id]
  simp only [Category.assoc]
  rw [← d.evaluation_naturality_right]
  simp only [← Category.assoc, d.tensor_map_comp, Category.id_comp, Category.comp_id]

/-- `internalCurryMor` is natural in `L`. -/
theorem internalCurryMor_naturality_middle {K L L' M : DerivedCategory (ModuleCat.{v} R)}
    (f : L ⟶ L') :
    d.tensor.map (d.hom.map (f.op, 𝟙 M), 𝟙 K) ≫ d.internalCurryMor K L M =
      d.internalCurryMor K L' M ≫ d.hom.map ((d.hom.map (𝟙 (Opposite.op K), f)).op, 𝟙 M) := by
  apply (d.homEquiv _ _ M).injective
  rw [d.homEquiv_naturality_left, d.homEquiv_dinaturality]
  simp only [internalCurryMor, AddEquiv.apply_symm_apply]
  rw [d.tensorAssoc_naturality_assoc, d.tensor_map_id]
  have h := d.tensorAssoc_naturality (𝟙 (d.hom.obj (Opposite.op L', M))) (𝟙 K)
    (d.hom.map (show (Opposite.op K, L) ⟶ (Opposite.op K, L') from
      (𝟙 (Opposite.op K), f)))
  rw [d.tensor_map_id] at h
  rw [reassoc_of% h]
  simp only [← Category.assoc, d.tensor_map_comp, Category.id_comp, Category.comp_id]
  simp only [Category.assoc]
  rw [cancel_epi]
  rw [d.tensorSwap_naturality_assoc, d.evaluation_naturality_right]
  let A := d.hom.obj (Opposite.op L', M)
  let B := d.hom.obj (Opposite.op K, L)
  simpa only [← Category.assoc, d.tensor_map_comp, Category.id_comp, Category.comp_id] using
    congrArg (fun q : d.tensor.obj (A, L) ⟶ M ↦
      d.tensor.map (show (A, d.tensor.obj (K, B)) ⟶ (A, L) from
        (𝟙 A, (d.tensorSwap K B).hom ≫ d.evaluation K L)) ≫ q)
      (d.evaluation_naturality_left (M := M) f)

/-- The Hom equivalence is natural in all three variables. -/
theorem homEquiv_comp_hom_map {K K' L L' M M' : DerivedCategory (ModuleCat.{v} R)}
    (f : K' ⟶ K) (p : L' ⟶ L) (q : M ⟶ M') (a : K ⟶ d.hom.obj (Opposite.op L, M)) :
    d.homEquiv K' L' M' (f ≫ a ≫ d.hom.map
        (show (Opposite.op L, M) ⟶ (Opposite.op L', M') from (p.op, q))) =
      d.tensor.map (show (K', L') ⟶ (K, L) from (f, p)) ≫ d.homEquiv K L M a ≫ q := by
  have h := d.hom_map_comp_hom_map p (𝟙 M) (𝟙 L') q
  rw [Category.id_comp, Category.id_comp] at h
  rw [← h, ← Category.assoc a, d.homEquiv_naturality_left]
  refine (congrArg (_ ≫ ·) (d.homEquiv_naturality_right q _)).trans ?_
  rw [d.homEquiv_dinaturality, Category.assoc, d.tensor_map_comp_assoc, Category.comp_id,
    Category.id_comp]

/-- `homEquiv_comp_hom_map` for the inverse equivalence. -/
theorem comp_homEquiv_symm_comp_hom_map
    {X X' L L' M M' : DerivedCategory (ModuleCat.{v} R)} (p : X ⟶ X') (l : L ⟶ L')
    (r : M' ⟶ M) (c : d.tensor.obj (X', L') ⟶ M') :
    p ≫ (d.homEquiv X' L' M').symm c ≫
          d.hom.map (show (Opposite.op L', M') ⟶ (Opposite.op L, M) from (l.op, r)) =
      (d.homEquiv X L M).symm
        (d.tensor.map (show (X, L) ⟶ (X', L') from (p, l)) ≫ c ≫ r) := by
  rw [AddEquiv.eq_symm_apply, homEquiv_comp_hom_map, AddEquiv.apply_symm_apply]

/-- `comp_homEquiv_symm_comp_hom_map` as an equation of maps out of a tensor product. -/
theorem comp_homEquiv_symm_comp_hom_map_eq_iff
    {X X' L L' M M' : DerivedCategory (ModuleCat.{v} R)} (p : X ⟶ X') (l : L ⟶ L')
    (r : M' ⟶ M) (c : d.tensor.obj (X', L') ⟶ M') (g : d.tensor.obj (X, L) ⟶ M) :
    p ≫ (d.homEquiv X' L' M').symm c ≫
            d.hom.map (show (Opposite.op L', M') ⟶ (Opposite.op L, M) from (l.op, r)) =
          (d.homEquiv X L M).symm g ↔
      d.tensor.map (show (X, L) ⟶ (X', L') from (p, l)) ≫ c ≫ r = g := by
  rw [d.comp_homEquiv_symm_comp_hom_map, (d.homEquiv X L M).symm.injective.eq_iff]

/-- `comp_homEquiv_symm_comp_hom_map` for three maps of the internal Hom between maps of the first
variable. -/
theorem comp_homEquiv_symm_comp_nested_hom_map
    {X₁ X₂ X₃ X₄ P L₁ L₂ M₁ M₂ M₃ M₄ : DerivedCategory (ModuleCat.{v} R)}
    (A : X₁ ⟶ X₂) (B : X₂ ⟶ X₃) (C : X₃ ⟶ X₄) (D : X₄ ⟶ P)
    (c : d.tensor.obj (P, L₁) ⟶ M₁) (b₁ : M₁ ⟶ M₂) (lam : L₂ ⟶ L₁) (b₂ : M₂ ⟶ M₃)
    (b₃ : M₃ ⟶ M₄)
    (θ₁ : d.hom.obj (Opposite.op L₁, M₁) ⟶ d.hom.obj (Opposite.op L₁, M₂))
    (θ₂ : d.hom.obj (Opposite.op L₁, M₂) ⟶ d.hom.obj (Opposite.op L₂, M₃))
    (θ₃ : d.hom.obj (Opposite.op L₂, M₃) ⟶ d.hom.obj (Opposite.op L₂, M₄))
    (h₁ : θ₁ = d.hom.map (show (Opposite.op L₁, M₁) ⟶ (Opposite.op L₁, M₂) from
      ((𝟙 L₁).op, b₁)))
    (h₂ : θ₂ = d.hom.map (show (Opposite.op L₁, M₂) ⟶ (Opposite.op L₂, M₃) from (lam.op, b₂)))
    (h₃ : θ₃ = d.hom.map (show (Opposite.op L₂, M₃) ⟶ (Opposite.op L₂, M₄) from
      ((𝟙 L₂).op, b₃))) :
    A ≫ ((B ≫ (C ≫ D ≫ (d.homEquiv P L₁ M₁).symm c ≫ θ₁) ≫ θ₂) ≫ θ₃) =
      (A ≫ B ≫ C ≫ D) ≫ (d.homEquiv P L₁ M₁).symm c ≫
        d.hom.map (show (Opposite.op L₁, M₁) ⟶ (Opposite.op L₂, M₄) from
          (lam.op, b₁ ≫ b₂ ≫ b₃)) := by
  subst h₁ h₂ h₃
  simp only [Category.assoc, d.hom_map_comp_hom_map, Category.comp_id, Category.id_comp]

/-- The inverse equivalence is natural in the last two variables. -/
theorem homEquiv_symm_comp_hom_map
    {X L L' M M' : DerivedCategory (ModuleCat.{v} R)} (l : L ⟶ L') (r : M' ⟶ M)
    (c : d.tensor.obj (X, L') ⟶ M') :
    (d.homEquiv X L' M').symm c ≫
        d.hom.map (show (Opposite.op L', M') ⟶ (Opposite.op L, M) from (l.op, r)) =
      (d.homEquiv X L M).symm
        (d.tensor.map (show (X, L) ⟶ (X, L') from (𝟙 X, l)) ≫ c ≫ r) := by
  rw [← comp_homEquiv_symm_comp_hom_map, Category.id_comp]

/-- The inverse equivalence is natural in the target. -/
theorem homEquiv_symm_naturality_right
    {K L M M' : DerivedCategory (ModuleCat.{v} R)} (g : M ⟶ M') (b : d.tensor.obj (K, L) ⟶ M) :
    (d.homEquiv K L M').symm (b ≫ g) =
      (d.homEquiv K L M).symm b ≫ d.hom.map (𝟙 (Opposite.op L), g) := by
  rw [AddEquiv.symm_apply_eq, d.homEquiv_naturality_right, AddEquiv.apply_symm_apply]

/-- A transpose after two maps of the first variable is the transpose of the composite. -/
theorem tensor_map_id_comp_homEquiv_eq_iff
    {X X' X'' L M : DerivedCategory (ModuleCat.{v} R)} (u : X ⟶ X') (v : X' ⟶ X'')
    (a : X'' ⟶ d.hom.obj (Opposite.op L, M)) (g : d.tensor.obj (X, L) ⟶ M) :
    d.tensor.map ((u, 𝟙 L) : ((X, L) : DerivedCategory (ModuleCat.{v} R) ×
              DerivedCategory (ModuleCat.{v} R)) ⟶ (X', L)) ≫
          (d.tensor.map ((v, 𝟙 L) : ((X', L) : DerivedCategory (ModuleCat.{v} R) ×
                DerivedCategory (ModuleCat.{v} R)) ⟶ (X'', L)) ≫
            d.homEquiv X'' L M a) =
        g ↔
      u ≫ v ≫ a = (d.homEquiv X L M).symm g := by
  rw [← d.homEquiv_naturality_left, ← d.homEquiv_naturality_left, AddEquiv.eq_symm_apply]

/-- A transpose is the evaluation after `a ⊗ᴸ L`. -/
theorem homEquiv_eq {K L M : DerivedCategory (ModuleCat.{v} R)}
    (a : K ⟶ d.hom.obj (Opposite.op L, M)) :
    d.homEquiv K L M a = d.tensor.map (show (K, L) ⟶ (d.hom.obj (Opposite.op L, M), L) from
      (a, 𝟙 L)) ≫ d.evaluation L M := by
  rw [evaluation, ← d.homEquiv_naturality_left, Category.comp_id]

/-- The transpose of `internalCurryMor`, composed with maps `A ⟶ RHom(L, M)` and
`B ⟶ RHom(K, L)`. -/
theorem homEquiv_internalCurryMor {A B K L M : DerivedCategory (ModuleCat.{v} R)}
    (a : A ⟶ d.hom.obj (Opposite.op L, M)) (b : B ⟶ d.hom.obj (Opposite.op K, L)) :
    d.homEquiv (d.tensor.obj (A, K)) B M
        (d.tensor.map (show (A, K) ⟶ (d.hom.obj (Opposite.op L, M), K) from (a, 𝟙 K)) ≫
          d.internalCurryMor K L M ≫
            d.hom.map (show (Opposite.op (d.hom.obj (Opposite.op K, L)), M) ⟶ (Opposite.op B, M)
              from (b.op, 𝟙 M))) =
      (d.tensorAssoc A K B).hom ≫
        d.tensor.map (show (A, d.tensor.obj (K, B)) ⟶ (A, L) from
          (𝟙 A, (d.tensorSwap K B).hom ≫ d.homEquiv B K L b)) ≫ d.homEquiv A L M a := by
  have h₂ := d.tensorAssoc_naturality a (𝟙 K) b
  have h₃ := d.tensorSwap_naturality (𝟙 K) b
  rw [d.homEquiv_naturality_left, d.homEquiv_dinaturality, internalCurryMor,
    AddEquiv.apply_symm_apply, d.homEquiv_eq b, d.homEquiv_eq a, d.tensor_map_comp_assoc,
    Category.comp_id, Category.id_comp, reassoc_of% h₂]
  simp only [d.tensor_map_comp_assoc, reassoc_of% h₃, Category.comp_id, Category.id_comp]

/-! ### Currying -/

/-- The bijection `Hom(X, RHom(K, RHom(L, M))) ≅ Hom(X, RHom(K ⊗ᴸ L, M))`. -/
def curryEquiv (X K L M : DerivedCategory (ModuleCat.{v} R)) :
    (X ⟶ d.hom.obj (Opposite.op K, d.hom.obj (Opposite.op L, M))) ≃
      (X ⟶ d.hom.obj (Opposite.op (d.tensor.obj (K, L)), M)) :=
  (d.homEquiv X K _).toEquiv.trans <| (d.homEquiv _ L M).toEquiv.trans <|
    ((d.tensorAssoc X K L).homFromEquiv).trans (d.homEquiv X _ M).symm.toEquiv

/-- The transpose of `d.curryEquiv X K L M a` is the inverse of the associativity followed by the
transpose of the transpose of `a`. -/
lemma homEquiv_curryEquiv {X K L M : DerivedCategory (ModuleCat.{v} R)}
    (a : X ⟶ d.hom.obj (Opposite.op K, d.hom.obj (Opposite.op L, M))) :
    d.homEquiv X (d.tensor.obj (K, L)) M (d.curryEquiv X K L M a) =
      (d.tensorAssoc X K L).inv ≫ d.homEquiv _ L M (d.homEquiv X K _ a) := by
  simp [curryEquiv]

/-- `curryEquiv` is natural in `X`. -/
lemma comp_curryEquiv {X X' K L M : DerivedCategory (ModuleCat.{v} R)} (f : X' ⟶ X)
    (a : X ⟶ d.hom.obj (Opposite.op K, d.hom.obj (Opposite.op L, M))) :
    d.curryEquiv X' K L M (f ≫ a) = f ≫ d.curryEquiv X K L M a := by
  apply (d.homEquiv _ _ _).injective
  rw [homEquiv_curryEquiv, d.homEquiv_naturality_left, d.homEquiv_naturality_left,
    d.homEquiv_naturality_left f (d.curryEquiv X K L M a), homEquiv_curryEquiv, Iso.inv_comp_eq,
    ← d.tensor_map_id K L, ← d.tensorAssoc_naturality_assoc, Iso.hom_inv_id_assoc]

/-- The isomorphism `RHom(K, RHom(L, M)) ≅ RHom(K ⊗ᴸ L, M)`.  `homEquiv_comp_curryIso` determines
it. -/
def curryIso (K L M : DerivedCategory (ModuleCat.{v} R)) :
    d.hom.obj (Opposite.op K, d.hom.obj (Opposite.op L, M)) ≅
      d.hom.obj (Opposite.op (d.tensor.obj (K, L)), M) :=
  Yoneda.ext _ _ (d.curryEquiv _ K L M) (d.curryEquiv _ K L M).symm
    (fun a ↦ (d.curryEquiv _ K L M).symm_apply_apply a)
    (fun a ↦ (d.curryEquiv _ K L M).apply_symm_apply a) fun f a ↦ d.comp_curryEquiv f a

/-- `curryIso` corresponds to the identity under `curryEquiv`. -/
private lemma curryIso_hom (K L M : DerivedCategory (ModuleCat.{v} R)) :
    (d.curryIso K L M).hom = d.curryEquiv _ K L M (𝟙 _) := rfl

/-- Composition with `curryIso`, in terms of the transposes. -/
@[simp]
theorem homEquiv_comp_curryIso {X K L M : DerivedCategory (ModuleCat.{v} R)}
    (a : X ⟶ d.hom.obj (Opposite.op K, d.hom.obj (Opposite.op L, M))) :
    d.homEquiv X (d.tensor.obj (K, L)) M (a ≫ (d.curryIso K L M).hom) =
      (d.tensorAssoc X K L).inv ≫ d.homEquiv _ L M (d.homEquiv X K _ a) := by
  rw [← homEquiv_curryEquiv, curryIso_hom, ← comp_curryEquiv, Category.comp_id]

/-- Composition of `X ⟶ RHom(K, H)` and `H ⟶ RHom(L, M)` with `curryIso`, in terms of the
transposes. -/
theorem homEquiv_comp_hom_map_comp_curryIso {X K L M H : DerivedCategory (ModuleCat.{v} R)}
    (a : X ⟶ d.hom.obj (Opposite.op K, H)) (b : H ⟶ d.hom.obj (Opposite.op L, M)) :
    d.homEquiv X (d.tensor.obj (K, L)) M (a ≫ d.hom.map (show (Opposite.op K, H) ⟶
        (Opposite.op K, d.hom.obj (Opposite.op L, M)) from (𝟙 _, b)) ≫ (d.curryIso K L M).hom) =
      (d.tensorAssoc X K L).inv ≫ d.tensor.map (show (d.tensor.obj (X, K), L) ⟶ (H, L) from
        (d.homEquiv X K H a, 𝟙 L)) ≫ d.homEquiv H L M b := by
  rw [← Category.assoc, homEquiv_comp_curryIso, d.homEquiv_naturality_right,
    d.homEquiv_naturality_left]

/-- `curryIso` is natural in all three variables. -/
theorem curryIso_naturality {K K' L L' M M' : DerivedCategory (ModuleCat.{v} R)} (f : K' ⟶ K)
    (g : L' ⟶ L) (h : M ⟶ M') :
    d.hom.map (show (Opposite.op K, d.hom.obj (Opposite.op L, M)) ⟶
        (Opposite.op K', d.hom.obj (Opposite.op L', M')) from (f.op, d.hom.map (g.op, h))) ≫
        (d.curryIso K' L' M').hom =
      (d.curryIso K L M).hom ≫ d.hom.map (show (Opposite.op (d.tensor.obj (K, L)), M) ⟶
        (Opposite.op (d.tensor.obj (K', L')), M') from ((d.tensor.map (f, g)).op, h)) := by
  apply (d.homEquiv _ _ _).injective
  have h₁ := d.homEquiv_comp_hom_map (𝟙 _) f (d.hom.map (show (Opposite.op L, M) ⟶
    (Opposite.op L', M') from (g.op, h)))
    (𝟙 (d.hom.obj (Opposite.op K, d.hom.obj (Opposite.op L, M))))
  have h₂ := d.homEquiv_comp_hom_map (𝟙 _) (d.tensor.map (show (K', L') ⟶ (K, L) from (f, g))) h
    (d.curryIso K L M).hom
  have h₃ := d.homEquiv_comp_curryIso (𝟙 (d.hom.obj (Opposite.op K, d.hom.obj (Opposite.op L, M))))
  rw [Category.id_comp] at h₁ h₂ h₃
  rw [homEquiv_comp_curryIso, h₂, h₃, ← Category.id_comp (d.hom.map _), h₁,
    d.homEquiv_comp_hom_map, Iso.inv_comp_eq, Category.assoc, ← d.tensorAssoc_naturality_assoc,
    Iso.hom_inv_id_assoc]

end DerivedHomAdjunction

end DCAG.DerivedHom

end
