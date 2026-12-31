/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentCongrNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullbackCongr
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor

/-!
# The powers of an isomorphism of invertible sheaves

An isomorphism `e : L ≅ L'` of invertible sheaves on a scheme gives isomorphisms
`e^{⊗n} : L^{⊗n} ≅ L'^{⊗n}` for all `n ∈ ℤ`. They are compatible with composition and with inverse
images. The proofs are by induction on `n` in both directions from `0`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr.pullbackCongrIso`: the inverse image of
  `e`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.compCongrIso`: the isomorphism `(a ∘ k)^*L ≅ k^*L'`
  given by `a^*L ≅ L'`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr.congrIso_trans_hom`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr.congrIso_refl_hom`: the powers of a
  composite and of the identity.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr.congrIso_laurentPullback`: the powers
  of an inverse image.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.laurentPullbackCongrIso_comp`: the isomorphisms
  `g^*(L^{⊗i}) ≅ L'^{⊗i}` for a composite of morphisms.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NV](https://stacks.math.columbia.edu/tag/01NV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

/-! ### Composition -/

/-- Induction on `ℤ` in both directions from `0`. -/
private theorem int_induction_two_sided {p : ℤ → Prop} (h0 : p 0) (hsucc : ∀ n, p n → p (n + 1))
    (hpred : ∀ n, p (n + 1) → p n) (n : ℤ) : p n := by
  induction n using Int.induction_on with
  | zero => exact h0
  | succ i ih => exact hsucc i ih
  | pred i ih => exact hpred _ (by rwa [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring])

/-- The tensor product with an invertible sheaf is faithful. -/
private theorem eq_of_whiskerRight_eq {T : Scheme.{u}}
    {X Y P : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) P]
    {f g : X ⟶ Y} (h : f ▷ P = g ▷ P) : f = g := by
  refine ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
    Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
      (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj P).map_injective ?_
  exact (bridge_tensorRight T.toRingedSpace.presheaf (isSheafStruct T) f P).trans
    (h.trans (bridge_tensorRight T.toRingedSpace.presheaf (isSheafStruct T) g P).symm)

section Trans

variable {T : Scheme.{u}}
  {M N P : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) N]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) P]
  (e₁ : M ≅ N) (e₂ : N ≅ P)

/-- The statement that the `n`-th power of the composite of `e₁` and `e₂` is the composite of their
`n`-th powers. -/
abbrev TransCompat (n : ℤ) : Prop :=
  (congrIso e₁ n).hom ≫ (congrIso e₂ n).hom = (congrIso (e₁ ≪≫ e₂) n).hom

/-- The compatibility with composition holds in degree `0`. -/
theorem transCompat_zero : TransCompat e₁ e₂ 0 :=
  have h₁ : (congrIso e₁ 0).hom = CategoryStruct.id ((laurent M).piece 0) :=
    congrArg Iso.hom (congrIso_zero e₁)
  have h₂ : (congrIso e₂ 0).hom = CategoryStruct.id ((laurent N).piece 0) :=
    congrArg Iso.hom (congrIso_zero e₂)
  have h₃ : (congrIso (e₁ ≪≫ e₂) 0).hom = CategoryStruct.id ((laurent M).piece 0) :=
    congrArg Iso.hom (congrIso_zero (e₁ ≪≫ e₂))
  (congrArg (fun z ↦ z ≫ (congrIso e₂ 0).hom) h₁).trans
    ((Category.id_comp ((congrIso e₂ 0).hom)).trans (h₂.trans h₃.symm))

/-- The composite of the powers of degree `n + 1` in terms of those of degree `n`. -/
theorem transCompat_lhs (n : ℤ) :
    (succIso M n).hom ≫ ((congrIso e₁ (n + 1)).hom ≫ (congrIso e₂ (n + 1)).hom) =
      ((laurent M).piece n ◁ (e₁.hom ≫ e₂.hom)) ≫
        (((congrIso e₁ n).hom ≫ (congrIso e₂ n).hom) ▷ P) ≫ (succIso P n).hom := by
  rw [← Category.assoc, congrIso_succIso]
  simp only [Category.assoc]
  rw [congrIso_succIso e₂ n, ← whisker_exchange_assoc (congrIso e₁ n).hom e₂.hom]
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
    Category.assoc]

omit [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) N] in
/-- The power of degree `n + 1` of the composite in terms of that of degree `n`. -/
theorem transCompat_rhs (n : ℤ) :
    (succIso M n).hom ≫ (congrIso (e₁ ≪≫ e₂) (n + 1)).hom =
      ((laurent M).piece n ◁ (e₁.hom ≫ e₂.hom)) ≫
        ((congrIso (e₁ ≪≫ e₂) n).hom ▷ P) ≫ (succIso P n).hom :=
  congrIso_succIso (e₁ ≪≫ e₂) n

/-- The compatibility with composition in degree `n` implies that in degree `n + 1`. -/
theorem transCompat_succ {n : ℤ} (h : TransCompat e₁ e₂ n) : TransCompat e₁ e₂ (n + 1) := by
  refine (Iso.cancel_iso_hom_left (succIso M n) _ _).mp ?_
  rw [transCompat_lhs, transCompat_rhs, h]

/-- The compatibility with composition in degree `n + 1` implies that in degree `n`. -/
theorem transCompat_of_succ {n : ℤ} (h : TransCompat e₁ e₂ (n + 1)) : TransCompat e₁ e₂ n := by
  have h2 : (succIso M n).hom ≫ ((congrIso e₁ (n + 1)).hom ≫ (congrIso e₂ (n + 1)).hom) =
      (succIso M n).hom ≫ (congrIso (e₁ ≪≫ e₂) (n + 1)).hom :=
    congrArg (fun z ↦ (succIso M n).hom ≫ z) h
  rw [transCompat_lhs, transCompat_rhs] at h2
  have h3 := (Iso.cancel_iso_hom_left
    (MonoidalCategory.whiskerLeftIso ((laurent M).piece n) (e₁ ≪≫ e₂)) _ _).mp h2
  have h4 := (Iso.cancel_iso_hom_right _ _ (succIso P n)).mp h3
  exact eq_of_whiskerRight_eq h4

/-- The `n`-th power of the composite of two isomorphisms of invertible sheaves is the composite of
their `n`-th powers. -/
theorem congrIso_trans_hom (n : ℤ) :
    (congrIso e₁ n).hom ≫ (congrIso e₂ n).hom = (congrIso (e₁ ≪≫ e₂) n).hom := by
  exact int_induction_two_sided (p := TransCompat e₁ e₂) (transCompat_zero e₁ e₂)
    (fun _ ↦ transCompat_succ e₁ e₂) (fun _ ↦ transCompat_of_succ e₁ e₂) n

end Trans

section Refl

variable {T : Scheme.{u}}
  (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M]

/-- The statement that the `n`-th power of the identity is the identity. -/
abbrev ReflCompat (n : ℤ) : Prop :=
  (congrIso (Iso.refl M) n).hom = CategoryStruct.id ((laurent M).piece n)

/-- The power of degree `0` of the identity is the identity. -/
theorem reflCompat_zero : ReflCompat M 0 :=
  congrArg Iso.hom (congrIso_zero (Iso.refl M))

/-- The power of degree `n + 1` of the identity in terms of that of degree `n`. -/
theorem reflCompat_lhs (n : ℤ) :
    (succIso M n).hom ≫ (congrIso (Iso.refl M) (n + 1)).hom =
      ((congrIso (Iso.refl M) n).hom ▷ M) ≫ (succIso M n).hom := by
  rw [congrIso_succIso, Iso.refl_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The identity in degree `n + 1` in terms of that in degree `n`. -/
theorem reflCompat_rhs (n : ℤ) :
    (succIso M n).hom ≫ CategoryStruct.id ((laurent M).piece (n + 1)) =
      (CategoryStruct.id ((laurent M).piece n) ▷ M) ≫ (succIso M n).hom := by
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]

/-- If the `n`-th power of the identity is the identity, then so is that of degree `n + 1`. -/
theorem reflCompat_succ {n : ℤ} (h : ReflCompat M n) : ReflCompat M (n + 1) := by
  refine (Iso.cancel_iso_hom_left (succIso M n) _ _).mp ?_
  rw [reflCompat_lhs, reflCompat_rhs, h]

/-- If the power of degree `n + 1` of the identity is the identity, then so is that of degree
`n`. -/
theorem reflCompat_of_succ {n : ℤ} (h : ReflCompat M (n + 1)) : ReflCompat M n := by
  have h2 : (succIso M n).hom ≫ (congrIso (Iso.refl M) (n + 1)).hom =
      (succIso M n).hom ≫ CategoryStruct.id ((laurent M).piece (n + 1)) :=
    congrArg (fun z ↦ (succIso M n).hom ≫ z) h
  rw [reflCompat_lhs, reflCompat_rhs] at h2
  have h3 := (Iso.cancel_iso_hom_right _ _ (succIso M n)).mp h2
  exact eq_of_whiskerRight_eq h3

/-- The powers of the identity are the identity. -/
theorem congrIso_refl_hom (n : ℤ) :
    (congrIso (Iso.refl M) n).hom = CategoryStruct.id ((laurent M).piece n) := by
  exact int_induction_two_sided (p := ReflCompat M) (reflCompat_zero M)
    (fun _ ↦ reflCompat_succ M) (fun _ ↦ reflCompat_of_succ M) n

end Refl

/-! ### Inverse images -/

section Naturality

variable {T' T : Scheme.{u}} (k : T' ⟶ T)
  {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']
  (e : L ≅ L')

/-- The inverse image of an isomorphism of invertible sheaves. -/
abbrev pullbackCongrIso : pullbackModule k L ≅ pullbackModule k L' :=
  (pullbackFunctor (ringedSpaceHom k)).mapIso e

omit [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L'] in
/-- The morphism of the inverse image of an isomorphism is the inverse image of its morphism. -/
theorem pullbackCongrIso_hom :
    (pullbackCongrIso k e).hom = (pullbackFunctor (ringedSpaceHom k)).map e.hom :=
  rfl

/-- The statement that the inverse image of the `n`-th power of `e` is the `n`-th power of the
inverse image of `e`, under `k^*(L^{⊗n}) ≅ (k^*L)^{⊗n}`. -/
abbrev NatCompat (n : ℤ) : Prop :=
  (pullbackFunctor (ringedSpaceHom k)).map (congrIso e n).hom ≫ laurentPullback k L' n =
    laurentPullback k L n ≫ (congrIso (pullbackCongrIso k e) n).hom

/-- The compatibility with inverse images holds in degree `0`. -/
theorem natCompat_zero : NatCompat k e 0 :=
  have hz : laurentPullback k L' 0 = laurentPullback k L 0 :=
    (laurentPullback_zero k L').trans (laurentPullback_zero k L).symm
  have hmap : (pullbackFunctor (ringedSpaceHom k)).map (congrIso e 0).hom =
      CategoryStruct.id ((pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece 0)) :=
    CategoryTheory.Functor.map_id _ _
  have hcg : (congrIso (pullbackCongrIso k e) 0).hom =
      CategoryStruct.id ((laurent (pullbackModule k L)).piece 0) :=
    congrArg Iso.hom (congrIso_zero (pullbackCongrIso k e))
  have hl : (pullbackFunctor (ringedSpaceHom k)).map (congrIso e 0).hom ≫
      laurentPullback k L' 0 = laurentPullback k L' 0 :=
    (congrArg (fun z ↦ z ≫ laurentPullback k L' 0) hmap).trans
      (Category.id_comp (laurentPullback k L' 0))
  have hr : laurentPullback k L 0 ≫ (congrIso (pullbackCongrIso k e) 0).hom =
      laurentPullback k L 0 :=
    (congrArg (fun z ↦ laurentPullback k L 0 ≫ z) hcg).trans
      (Category.comp_id (laurentPullback k L 0))
  hl.trans (hz.trans hr.symm)

/-- The inverse image of the power of degree `n + 1` in terms of that of degree `n`. -/
theorem natCompat_lhs (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫
        ((pullbackFunctor (ringedSpaceHom k)).map (congrIso e (n + 1)).hom ≫
          laurentPullback k L' (n + 1)) =
      pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L ≫
        (((pullbackFunctor (ringedSpaceHom k)).map (congrIso e n).hom ≫
            laurentPullback k L' n) ▷ pullbackModule k L) ≫
          ((laurent (pullbackModule k L')).piece n ◁
              (pullbackFunctor (ringedSpaceHom k)).map e.hom) ≫
            (succIso (pullbackModule k L') n).hom := by
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, congrIso_succIso,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [laurentPullback_succIso k L' n,
    reassoc_of% (pullbackTensorComparison_naturality_left (ringedSpaceHom k)
      (B := L') (congrIso e n).hom),
    reassoc_of% (pullbackTensorComparison_naturality_right (ringedSpaceHom k)
      (A := (laurent L).piece n) e.hom)]
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
  rw [whisker_exchange_assoc ((pullbackFunctor (ringedSpaceHom k)).map (congrIso e n).hom)
      ((pullbackFunctor (ringedSpaceHom k)).map e.hom),
    whisker_exchange_assoc (laurentPullback k L' n)
      ((pullbackFunctor (ringedSpaceHom k)).map e.hom)]

/-- The power of degree `n + 1` of the inverse image in terms of that of degree `n`. -/
theorem natCompat_rhs (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫
        (laurentPullback k L (n + 1) ≫ (congrIso (pullbackCongrIso k e) (n + 1)).hom) =
      pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L ≫
        ((laurentPullback k L n ≫ (congrIso (pullbackCongrIso k e) n).hom) ▷
            pullbackModule k L) ≫
          ((laurent (pullbackModule k L')).piece n ◁
              (pullbackFunctor (ringedSpaceHom k)).map e.hom) ≫
            (succIso (pullbackModule k L') n).hom := by
  rw [← Category.assoc, laurentPullback_succIso k L n]
  simp only [Category.assoc]
  rw [congrIso_succIso (pullbackCongrIso k e) n, pullbackCongrIso_hom]
  simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
  rw [whisker_exchange_assoc (congrIso (pullbackCongrIso k e) n).hom
    ((pullbackFunctor (ringedSpaceHom k)).map e.hom)]

/-- The compatibility with inverse images in degree `n` implies that in degree `n + 1`. -/
theorem natCompat_succ {n : ℤ} (h : NatCompat k e n) : NatCompat k e (n + 1) := by
  refine (Iso.cancel_iso_hom_left
    ((pullbackFunctor (ringedSpaceHom k)).mapIso (succIso L n)) _ _).mp ?_
  change (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ _ =
    (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ _
  rw [natCompat_lhs, natCompat_rhs, h]

/-- The compatibility with inverse images in degree `n + 1` implies that in degree `n`. -/
theorem natCompat_of_succ {n : ℤ} (h : NatCompat k e (n + 1)) : NatCompat k e n := by
  have h2 : (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫
        ((pullbackFunctor (ringedSpaceHom k)).map (congrIso e (n + 1)).hom ≫
          laurentPullback k L' (n + 1)) =
      (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫
        (laurentPullback k L (n + 1) ≫ (congrIso (pullbackCongrIso k e) (n + 1)).hom) :=
    congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ z) h
  rw [natCompat_lhs, natCompat_rhs] at h2
  have h3 := (Iso.cancel_iso_hom_left (asIso (pullbackTensorComparison (ringedSpaceHom k)
    ((laurent L).piece n) L)) _ _).mp h2
  have h4 := (Iso.cancel_iso_hom_right _ _
    (MonoidalCategory.whiskerLeftIso ((laurent (pullbackModule k L')).piece n)
        (pullbackCongrIso k e) ≪≫
      succIso (pullbackModule k L') n)).mp h3
  exact eq_of_whiskerRight_eq h4

/-- The inverse image of the `n`-th power of an isomorphism `e` of invertible sheaves is the `n`-th
power of the inverse image of `e`, under `k^*(L^{⊗n}) ≅ (k^*L)^{⊗n}`. -/
theorem congrIso_laurentPullback (n : ℤ) : NatCompat k e n := by
  exact int_induction_two_sided (p := NatCompat k e) (natCompat_zero k e)
    (fun _ ↦ natCompat_succ k e) (fun _ ↦ natCompat_of_succ k e) n

end Naturality

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentComposition

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

/-- Let `a^*L ≅ L'`, `k^*L' ≅ L''` and `(a ∘ k)^*L ≅ L''` be compatible isomorphisms. The
isomorphism `(a ∘ k)^*(L^{⊗i}) ≅ L''^{⊗i}` is the composite of the inverse image of
`a^*(L^{⊗i}) ≅ L'^{⊗i}` with `k^*(L'^{⊗i}) ≅ L''^{⊗i}`. -/
theorem laurentPullbackCongrIso_comp {W V T : Scheme.{u}} (a : V ⟶ T) (k : W ⟶ V)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L' : SheafOfModules.{u} (structureRingSheaf V.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible V.toRingedSpace.presheaf (isSheafStruct V) L']
    {L'' : SheafOfModules.{u} (structureRingSheaf W.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible W.toRingedSpace.presheaf (isSheafStruct W) L'']
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L')
    (c : (pullbackFunctor (ringedSpaceHom k)).obj L' ≅ L'')
    (e'' : (pullbackFunctor (ringedSpaceHom (k ≫ a))).obj L ≅ L'')
    (he : (compCmp k a L).hom ≫ e''.hom =
      (pullbackFunctor (ringedSpaceHom k)).map e.hom ≫ c.hom)
    (i : ℤ) :
    (compCmp k a ((laurent L).piece i)).hom ≫
        (laurentPullbackCongrIso (k ≫ a) L e'' i).hom =
      (pullbackFunctor (ringedSpaceHom k)).map (laurentPullbackCongrIso a L e i).hom ≫
        (laurentPullbackCongrIso k L' c i).hom := by
  have hiso : compCmp k a L ≪≫ e'' = pullbackCongrIso k e ≪≫ c := Iso.ext he
  have htrans : (congrIso (compCmp k a L) i).hom ≫ (congrIso e'' i).hom =
      (congrIso (pullbackCongrIso k e) i).hom ≫ (congrIso c i).hom :=
    (congrIso_trans_hom (compCmp k a L) e'' i).trans
      ((congrArg (fun z ↦ (congrIso z i).hom) hiso).trans
        (congrIso_trans_hom (pullbackCongrIso k e) c i).symm)
  have hnat := congrIso_laurentPullback k e i
  have hcomp := laurentPullback_comp a k L i
  simp only [laurentPullbackCongrIso_hom, CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% hnat, ← htrans, reassoc_of% hcomp]

/-- The isomorphism `(a ∘ k)^*L ≅ k^*L'` given by an isomorphism `a^*L ≅ L'`. -/
abbrev compCongrIso {W V T : Scheme.{u}} (a : V ⟶ T) (k : W ⟶ V)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L' : SheafOfModules.{u} (structureRingSheaf V.toRingedSpace)}
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L') :
    (pullbackFunctor (ringedSpaceHom (k ≫ a))).obj L ≅
      (pullbackFunctor (ringedSpaceHom k)).obj L' :=
  (compCmp k a L).symm ≪≫ (pullbackFunctor (ringedSpaceHom k)).mapIso e

/-- The isomorphism `(a ∘ k)^*(L^{⊗i}) ≅ (k^*L')^{⊗i}` given by `a^*L ≅ L'` is the composite of the
inverse image of `a^*(L^{⊗i}) ≅ L'^{⊗i}` with `k^*(L'^{⊗i}) ≅ (k^*L')^{⊗i}`. -/
theorem laurentPullbackCongrIso_pullback {W V T : Scheme.{u}} (a : V ⟶ T) (k : W ⟶ V)
    (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
    {L' : SheafOfModules.{u} (structureRingSheaf V.toRingedSpace)}
    [DCAG.SheafOfModules.IsInvertible V.toRingedSpace.presheaf (isSheafStruct V) L']
    (e : (pullbackFunctor (ringedSpaceHom a)).obj L ≅ L') (i : ℤ) :
    (compCmp k a ((laurent L).piece i)).hom ≫
        (laurentPullbackCongrIso (k ≫ a) L (compCongrIso a k L e) i).hom =
      (pullbackFunctor (ringedSpaceHom k)).map (laurentPullbackCongrIso a L e i).hom ≫
        laurentPullback k L' i := by
  have hrefl : (laurentPullbackCongrIso k L' (Iso.refl
      ((pullbackFunctor (ringedSpaceHom k)).obj L')) i).hom = laurentPullback k L' i :=
    (congrArg (fun z ↦ laurentPullback k L' i ≫ z)
        (congrIso_refl_hom ((pullbackFunctor (ringedSpaceHom k)).obj L') i)).trans
      (Category.comp_id _)
  have he : (compCmp k a L).hom ≫ (compCongrIso a k L e).hom =
      (pullbackFunctor (ringedSpaceHom k)).map e.hom ≫
        (Iso.refl ((pullbackFunctor (ringedSpaceHom k)).obj L')).hom :=
    (Iso.hom_inv_id_assoc (compCmp k a L) _).trans (Category.comp_id _).symm
  exact (laurentPullbackCongrIso_comp a k L e
    (Iso.refl ((pullbackFunctor (ringedSpaceHom k)).obj L')) (compCongrIso a k L e) he i).trans
    (congrArg (fun z ↦ (pullbackFunctor (ringedSpaceHom k)).map
      (laurentPullbackCongrIso a L e i).hom ≫ z) hrefl)

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
