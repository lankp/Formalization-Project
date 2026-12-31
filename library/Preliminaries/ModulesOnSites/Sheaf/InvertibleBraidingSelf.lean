/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleBraidingSelf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Monoidal.IntPower
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced

/-!
# The braiding of an invertible sheaf of modules with itself is trivial

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe v u w

namespace DCAG.SheafOfModules

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules
  monoidalCategory braidedCategory symmetricCategory sheafifyMonoidal sheafifyBraided

attribute [local implicit_reducible] TensorSheafification.structureSheaf
  Tensor.sheafTensor PresheafOfModules.tensorObj
  _root_.SheafOfModules.forget _root_.PresheafOfModules.restrictScalars

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- If `E(t) = 1` and `d` annihilates all `E(x ⊗ y)²`, then `d = 0`. -/
theorem eq_zero_of_tensor_squares
    {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (E : M ⊗[R] N →ₗ[R] R)
    (t : M ⊗[R] N) (ht : E t = 1) (d : R)
    (hd : ∀ x y, d * E (x ⊗ₜ[R] y) ^ 2 = 0) : d = 0 := by
  let I : Ideal R := (LinearMap.mul R R d).ker
  have hmem : ∀ x y, E (x ⊗ₜ[R] y) ∈ I.radical := fun x y ↦
    ⟨2, hd x y⟩
  have ht' : E t ∈ I.radical := by
    clear ht
    induction t using TensorProduct.inductionOn with
    | tmul x y => exact hmem x y
    | add x y hx hy => simpa only [map_add] using I.radical.add_mem hx hy
  have htop : I = ⊤ := Ideal.radical_eq_top.mp (Ideal.eq_top_of_isUnit_mem _
    (by rwa [ht] at ht') isUnit_one)
  have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
  simpa [I] using h1

/-- The exchange of the two factors of `(A ⊗ B) ⊗ (A ⊗ B)`. -/
noncomputable def pairSwap
    (A B : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj) :
    (A ⊗ B) ⊗ (A ⊗ B) ≅ (A ⊗ B) ⊗ (A ⊗ B) :=
  DCAG.IntPower.pairShuffle A B ≪≫ whiskerRightIso (β_ A A) (B ⊗ B) ≪≫
    (DCAG.IntPower.pairShuffle A B).symm

omit [J.WEqualsLocallyBijective AddCommGrpCat] [HasWeakSheafify J AddCommGrpCat] in
/-- `pairSwap` fixes `(a ⊗ b) ⊗ (a ⊗ b)`. -/
theorem pairSwap_diagonal
    (A B : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj)
    (U : Cᵒᵖ) (a : A.obj U) (b : B.obj U) :
    (pairSwap O hO A B).hom.app U ((a ⊗ₜ b) ⊗ₜ (a ⊗ₜ b)) =
      (a ⊗ₜ b) ⊗ₜ (a ⊗ₜ b) := by
  rfl

/-- The multiplication `O ⊗ O ⟶ O`. -/
noncomputable def unitTensorVal :
    (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)).val ⊗
        (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)).val ⟶
      (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)).val :=
  (λ_ _).hom

/-- The multiplication `O ⊗ O ⟶ O` is an isomorphism. -/
instance isIso_unitTensorVal : IsIso (unitTensorVal O hO) :=
  inferInstanceAs
    (IsIso (λ_ (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)).val).hom)

/-- The sections of the unit sheaf form a commutative ring. -/
noncomputable local instance unitSectionCommRing (U : Cᵒᵖ) :
    CommRing ((SheafOfModules.unit (TensorSheafification.structureSheaf O hO)).val.obj U) :=
  inferInstanceAs (CommRing (O.obj U))

/-- The sections of `O` form a commutative ring. -/
local instance structureSectionCommRing (U : Cᵒᵖ) :
    CommRing ((TensorSheafification.structureSheaf O hO).obj.obj U) :=
  inferInstanceAs (CommRing (O.obj U))

/-- If a linear endomorphism `d` of a commutative ring fixes `a²`, then `(d(1) - 1) a² = 0`. -/
private lemma sub_one_mul_sq_eq_zero {A : Type*} [CommRing A] (d : A →ₗ[A] A) {a : A}
    (h : d (a ^ 2) = a ^ 2) : (d 1 - 1) * a ^ 2 = 0 := by
  have hs := d.map_smul (a ^ 2) 1
  rw [smul_eq_mul, mul_one, h, smul_eq_mul] at hs
  rw [sub_mul, one_mul, mul_comm, ← hs, sub_self]

/-- A linear endomorphism of a commutative ring that fixes `1` is the identity. -/
private lemma linearMap_apply_eq_self {A : Type*} [CommRing A] (d : A →ₗ[A] A) (h : d 1 = 1)
    (x : A) : d x = x := by
  have hs := d.map_smul x 1
  rwa [smul_eq_mul, mul_one, h, smul_eq_mul, mul_one] at hs

omit [J.WEqualsLocallyBijective AddCommGrpCat] [HasWeakSheafify J AddCommGrpCat] in
/-- An endomorphism of `O` that fixes all `E(a ⊗ b)²`, for a locally surjective `E : A ⊗ B ⟶ O`, is
the identity. -/
theorem tensor_unit_end_eq_id_of_squares
    (A B : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj)
    (E : A ⊗ B ⟶ (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)).val)
    [PresheafOfModules.IsLocallySurjective J E]
    (d : SheafOfModules.unit (TensorSheafification.structureSheaf O hO) ⟶
      SheafOfModules.unit (TensorSheafification.structureSheaf O hO))
    (hd : ∀ (U : Cᵒᵖ) (a : A.obj U) (b : B.obj U),
      d.val.app U (E.app U (a ⊗ₜ b) ^ 2) = E.app U (a ⊗ₜ b) ^ 2) : d = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  ext U : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let dU : O.obj U →ₗ[O.obj U] O.obj U := (d.val.app U).hom
  refine linearMap_apply_eq_self dU ?_ x
  apply (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)).isSheaf.isSeparated _ _
    (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map E) (1 : O.obj U))
  rintro V f ⟨t, ht⟩
  change (O.map f.op) (d.val.app U (1 : O.obj U)) = (O.map f.op) 1
  have hn := PresheafOfModules.naturality_apply d.val f.op (1 : O.obj U) |>.symm
  change (O.map f.op) (d.val.app U (1 : O.obj U)) =
    d.val.app (Opposite.op V) ((O.map f.op) 1) at hn
  rw [hn, map_one]
  apply sub_eq_zero.mp
  apply eq_zero_of_tensor_squares (R := O.obj (Opposite.op V)) (E.app (Opposite.op V)).hom t
    (by change (E.app _).hom t = (O.map f.op).hom 1 at ht; rw [map_one] at ht; exact ht)
  intro a b
  let dl : O.obj (Opposite.op V) →ₗ[O.obj (Opposite.op V)] O.obj (Opposite.op V) :=
    (d.val.app (Opposite.op V)).hom
  exact sub_one_mul_sq_eq_zero dl (hd (Opposite.op V) a b)

/-- A morphism that becomes an isomorphism after sheafification is locally surjective. -/
private theorem isLocallySurjective_of_isIso_sheafifyFunctor_map
    {M N : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj} (E : M ⟶ N)
    [IsIso ((sheafifyFunctor O hO).map E)] :
    PresheafOfModules.IsLocallySurjective J E := by
  have hW : J.W ((PresheafOfModules.toPresheaf _).map E) := by
    change (J.W.inverseImage (PresheafOfModules.toPresheaf _)) E
    rw [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
      (𝟙 (TensorSheafification.structureSheaf O hO).obj)]
    exact inferInstanceAs (IsIso ((sheafifyFunctor O hO).map E))
  exact hW.isLocallySurjective

/-- If `E : M ⟶ O` becomes an isomorphism after sheafification, then so does `E ⊗ E`, followed by
the multiplication of `O`. -/
private theorem isIso_sheafifyFunctor_map_tensorHom_unitTensorVal
    {M : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj}
    (E : M ⟶ (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)).val)
    [IsIso ((sheafifyFunctor O hO).map E)] :
    IsIso ((sheafifyFunctor O hO).map ((E ⊗ₘ E) ≫ unitTensorVal O hO)) := by
  rw [Functor.map_comp, Functor.Monoidal.map_tensor]
  have hu : IsIso ((sheafifyFunctor O hO).map (unitTensorVal O hO)) :=
    inferInstanceAs (IsIso ((TensorSheafification.sheafify O hO).map (unitTensorVal O hO)))
  infer_instance

/-- If `A ⊗ B` is locally `O`, then the exchange of the two factors of `(A ⊗ B) ⊗ (A ⊗ B)` is the
identity after sheafification. -/
private theorem sheafifyFunctor_map_pairSwap_hom
    (A B : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj)
    (E : A ⊗ B ⟶ (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)).val)
    [IsIso ((sheafifyFunctor O hO).map E)] :
    (sheafifyFunctor O hO).map (pairSwap O hO A B).hom = 𝟙 _ := by
  let F := sheafifyFunctor O hO
  let I := SheafOfModules.unit (TensorSheafification.structureSheaf O hO)
  have := isLocallySurjective_of_isIso_sheafifyFunctor_map O hO E
  let r : (A ⊗ B) ⊗ (A ⊗ B) ⟶ I.val := (E ⊗ₘ E) ≫ unitTensorVal O hO
  have : IsIso (F.map r) := isIso_sheafifyFunctor_map_tensorHom_unitTensorVal O hO E
  let b : F.obj ((A ⊗ B) ⊗ (A ⊗ B)) ≅ I :=
    asIso (F.map r) ≪≫ sheafifyValIso O hO I
  let s := pairSwap O hO A B
  let d : I ⟶ I := b.inv ≫ F.map s.hom ≫ b.hom
  let η₂ : (A ⊗ B) ⊗ (A ⊗ B) ⟶ (F.obj ((A ⊗ B) ⊗ (A ⊗ B))).val :=
    TensorSheafification.toSheafify O hO ((A ⊗ B) ⊗ (A ⊗ B))
  have hb : η₂ ≫ b.hom.val = r :=
    ((TensorSheafification.sheafifyAdjunction O hO).unit_comp_map_eq_iff b.hom r).mpr rfl
  have hr : r ≫ d.val = s.hom ≫ r := by
    rw [← hb, Category.assoc, ← SheafOfModules.comp_val]
    have hbd : b.hom ≫ d = F.map s.hom ≫ b.hom := by simp [d]
    rw [hbd, SheafOfModules.comp_val, ← Category.assoc]
    have hn : η₂ ≫ (F.map s.hom).val = s.hom ≫ η₂ := toSheafifyVal_naturality O hO s.hom
    rw [hn, Category.assoc]
  have hd : d = 𝟙 I := by
    apply tensor_unit_end_eq_id_of_squares O hO A B E d
    intro U a c
    have h := congrArg (fun f ↦ f.app U ((a ⊗ₜ c) ⊗ₜ (a ⊗ₜ c))) hr
    change d.val.app U (r.app U ((a ⊗ₜ c) ⊗ₜ (a ⊗ₜ c))) =
      r.app U (s.hom.app U ((a ⊗ₜ c) ⊗ₜ (a ⊗ₜ c))) at h
    rw [pairSwap_diagonal] at h
    change d.val.app U (E.app U (a ⊗ₜ c) * E.app U (a ⊗ₜ c) : O.obj U) =
      (E.app U (a ⊗ₜ c) : O.obj U) * E.app U (a ⊗ₜ c) at h
    simpa only [pow_two] using h
  simpa [d] using congrArg (fun f ↦ b.hom ≫ f ≫ b.inv) hd

/-- If `E : A ⊗ B ⟶ O` becomes an isomorphism of sheaves, then the braiding of `A` with itself
becomes the identity. -/
private theorem sheafifyFunctor_map_braiding_self
    (A B : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj)
    (E : A ⊗ B ⟶ (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)).val)
    [IsIso ((sheafifyFunctor O hO).map E)] : (sheafifyFunctor O hO).map (β_ A A).hom = 𝟙 _ := by
  let F := sheafifyFunctor O hO
  let I := SheafOfModules.unit (TensorSheafification.structureSheaf O hO)
  have := isIso_sheafifyFunctor_map_tensorHom_unitTensorVal O hO E
  let b : F.obj ((A ⊗ B) ⊗ (A ⊗ B)) ≅ I :=
    asIso (F.map ((E ⊗ₘ E) ≫ unitTensorVal O hO)) ≪≫ sheafifyValIso O hO I
  have hs : F.map (pairSwap O hO A B).hom = 𝟙 _ := sheafifyFunctor_map_pairSwap_hom O hO A B E
  have hw : F.map ((β_ A A).hom ▷ (B ⊗ B)) = 𝟙 _ := by
    simpa [pairSwap, ← Functor.map_comp] using congrArg (fun f ↦
      F.map (DCAG.IntPower.pairShuffle A B).inv ≫ f ≫
        F.map (DCAG.IntPower.pairShuffle A B).hom) hs
  have hw' : F.map (β_ A A).hom ▷ F.obj (B ⊗ B) = (𝟙 _) ▷ F.obj (B ⊗ B) := by
    apply (cancel_mono (Functor.Monoidal.μIso F (A ⊗ A) (B ⊗ B)).hom).mp
    rw [Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural_left,
      hw, Category.comp_id, id_whiskerRight, Category.id_comp]
  let i : F.obj (B ⊗ B) ⊗ F.obj (A ⊗ A) ≅ 𝟙_ _ :=
    (β_ _ _) ≪≫ Functor.Monoidal.μIso F _ _ ≪≫
      (F.mapIso (DCAG.IntPower.pairShuffle A B)).symm ≪≫ b
  exact DCAG.IntPower.cancel_tensor_right i _ _ hw'

/-- The braiding of an invertible sheaf of modules with itself is the identity. -/
theorem tensorProductBraiding_self
    (L : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L] :
    Invertible.tensorProductBraiding O hO L L = Iso.refl _ := by
  obtain ⟨N, ⟨e⟩⟩ :=
    (isInvertible_iff_exists_tensor_iso_unit L).mp inferInstance
  let F := sheafifyFunctor O hO
  let A := L.val
  let B := N.val
  let I := SheafOfModules.unit (TensorSheafification.structureSheaf O hO)
  let e' : F.obj (A ⊗ B) ≅ I := sheafifyIsoSheafTensor O hO L N ≪≫ e
  let η : A ⊗ B ⟶ (F.obj (A ⊗ B)).val := TensorSheafification.toSheafify O hO (A ⊗ B)
  let E : A ⊗ B ⟶ I.val := η ≫ e'.hom.val
  have : IsIso (F.map E) := by
    have : IsIso (F.map η) :=
      TensorSheafification.isIso_sheafify_map_toSheafify O hO (A ⊗ B)
    have : IsIso e'.hom.val := (SheafOfModules.forget _).map_isIso e'.hom
    dsimp only [E]
    rw [Functor.map_comp]
    infer_instance
  have hβ : F.map (β_ A A).hom = 𝟙 _ := sheafifyFunctor_map_braiding_self O hO A B E
  refine Iso.ext
    ((Iso.cancel_iso_hom_left ((sheafifyIsoSheafification O hO).app (A ⊗ A)) _ _).mp ?_)
  exact ((sheafifyIsoSheafification O hO).hom.naturality (β_ A A).hom).symm.trans
    (by rw [hβ, Category.id_comp]; exact (Category.comp_id _).symm)

end DCAG.SheafOfModules
