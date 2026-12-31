/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/Flat/LimitExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.CommutativeAlgebra.Ideal.SmulTop
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# Exactness of adic completion and of limits of towers of modules

## Main results

* `AdicCompletion.faithfullyFlat_of_le_ringJacobson`: the completion of a Noetherian ring along an
  ideal in the Jacobson radical is faithfully flat.

The other results are on towers of modules: tensor products of towers, Mittag-Leffler towers, towers
of `Tor₁` that are pro-zero, and when the map on limits is injective, surjective or right exact.

## References

* [Stacks Project, Tag 00MC](https://stacks.math.columbia.edu/tag/00MC)
-/

@[expose] public section

universe u v

/-- If `I` is contained in the Jacobson radical of a Noetherian ring `R`, then the `I`-adic
completion of `R` is faithfully flat over `R`. -/
@[stacks 00MC, ega "0 7.3.5" "(a) => (b)", sga "1 IV 3.2" "if direction", sga "1 IV 3.1"
  "flatness, I ⊆ rad", sga "3 VIIB 5.5.2" "partial"]
theorem AdicCompletion.faithfullyFlat_of_le_ringJacobson {R : Type*} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≤ Ring.jacobson R) :
    Module.FaithfullyFlat R (AdicCompletion I R) := by
  rw [Module.faithfullyFlat_iff]
  refine ⟨AdicCompletion.flat_of_isNoetherian I, fun {m} hm ↦ ?_⟩
  refine smul_top_ne_top_of_surjective m
    (f := (AdicCompletion.evalOneₐ I).toLinearMap) (AdicCompletion.evalOneₐ_surjective I) ?_
  rw [ne_eq, smul_top_quotient_eq_top_iff,
    sup_eq_left.mpr (hI.trans (Ring.jacobson_le_of_isMaximal m))]
  exact hm.ne_top

add_to_stacks 00MA "(1), and the injectivity half of (2)" AdicCompletion.map_injective
add_to_stacks 00MA "(2): surjectivity of the completed second map"
  AdicCompletion.map_surjective
add_to_ega "0 7.3.1" "v̂ surjective" AdicCompletion.map_surjective
add_to_stacks 00MA "(2): exactness in the middle of the completed sequence"
  AdicCompletion.map_exact
add_to_sga "3 VIIB 5.5.2" "partial" AdicCompletion.map_exact
add_to_ega "0 7.3.3" "partial" AdicCompletion.map_exact
add_to_ega "0 7.3.1" "Noetherian, finite mods" AdicCompletion.map_exact
add_to_stacks 00MA "(3)" AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian
add_to_ega "0 7.3.3" AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian
add_to_ega "0 7.7.8" "B = Â" AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian

add_to_stacks 00MB "(1)" AdicCompletion.flat_of_isNoetherian
add_to_sga "1 IV 3.1" AdicCompletion.flat_of_isNoetherian
add_to_sga "3 VIIB 5.5.2" "flatness of Â over A" AdicCompletion.flat_of_isNoetherian
add_to_ega "0 7.3.3" AdicCompletion.flat_of_isNoetherian
add_to_ega "IV 7.8.3" "(v)" AdicCompletion.flat_of_isNoetherian
add_to_ega "IV 8.11.4" "partial" AdicCompletion.flat_of_isNoetherian

section FlatLimit

open CategoryTheory CategoryTheory.Limits

/-- Tensor a tower levelwise with a fixed module. -/
private abbrev tensorTower {A : Type u} [CommRing A]
    (Q : ModuleCat.{u} A) (M : ℕᵒᵖ ⥤ ModuleCat.{u} A) :
    ℕᵒᵖ ⥤ ModuleCat.{u} A :=
  M ⋙ (MonoidalCategory.tensoringLeft (ModuleCat.{u} A)).obj Q

/-- Surjective transition maps stay surjective after levelwise tensoring. -/
private theorem tensorTower_successor_surjective
    {A : Type u} [CommRing A] (Q : ModuleCat.{u} A)
    (M : ℕᵒᵖ ⥤ ModuleCat.{u} A)
    (hsurj : ∀ n : ℕ, Function.Surjective
      (M.map (homOfLE (Nat.le_succ n)).op))
    (n : ℕ) : Function.Surjective
      ((tensorTower Q M).map (homOfLE (Nat.le_succ n)).op) := by
  change Function.Surjective
    (LinearMap.lTensor (Q : Type u) (M.map (homOfLE (Nat.le_succ n)).op).hom)
  exact LinearMap.lTensor_surjective _ (hsurj n)

/-- Tensoring with a finite free module is a finite product. -/
private noncomputable def finiteFreeTensorEquiv
    {A : Type u} [CommRing A] (r : ℕ) (N : ModuleCat.{u} A) :
    TensorProduct A (Fin r → A) N ≃ₗ[A] (Fin r → N) :=
  TensorProduct.comm A (Fin r → A) N ≪≫ₗ
    TensorProduct.piScalarRight A A N (Fin r)

/-- The finite free tensor identification commutes with maps in the second factor. -/
private theorem finiteFreeTensorEquiv_natural
    {A : Type u} [CommRing A] (r : ℕ)
    (N P : ModuleCat.{u} A) (f : N ⟶ P)
    (x : TensorProduct A (Fin r → A) N) :
    finiteFreeTensorEquiv r P (LinearMap.lTensor (Fin r → A) f.hom x) =
      fun i ↦ f (finiteFreeTensorEquiv r N x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a n => ext; simp [finiteFreeTensorEquiv, TensorProduct.piScalarRightHom_tmul]
  | add x y hx hy => ext; simp [map_add, hx, hy]

/-- Surjectivity of the successor maps gives surjectivity of every transition map
in a tower of modules. -/
private theorem transition_surjective
    {A : Type u} [CommRing A] (M : ℕᵒᵖ ⥤ ModuleCat.{u} A)
    (hsurj : ∀ n : ℕ, Function.Surjective
      (M.map (homOfLE (Nat.le_succ n)).op))
    {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (M.map (homOfLE h).op) := by
  induction n, h using Nat.le_induction with
  | base =>
      rw [show (homOfLE (le_refl m)).op = 𝟙 (Opposite.op m) from
        Subsingleton.elim _ _, M.map_id]
      exact fun x ↦ ⟨x, rfl⟩
  | @succ n h ih =>
      have heq : ((homOfLE (Nat.le_succ n)).op : Opposite.op (n + 1) ⟶
          Opposite.op n) ≫ (homOfLE h).op =
          (homOfLE (h.trans (Nat.le_succ n))).op := Subsingleton.elim _ _
      rw [← heq, M.map_comp]
      exact ih.comp (hsurj n)

/-- The tower of levelwise lifts of one element of an inverse limit. -/
private noncomputable def fiberTower
    {A : Type u} [CommRing A] {F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (α : F ⟶ G) (g : (limit G : ModuleCat.{u} A)) : ℕᵒᵖ ⥤ Type u where
  obj i := {x : F.obj i // (α.app i) x = (limit.π G i) g}
  map {i j} f := ↾fun x ↦ ⟨(F.map f) x.1, by
    calc
      (α.app j) ((F.map f) x.1) = (G.map f) ((α.app i) x.1) := by
        have h := congrArg (fun k : F.obj i ⟶ G.obj j ↦ k x.1) (α.naturality f)
        exact h
      _ = (G.map f) ((limit.π G i) g) := by rw [x.2]
      _ = (limit.π G j) g := by
        have h := congrArg (fun k : (limit G : ModuleCat.{u} A) ⟶ G.obj j ↦ k g)
          (limit.w G f)
        exact h⟩
  map_id i := by
    ext x
    simp
  map_comp f h := by
    ext x
    simp

/-- The fiber tower is Mittag--Leffler when the homology of a preceding surjective tower is
pro-zero. Only the fibres over the chosen limit point need to be nonempty; the map itself need not
be pointwise surjective. -/
private theorem fiberTower_isMittagLeffler_of_prozero_homology
    {A : Type u} [CommRing A] {H F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (β : H ⟶ F) (α : F ⟶ G) (g₀ : (limit G : ModuleCat.{u} A))
    (hcomp : ∀ i, β.app i ≫ α.app i = 0)
    (hHsurj : ∀ n : ℕ, Function.Surjective
      (H.map (homOfLE (Nat.le_succ n)).op))
    (hne : ∀ i : ℕᵒᵖ, ∃ x : F.obj i, (α.app i) x = (limit.π G i) g₀)
    (hhomzero : ∀ n : ℕ, ∃ (m : ℕ) (h : n ≤ m),
      ∀ x : F.obj (Opposite.op m),
        (α.app (Opposite.op m)) x = 0 →
        ∃ y : H.obj (Opposite.op n),
          (β.app (Opposite.op n)) y = (F.map (homOfLE h).op) x) :
    (fiberTower α g₀).IsMittagLeffler := by
  apply (CategoryTheory.Functor.isMittagLeffler_iff_subset_range_comp _).2
  intro i
  obtain ⟨m, h, hhom⟩ := hhomzero i.unop
  refine ⟨Opposite.op m, (homOfLE h).op, fun k g ↦ ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := hne k
  have hga : (α.app (Opposite.op m)) ((F.map g) a) = (limit.π G (Opposite.op m)) g₀ := by
    rw [NatTrans.naturality_apply, ha]
    exact congr($(limit.w G g) g₀)
  obtain ⟨b, hb⟩ := hhom (x.1 - (F.map g) a) (by rw [map_sub, x.2, hga, sub_self])
  obtain ⟨c, hc⟩ := transition_surjective H hHsurj (h.trans (leOfHom g.unop)) b
  rw [Subsingleton.elim (homOfLE _).op (g ≫ (homOfLE h).op)] at hc
  refine ⟨⟨a + (β.app k) c, ?_⟩, Subtype.ext ?_⟩
  · have hzero : (α.app k) ((β.app k) c) = 0 := by simpa using congr($(hcomp k) c)
    rw [map_add, ha, hzero, add_zero]
  · change (F.map (g ≫ (homOfLE h).op)) (a + (β.app k) c) = (F.map (homOfLE h).op) x.1
    rw [map_add, ← NatTrans.naturality_apply, hc]
    exact (congrArg _ hb).trans (by simp)

/-- A section of the fiber tower over `g` gives a preimage of `g` under the map on limits. -/
private theorem limMap_eq_of_fiberTower_section
    {A : Type u} [CommRing A] {F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (α : F ⟶ G) (g : (limit G : ModuleCat.{u} A)) (σ : (fiberTower α g).sections) :
    ∃ x : (limit F : ModuleCat.{u} A), (limMap α) x = g := by
  let τ : (F ⋙ forget (ModuleCat.{u} A)).sections :=
    ⟨fun i ↦ (σ.val i).val, fun f ↦ congrArg Subtype.val (σ.property f)⟩
  let e := Types.isLimitEquivSections
    (isLimitOfPreserves (forget (ModuleCat.{u} A)) (limit.isLimit F))
  let x : (limit F : ModuleCat.{u} A) := e.symm τ
  refine ⟨x, ?_⟩
  apply Concrete.limit_ext G
  intro i
  have hπ : (limit.π F i) x = τ.val i := by
    have h := Types.isLimitEquivSections_symm_apply
      (isLimitOfPreserves (forget (ModuleCat.{u} A)) (limit.isLimit F)) τ i
    simp only [Functor.mapCone_π_app, limit.cone_π] at h
    exact h
  calc
    (limit.π G i) ((limMap α) x) = (α.app i) ((limit.π F i) x) :=
      congrArg (fun k : (limit F : ModuleCat.{u} A) ⟶ G.obj i ↦ k x) (limMap_π α i)
    _ = (limit.π G i) g := by rw [hπ]; exact (σ.val i).property

/-- Compatible pointwise lifts glue to a lift in the inverse limit when the preceding tower is
surjective and the intervening homology is pro-zero. -/
private theorem limMap_lift_of_prozero_homology
    {A : Type u} [CommRing A] {H F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (β : H ⟶ F) (α : F ⟶ G) (g : (limit G : ModuleCat.{u} A))
    (hcomp : ∀ i, β.app i ≫ α.app i = 0)
    (hHsurj : ∀ n : ℕ, Function.Surjective
      (H.map (homOfLE (Nat.le_succ n)).op))
    (hne : ∀ i : ℕᵒᵖ, ∃ x : F.obj i, (α.app i) x = (limit.π G i) g)
    (hhomzero : ∀ n : ℕ, ∃ (m : ℕ) (h : n ≤ m),
      ∀ x : F.obj (Opposite.op m),
        (α.app (Opposite.op m)) x = 0 →
        ∃ y : H.obj (Opposite.op n),
          (β.app (Opposite.op n)) y = (F.map (homOfLE h).op) x) :
    ∃ x : (limit F : ModuleCat.{u} A), (limMap α) x = g := by
  let E := fiberTower α g
  have hML : E.IsMittagLeffler :=
    fiberTower_isMittagLeffler_of_prozero_homology β α g hcomp hHsurj hne hhomzero
  have hne : ∀ i, Nonempty (E.obj i) := by
    intro i
    obtain ⟨x, hx⟩ := hne i
    exact ⟨⟨x, hx⟩⟩
  obtain ⟨σ⟩ := nonempty_sections_of_isMittagLeffler hML hne
  exact limMap_eq_of_fiberTower_section α g σ

/-- A levelwise surjection induces a surjection on limits if the homology of a surjective preceding
tower eventually vanishes at every fixed level. -/
private theorem limMap_surjective_of_prozero_homology
    {A : Type u} [CommRing A] {H F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (β : H ⟶ F) (α : F ⟶ G)
    (hcomp : ∀ i, β.app i ≫ α.app i = 0)
    (hHsurj : ∀ n : ℕ, Function.Surjective
      (H.map (homOfLE (Nat.le_succ n)).op))
    (hpoint : ∀ n : ℕ, Function.Surjective (α.app (Opposite.op n)))
    (hhomzero : ∀ n : ℕ, ∃ (m : ℕ) (h : n ≤ m),
      ∀ x : F.obj (Opposite.op m),
        (α.app (Opposite.op m)) x = 0 →
        ∃ y : H.obj (Opposite.op n),
          (β.app (Opposite.op n)) y = (F.map (homOfLE h).op) x) :
    Function.Surjective (limMap α) := fun g ↦
  limMap_lift_of_prozero_homology β α g hcomp hHsurj (fun i ↦ hpoint i.unop _) hhomzero

/-- A kernel tower with eventually zero transition maps has no nonzero element in the kernel of the
induced limit map. -/
private theorem limMap_injective_of_prozero_kernel
    {A : Type u} [CommRing A] {F G : ℕᵒᵖ ⥤ ModuleCat.{u} A}
    (α : F ⟶ G)
    (hkerzero : ∀ n : ℕ, ∃ (m : ℕ) (h : n ≤ m),
      ∀ x : F.obj (Opposite.op m),
        (α.app (Opposite.op m)) x = 0 →
        (F.map (homOfLE h).op) x = 0) :
    Function.Injective (limMap α) := by
  intro x y hxy
  apply Concrete.limit_ext F
  intro i
  obtain ⟨m, h, hz⟩ := hkerzero i.unop
  have hw (z : (limit F : ModuleCat.{u} A)) :
      (F.map (homOfLE h).op) ((limit.π F (Opposite.op m)) z) =
        (limit.π F i) z :=
    congrArg (fun k : (limit F : ModuleCat.{u} A) ⟶ F.obj i ↦ k z) (limit.w F (homOfLE h).op)
  have hk : (α.app (Opposite.op m))
      ((limit.π F (Opposite.op m)) x - (limit.π F (Opposite.op m)) y) = 0 := by
    rw [map_sub]
    have hx := congrArg
      (fun z : (limit G : ModuleCat.{u} A) ↦ (limit.π G (Opposite.op m)) z) hxy
    have hπ (z : (limit F : ModuleCat.{u} A)) :
        (α.app (Opposite.op m)) ((limit.π F (Opposite.op m)) z) =
          (limit.π G (Opposite.op m)) ((limMap α) z) :=
      (congrArg (fun k : (limit F : ModuleCat.{u} A) ⟶ G.obj (Opposite.op m) ↦ k z)
        (limMap_π α (Opposite.op m))).symm
    rw [hπ, hπ, hx, sub_self]
  have hd := hz _ hk
  rwa [map_sub, hw, hw, sub_eq_zero] at hd

end FlatLimit
