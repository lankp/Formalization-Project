/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/InverseSystem/Rlim.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedBoundedCohomologicalDimension
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.InverseLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.DoubleResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated

/-!
# The derived inverse limit of inverse systems of abelian groups

## Main definitions

* `Rlim.prefixProductTower`: the inverse system of the products of the first terms of a family of
  abelian groups

## Main results

* `Rlim.lim_hasRightDerivedFunctor_and_computations`: the inverse limit functor on inverse systems
  of abelian groups has a right derived functor on the unbounded derived category, which is computed
  by the complex `A ↦ (∏ A_n → ∏ A_n)`
* `Rlim.firstDerivedLimit_iso_cokernel_of_isRightDerivedFunctor`: the first cohomology of each right
  derived functor of the limit is the cokernel of `1 - shift`
* `Rlim.exists_mono_mittagLeffler`: an inverse system is contained in one with the Mittag-Leffler
  condition

## Implementation notes

An inverse system is a functor `ℕᵒᵖ ⥤ Ab`.  That an object of the derived category is given by a
complex is stated by an isomorphism with the image of the complex.  The vanishing of the first
derived limit is stated for a right derived functor, not for a chosen one.

## References

* [Stacks Project, Tag 07KW](https://stacks.math.columbia.edu/tag/07KW)
-/

@[expose] public noncomputable section

open CategoryTheory Limits DerivedCategory Opposite

namespace Rlim

universe u

/-- The standard derived category of abelian groups. -/
local instance instHasDerivedCategoryAb : HasDerivedCategory Ab.{u} :=
  HasDerivedCategory.standard _

/-- The standard derived category of inverse systems of abelian groups. -/
local instance instHasDerivedCategoryInvSystemAb : HasDerivedCategory InvSystemAb.{u} :=
  HasDerivedCategory.standard _

local instance instAdditiveLim : (lim : InvSystemAb.{u} ⥤ Ab.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-! ### The complex `∏ A_n → ∏ A_n` -/

/-- The complex `∏ A_n → ∏ A_n` in degrees `0` and `1`, with differential `1 - shift`.  Its terms
reduce to the products. -/
private abbrev deltaComplex (A : InvSystemAb.{u}) : CochainComplex Ab.{u} ℤ :=
  HomologicalComplex.double (delta A)
    (show (ComplexShape.up ℤ).Rel 0 1 by rfl)

/-- The terms and the differential of `deltaComplex A`. -/
private theorem deltaComplex_model_data (A : InvSystemAb.{u}) :
    ∃ (e₀ : (deltaComplex A).X 0 ≅ product A)
      (e₁ : (deltaComplex A).X 1 ≅ product A),
      (∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero ((deltaComplex A).X i)) ∧
      e₀.inv ≫ (deltaComplex A).d 0 1 ≫ e₁.hom = delta A := by
  let h : (ComplexShape.up ℤ).Rel 0 1 := by rfl
  refine ⟨HomologicalComplex.doubleXIso₀ (delta A) h,
    HomologicalComplex.doubleXIso₁ (delta A) h (by norm_num), ?_, ?_⟩
  · intro i h₀ h₁
    exact HomologicalComplex.isZero_double_X (delta A) h i h₀ h₁
  · rw [HomologicalComplex.double_d (delta A) h (by norm_num)]
    simp

/-- The complex `deltaComplex A` has no cohomology in degrees above `1`. -/
private theorem deltaComplex_higher_vanishes (A : InvSystemAb.{u}) (p : ℤ) (hp : 1 < p) :
    IsZero ((deltaComplex A).homology p) := by
  obtain ⟨_, _, hvan, _⟩ := deltaComplex_model_data A
  have hX : IsZero ((deltaComplex A).X p) := hvan p (by lia) (by lia)
  exact (deltaComplex A).sc p |>.isZero_homology_of_isZero_X₂ hX

/-- The first cohomology of `deltaComplex A` is the cokernel of `1 - shift`. -/
private def deltaComplexHomologyOneIso (A : InvSystemAb.{u}) :
    (deltaComplex A).homology 1 ≅ cokernel (delta A) :=
  have h : (ComplexShape.up ℤ).Rel 0 1 := by rfl
  have h₂ : IsZero ((deltaComplex A).X 2) :=
    HomologicalComplex.isZero_double_X (delta A) h 2 (by norm_num) (by norm_num)
  (deltaComplex A).homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫
    (ShortComplex.LeftHomologyData.ofHasCokernel ((deltaComplex A).sc' 0 1 2)
      (h₂.eq_of_tgt _ _)).homologyIso ≪≫
    cokernel.mapIso ((deltaComplex A).d 0 1) (delta A) (HomologicalComplex.doubleXIso₀ (delta A) h)
      (HomologicalComplex.doubleXIso₁ (delta A) h (by norm_num)) (by
        rw [HomologicalComplex.double_d (delta A) h (by norm_num)]
        simp)

/-- The cokernel of `1 - shift` is zero if and only if `1 - shift` is surjective. -/
private theorem isZero_cokernel_delta_iff (A : InvSystemAb.{u}) :
    IsZero (cokernel (delta A)) ↔ Function.Surjective (delta A) :=
  (Preadditive.epi_iff_isZero_cokernel _).symm.trans (AddCommGrpCat.epi_iff_surjective _)

/-- If `1 - shift` is surjective, then `0 → lim A → ∏ A_n → ∏ A_n → 0` is exact. -/
private theorem shortExact_limitToProduct_delta (A : InvSystemAb.{u})
    (hδ : Function.Surjective (delta A)) :
    (ShortComplex.mk (limitToProduct A) (delta A) (limitToProduct_comp_delta A)).ShortExact := by
  obtain ⟨e, he⟩ := exists_limit_iso_kernel_delta A
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernel.isoKernel (delta A) _ e he)
      mono_f := limitToProduct_mono A
      epi_g := (AddCommGrpCat.epi_iff_surjective _).2 hδ }

/-! ### The resolution by the products of the first terms -/

/-- For a family `G` of abelian groups the inverse system of the products `∏ G_i` over `i < n + k`.
-/
def prefixProductTower (G : ℕ → Ab.{u}) (k : ℕ) : InvSystemAb.{u} where
  obj n := AddCommGrpCat.of (∀ i : {i : ℕ // i < n.unop + k}, G i.val)
  map {m n} f := AddCommGrpCat.ofHom
    (AddMonoidHom.pi fun i : {i : ℕ // i < n.unop + k} ↦
      Pi.evalAddMonoidHom (fun j : {j : ℕ // j < m.unop + k} ↦ G j.val)
        ⟨i.val, lt_of_lt_of_le i.property (Nat.add_le_add_right (leOfHom f.unop) k)⟩)

/-- The transition maps of `prefixProductTower G k` are the projections. -/
lemma prefixProductTower_map_apply (G : ℕ → Ab.{u}) (k : ℕ) {m n : ℕᵒᵖ} (f : m ⟶ n)
    (x : (prefixProductTower G k).obj m) (i : {i : ℕ // i < n.unop + k}) :
    (prefixProductTower G k).map f x i =
      x ⟨i.val, lt_of_lt_of_le i.property (Nat.add_le_add_right (leOfHom f.unop) k)⟩ := rfl

/-- The transition maps of `prefixProductTower G k` are surjective. -/
theorem prefixProductTower_map_surjective (G : ℕ → Ab.{u}) (k : ℕ) {m n : ℕᵒᵖ} (f : m ⟶ n) :
    Function.Surjective ((prefixProductTower G k).map f) := by
  intro x
  refine ⟨fun i ↦ if hi : i.val < n.unop + k then x ⟨i.val, hi⟩ else 0, ?_⟩
  funext i
  exact (prefixProductTower_map_apply G k f _ i).trans (dite_eq_left i.property)

/-- The inverse system `prefixProductTower G k` satisfies the Mittag-Leffler condition. -/
theorem prefixProductTower_isMittagLeffler (G : ℕ → Ab.{u}) (k : ℕ) :
    (prefixProductTower G k ⋙ forget Ab.{u}).IsMittagLeffler :=
  (prefixProductTower G k ⋙ forget Ab.{u}).isMittagLeffler_of_surjective
    (fun {_ _} f ↦ prefixProductTower_map_surjective G k f)

/-- The morphism from `A` to the inverse system of the products of its first terms, given by the
transition maps. -/
def toPrefixProductTower (A : InvSystemAb.{u}) :
    A ⟶ prefixProductTower (fun n ↦ A.obj (op n)) 1 where
  app n := AddCommGrpCat.ofHom
    (AddMonoidHom.pi fun i : {i : ℕ // i < n.unop + 1} ↦
      (A.map (homOfLE (Nat.le_of_lt_succ i.property)).op).hom)
  naturality {m n} f := by
    ext x
    funext i
    change (A.map (homOfLE (Nat.le_of_lt_succ i.property)).op) (A.map f x) =
      A.map (homOfLE (Nat.le_of_lt_succ
        (lt_of_lt_of_le i.property (Nat.add_le_add_right (leOfHom f.unop) 1)))).op x
    exact (ConcreteCategory.congr_hom (A.map_comp f (homOfLE _).op) x).symm

/-- The components of `toPrefixProductTower A` are the transition maps. -/
lemma toPrefixProductTower_app_apply (A : InvSystemAb.{u}) (n : ℕᵒᵖ) (x : A.obj n)
    (i : {i : ℕ // i < n.unop + 1}) :
    (toPrefixProductTower A).app n x i =
      A.map (homOfLE (Nat.le_of_lt_succ i.property)).op x := rfl

/-- The last component of `toPrefixProductTower A` is the identity. -/
lemma toPrefixProductTower_app_last (A : InvSystemAb.{u}) (n : ℕᵒᵖ) (x : A.obj n) :
    (toPrefixProductTower A).app n x ⟨n.unop, Nat.lt_succ_self _⟩ = x := by
  rw [toPrefixProductTower_app_apply]
  have h : (homOfLE (Nat.le_of_lt_succ (Nat.lt_succ_self n.unop))).op = 𝟙 n :=
    Subsingleton.elim _ _
  exact (congrArg (fun g ↦ A.map g x) h).trans (ConcreteCategory.congr_hom (A.map_id n) x)

/-- The morphism `toPrefixProductTower A` is injective in each degree. -/
private theorem toPrefixProductTower_app_mono (A : InvSystemAb.{u}) (n : ℕᵒᵖ) :
    Mono ((toPrefixProductTower A).app n) := by
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  intro x y h
  have hlast := congrFun h ⟨n.unop, Nat.lt_succ_self _⟩
  simpa only [toPrefixProductTower_app_last] using hlast

/-- An inverse system of abelian groups is contained in one which satisfies the Mittag-Leffler
condition. -/
theorem exists_mono_mittagLeffler (A : InvSystemAb.{u}) :
    ∃ (B : InvSystemAb.{u}) (i : A ⟶ B) (_ : Mono i),
      (B ⋙ forget Ab.{u}).IsMittagLeffler := by
  refine ⟨prefixProductTower (fun n ↦ A.obj (op n)) 1, toPrefixProductTower A, ?_,
    prefixProductTower_isMittagLeffler _ _⟩
  have := toPrefixProductTower_app_mono A
  exact NatTrans.mono_of_mono_app _

/-- The morphism `(x_i) ↦ (x_i - f_i(x_{i+1}))` from the products over `i < n + 1` to those over `i
< n`. -/
private def prefixDifference (A : InvSystemAb.{u}) :
    prefixProductTower (fun n ↦ A.obj (op n)) 1 ⟶
      prefixProductTower (fun n ↦ A.obj (op n)) 0 where
  app n := AddCommGrpCat.ofHom (AddMonoidHom.pi
    fun i : {i : ℕ // i < n.unop + 0} ↦
      Pi.evalAddMonoidHom (fun j : {j : ℕ // j < n.unop + 1} ↦ A.obj (op j.val))
          ⟨i.val, by lia⟩ -
        (A.map (homOfLE (Nat.le_succ i.val)).op).hom.comp
          (Pi.evalAddMonoidHom (fun j : {j : ℕ // j < n.unop + 1} ↦ A.obj (op j.val))
            ⟨i.val + 1, by lia⟩))
  naturality {m n} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    rfl

/-- The components of `prefixDifference A`. -/
private theorem prefixDifference_app_apply (A : InvSystemAb.{u}) (n : ℕᵒᵖ)
    (x : (prefixProductTower (fun n ↦ A.obj (op n)) 1).obj n) (i : {i : ℕ // i < n.unop + 0}) :
    (prefixDifference A).app n x i = x ⟨i.val, by lia⟩ -
      A.map (homOfLE (Nat.le_succ i.val)).op (x ⟨i.val + 1, by lia⟩) := rfl

/-- The composite of `toPrefixProductTower A` and `prefixDifference A` is zero. -/
private theorem toPrefixProductTower_comp_prefixDifference (A : InvSystemAb.{u}) :
    toPrefixProductTower A ≫ prefixDifference A = 0 := by
  apply NatTrans.ext
  funext n
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  funext i
  change (prefixDifference A).app n ((toPrefixProductTower A).app n x) i = 0
  rw [prefixDifference_app_apply, toPrefixProductTower_app_apply,
    toPrefixProductTower_app_apply, sub_eq_zero]
  exact ConcreteCategory.congr_hom (A.map_comp (homOfLE _).op (homOfLE _).op) x

/-- The morphism `prefixDifference A` is surjective in each degree. -/
private theorem prefixDifference_app_surjective (A : InvSystemAb.{u}) (n : ℕᵒᵖ) :
    Function.Surjective ((prefixDifference A).app n) := by
  intro y
  let x : ∀ i : Fin (n.unop + 1), A.obj (op i.val) :=
    Fin.reverseInduction (motive := fun i : Fin (n.unop + 1) ↦ A.obj (op i.val))
      0 (fun i z ↦ y ⟨i.val, i.isLt⟩ + A.map (homOfLE (Nat.le_succ i.val)).op z)
  refine ⟨fun i ↦ x ⟨i.val, i.property⟩, ?_⟩
  funext i
  exact (prefixDifference_app_apply A n _ i).trans (sub_eq_iff_eq_add.2
    (Fin.reverseInduction_castSucc ⟨i.val, by simpa using i.property⟩))

/-- An element of the kernel of `prefixDifference A` is the image of its last component. -/
private theorem prefixDifference_kernel_lifts (A : InvSystemAb.{u}) (n : ℕᵒᵖ)
    (x : (prefixProductTower (fun n ↦ A.obj (op n)) 1).obj n)
    (hx : (prefixDifference A).app n x = 0) :
    ∃ a : A.obj n, (toPrefixProductTower A).app n a = x := by
  let a : A.obj n := x ⟨n.unop, Nat.lt_succ_self _⟩
  have hall : ∀ j : Fin (n.unop + 1),
      A.map (homOfLE (Nat.le_of_lt_succ j.isLt)).op a = x ⟨j.val, j.isLt⟩ := by
    intro j
    refine Fin.reverseInduction ?_ ?_ j
    · have h : (homOfLE (Nat.le_of_lt_succ (Fin.last n.unop).isLt)).op = 𝟙 n :=
        Subsingleton.elim _ _
      exact (congrArg (fun g ↦ A.map g a) h).trans (ConcreteCategory.congr_hom (A.map_id n) a)
    · intro i ih
      have hc := congrFun hx ⟨i.val, i.isLt⟩
      change x ⟨i.val, _⟩ -
        A.map (homOfLE (Nat.le_succ i.val)).op (x ⟨i.val + 1, _⟩) = 0 at hc
      have hf : (homOfLE (Nat.le_of_lt_succ i.castSucc.isLt)).op =
          (homOfLE (Nat.le_of_lt_succ i.succ.isLt)).op ≫
            (homOfLE (Nat.le_succ i.val)).op := Subsingleton.elim _ _
      rw [hf, A.map_comp, ConcreteCategory.comp_apply, ih]
      exact (sub_eq_zero.mp hc).symm
  refine ⟨a, ?_⟩
  funext i
  rw [toPrefixProductTower_app_apply]
  exact hall ⟨i.val, i.property⟩

/-- A short complex of functors is exact if its values are. -/
private theorem shortComplex_exact_of_evaluation {J C : Type*} [Category* J] [Category* C]
    [Abelian C] (S : ShortComplex (J ⥤ C)) (h : ∀ j : J, (S.map ((evaluation J C).obj j)).Exact) :
    S.Exact := by
  apply S.exact_iff_isZero_homology.mpr
  apply (IsZero.iff_id_eq_zero _).mpr
  apply NatTrans.ext
  funext j
  have hz : IsZero (S.homology.obj j) :=
    (((S.map ((evaluation J C).obj j)).exact_iff_isZero_homology).mp (h j)).of_iso
      (S.mapHomologyIso ((evaluation J C).obj j)).symm
  exact hz.eq_of_src _ _

/-- The sequence `0 → A → prefixProductTower A 1 → prefixProductTower A 0 → 0` is exact. -/
private theorem prefixProductTower_shortExact (A : InvSystemAb.{u}) :
    (ShortComplex.mk (toPrefixProductTower A) (prefixDifference A)
      (toPrefixProductTower_comp_prefixDifference A)).ShortExact := by
  let S := ShortComplex.mk (toPrefixProductTower A) (prefixDifference A)
    (toPrefixProductTower_comp_prefixDifference A)
  have hepi (n : ℕᵒᵖ) : Epi ((prefixDifference A).app n) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (prefixDifference_app_surjective A n)
  let := toPrefixProductTower_app_mono A
  let := hepi
  have : Mono S.f := NatTrans.mono_of_mono_app _
  have : Epi S.g := NatTrans.epi_of_epi_app _
  refine ⟨shortComplex_exact_of_evaluation S ?_⟩
  intro n
  apply (S.map ((evaluation ℕᵒᵖ Ab.{u}).obj n)).ab_exact_iff.mpr
  exact prefixDifference_kernel_lifts A n

/-- The projection from `prefixProductTower G k` to `G i`. -/
private def prefixEvaluation (G : ℕ → Ab.{u}) (k : ℕ) (n : ℕᵒᵖ) (i : {i : ℕ // i < n.unop + k}) :
    (prefixProductTower G k).obj n ⟶ G i.val :=
  AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun j : {j : ℕ // j < n.unop + k} ↦ G j.val) i)

/-- The projections from the product of `G` to the products of its first terms. -/
private def prefixProductCone (G : ℕ → Ab.{u}) (k : ℕ) :
    Cone (prefixProductTower G k) where
  pt := ∏ᶜ G
  π :=
    { app := fun n ↦ AddCommGrpCat.ofHom
        (AddMonoidHom.pi fun i : {i : ℕ // i < n.unop + k} ↦ (Pi.π G i.val).hom)
      naturality := by
        intro m n f
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro x
        rfl }

/-- The composite of the projections to the first terms and to `G i` is the projection to `G i`. -/
private theorem prefixProductCone_π_eval (G : ℕ → Ab.{u}) (k : ℕ) (n : ℕᵒᵖ)
    (i : {i : ℕ // i < n.unop + k}) :
    (prefixProductCone G k).π.app n ≫ prefixEvaluation G k n i = Pi.π G i.val := by
  apply AddCommGrpCat.hom_ext
  rfl

/-- The components of a cone over `prefixProductTower G k` are compatible. -/
private theorem prefixProductCone_coordinate (G : ℕ → Ab.{u}) (k : ℕ)
    (s : Cone (prefixProductTower G k)) {m n : ℕᵒᵖ} (f : m ⟶ n) (x : s.pt)
    (i : {i : ℕ // i < n.unop + k}) :
    s.π.app n x i = s.π.app m x
      ⟨i.val, lt_of_lt_of_le i.property (Nat.add_le_add_right (leOfHom f.unop) k)⟩ := by
  have h := ConcreteCategory.congr_hom (s.w f) x
  exact (congrFun h i).symm

/-- The product of `G` is the limit of the products of its first terms. -/
private def prefixProductConeIsLimit (G : ℕ → Ab.{u}) (k : ℕ) :
    IsLimit (prefixProductCone G k) where
  lift s := Pi.lift (fun i ↦ s.π.app (op (i + 1)) ≫
    prefixEvaluation G k (op (i + 1)) ⟨i, by dsimp; lia⟩)
  fac s n := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    funext i
    change Pi.π G i.val ((Pi.lift (fun j ↦ s.π.app (op (j + 1)) ≫
      prefixEvaluation G k (op (j + 1)) ⟨j, by dsimp; lia⟩)) x) = s.π.app n x i
    rw [← ConcreteCategory.comp_apply, Pi.lift_comp_π]
    change s.π.app (op (i.val + 1)) x ⟨i.val, _⟩ = s.π.app n x i
    let m := max (i.val + 1) n.unop
    rw [prefixProductCone_coordinate G k s
        (homOfLE (show i.val + 1 ≤ m from le_max_left _ _)).op,
      prefixProductCone_coordinate G k s
        (homOfLE (show n.unop ≤ m from le_max_right _ _)).op]
  uniq s f hf := by
    apply Pi.hom_ext
    intro i
    have h := congrArg (fun t ↦ t ≫
      prefixEvaluation G k (op (i + 1)) ⟨i, by dsimp; lia⟩) (hf (op (i + 1)))
    rw [Pi.lift_comp_π]
    rw [Category.assoc, prefixProductCone_π_eval] at h
    exact h

/-- The limit of `prefixProductTower G k` is the product of `G`. -/
private def prefixProductLimitIso (G : ℕ → Ab.{u}) (k : ℕ) :
    limit (prefixProductTower G k) ≅ ∏ᶜ G :=
  limit.isoLimitCone ⟨prefixProductCone G k, prefixProductConeIsLimit G k⟩

/-- The inverse of `prefixProductLimitIso G k`, composed with the projections of the limit. -/
private theorem prefixProductLimitIso_inv_π (G : ℕ → Ab.{u}) (k : ℕ) (n : ℕᵒᵖ) :
    (prefixProductLimitIso G k).inv ≫ limit.π (prefixProductTower G k) n =
      (prefixProductCone G k).π.app n :=
  limit.isoLimitCone_inv_π _ _

/-- The morphism `prefixProductLimitIso G k`, composed with the projections of the product. -/
private theorem prefixProductLimitIso_hom_π (G : ℕ → Ab.{u}) (k : ℕ) (i : ℕ) :
    (prefixProductLimitIso G k).hom ≫ Pi.π G i =
      limit.π (prefixProductTower G k) (op (i + 1)) ≫
        prefixEvaluation G k (op (i + 1)) ⟨i, by dsimp; lia⟩ := by
  rw [← cancel_epi (prefixProductLimitIso G k).inv]
  rw [Iso.inv_hom_id_assoc, ← Category.assoc, prefixProductLimitIso_inv_π]
  exact (prefixProductCone_π_eval G k (op (i + 1)) ⟨i, by dsimp; lia⟩).symm

/-- The limit of `prefixDifference A` is `1 - shift`. -/
private theorem prefixDifference_limit_eq_delta (A : InvSystemAb.{u}) :
    (prefixProductLimitIso (fun n ↦ A.obj (op n)) 1).inv ≫
      lim.map (prefixDifference A) ≫
        (prefixProductLimitIso (fun n ↦ A.obj (op n)) 0).hom = delta A := by
  apply Pi.hom_ext
  intro i
  have hL : lim.map (prefixDifference A) ≫
        limit.π (prefixProductTower (fun n ↦ A.obj (op n)) 0) (op (i + 1)) =
      limit.π (prefixProductTower (fun n ↦ A.obj (op n)) 1) (op (i + 1)) ≫
        (prefixDifference A).app (op (i + 1)) := by
    rw [← limMap_eq, limMap_π]
  simp only [Category.assoc, prefixProductLimitIso_hom_π, reassoc_of% hL,
    reassoc_of% (prefixProductLimitIso_inv_π (fun n ↦ A.obj (op n)) 1 (op (i + 1)))]
  exact (delta_comp_π A i).symm

/-- If `A` satisfies the Mittag-Leffler condition, then `1 - shift` is surjective. -/
private theorem surjective_delta_of_isMittagLeffler (A : InvSystemAb.{u})
    (hA : (A ⋙ forget Ab.{u}).IsMittagLeffler) : Function.Surjective (delta A) := by
  have : Epi (lim.map (prefixDifference A)) :=
    (Ab.shortExact_lim_of_isMittagLeffler _ (prefixProductTower_shortExact A) hA).epi_g
  rw [← AddCommGrpCat.epi_iff_surjective, ← prefixDifference_limit_eq_delta]
  infer_instance

/-- If `1 - shift` is surjective, then the limit of the exact sequence
`0 → A → prefixProductTower A 1 → prefixProductTower A 0 → 0` is exact. -/
private theorem prefixProductTower_map_lim_shortExact (A : InvSystemAb.{u})
    (hδ : Function.Surjective (delta A)) :
    ((ShortComplex.mk (toPrefixProductTower A) (prefixDifference A)
      (toPrefixProductTower_comp_prefixDifference A)).map
        (lim : InvSystemAb.{u} ⥤ Ab.{u})).ShortExact := by
  let S := ShortComplex.mk (toPrefixProductTower A) (prefixDifference A)
    (toPrefixProductTower_comp_prefixDifference A)
  have hS := prefixProductTower_shortExact A
  have : Mono S.f := hS.mono_f
  have hδ' : Epi (delta A) := (AddCommGrpCat.epi_iff_surjective _).2 hδ
  have hcomp : Epi ((prefixProductLimitIso (fun n ↦ A.obj (op n)) 1).inv ≫
      lim.map (prefixDifference A) ≫ (prefixProductLimitIso (fun n ↦ A.obj (op n)) 0).hom) := by
    rw [prefixDifference_limit_eq_delta]
    exact hδ'
  have : Epi (lim.map S.g) := by
    exact (epi_comp_iff_of_isIso _
      (prefixProductLimitIso (fun n ↦ A.obj (op n)) 0).hom).1
        (epi_of_epi (prefixProductLimitIso (fun n ↦ A.obj (op n)) 1).inv _)
  exact {
    exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
    mono_f := by change Mono (lim.map S.f); infer_instance
    epi_g := by change Epi (lim.map S.g); infer_instance }

/-- The complex `prefixProductTower A 1 → prefixProductTower A 0` in degrees `0` and `1`.  It
reduces to a two-term complex of Mathlib. -/
private abbrev prefixResolution (A : InvSystemAb.{u}) :
    CochainComplex InvSystemAb.{u} ℤ :=
  HomologicalComplex.double (prefixDifference A)
    (show (ComplexShape.up ℤ).Rel 0 1 by rfl)

/-- The morphism from `A` to `prefixResolution A`.  It reduces to that of a short exact sequence. -/
private abbrev prefixResolutionUnit (A : InvSystemAb.{u}) :
    (CochainComplex.singleFunctor InvSystemAb.{u} 0).obj A ⟶ prefixResolution A :=
  DCAG.DoubleResolution.shortExactResolutionUnit
    (ShortComplex.mk (toPrefixProductTower A) (prefixDifference A)
      (toPrefixProductTower_comp_prefixDifference A))

/-- The morphism from `A` to `prefixResolution A` is a quasi-isomorphism. -/
private theorem prefixResolutionUnit_quasiIso (A : InvSystemAb.{u}) :
    QuasiIso (prefixResolutionUnit A) :=
  DCAG.DoubleResolution.shortExactResolutionUnit_quasiIso _ (prefixProductTower_shortExact A)

/-- The limit of `prefixResolution A` is `deltaComplex A`. -/
private def prefixResolutionLimitIso (A : InvSystemAb.{u}) :
    (((lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (prefixResolution A)) ≅ deltaComplex A := by
  let F : InvSystemAb.{u} ⥤ Ab.{u} := lim
  refine DCAG.DoubleResolution.isoDoubleOfSupport _ (delta A)
    (F.mapIso (HomologicalComplex.doubleXIso₀ (prefixDifference A) (by rfl)) ≪≫
      prefixProductLimitIso (fun n ↦ A.obj (op n)) 1)
    (F.mapIso (HomologicalComplex.doubleXIso₁ (prefixDifference A) (by rfl) (by norm_num)) ≪≫
      prefixProductLimitIso (fun n ↦ A.obj (op n)) 0) ?_ ?_
  · intro i h₀ h₁
    exact F.map_isZero (HomologicalComplex.isZero_double_X _ _ i h₀ h₁)
  · change (prefixProductLimitIso _ 1).inv ≫ F.map _ ≫ F.map _ ≫
        (F.map _ ≫ (prefixProductLimitIso _ 0).hom) = _
    simp only [← Functor.map_comp_assoc]
    rw [HomologicalComplex.double_d _ _ (by norm_num)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact prefixDifference_limit_eq_delta A

/-- A zero inverse system satisfies the Mittag-Leffler condition. -/
private theorem isMittagLeffler_of_isZero (A : InvSystemAb.{u}) (hA : IsZero A) :
    (A ⋙ forget Ab).IsMittagLeffler := by
  apply Functor.isMittagLeffler_of_surjective
  intro i j f
  have hsub : Subsingleton (A.obj j) := AddCommGrpCat.subsingleton_of_isZero
    (((evaluation ℕᵒᵖ Ab.{u}).obj j).map_isZero hA)
  change Function.Surjective (A.map f)
  exact fun y ↦ ⟨0, hsub.elim _ _⟩

/-- The terms of `prefixResolution A` satisfy the Mittag-Leffler condition. -/
private theorem prefixResolution_terms_mittagLeffler (A : InvSystemAb.{u}) (i : ℤ) :
    ((prefixResolution A).X i ⋙ forget Ab).IsMittagLeffler := by
  classical
  by_cases h₀ : i = 0
  · subst i
    simpa [prefixResolution, HomologicalComplex.double] using
      prefixProductTower_isMittagLeffler (fun n ↦ A.obj (op n)) 1
  · by_cases h₁ : i = 1
    · subst i
      simpa [prefixResolution, HomologicalComplex.double] using
        prefixProductTower_isMittagLeffler (fun n ↦ A.obj (op n)) 0
    · exact isMittagLeffler_of_isZero _
        (HomologicalComplex.isZero_double_X (prefixDifference A)
          (show (ComplexShape.up ℤ).Rel 0 1 by rfl) i h₀ h₁)

/-- The complex `prefixResolution A` is zero in negative degrees. -/
private theorem prefixResolution_isStrictlyGE (A : InvSystemAb.{u}) :
    (prefixResolution A).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact HomologicalComplex.isZero_double_X _ _ i (by lia) (by lia)

/-! ### The bounded below derived limit -/

/-- Let the first two terms of a short exact sequence of inverse systems satisfy the Mittag-Leffler
condition.  Then so does the third, and the sequence of the limits is exact. -/
theorem mittagLeffler_shortExact_map_lim (S : ShortComplex InvSystemAb.{u}) (hS : S.ShortExact)
    (h₁ : (S.X₁ ⋙ forget Ab).IsMittagLeffler) (h₂ : (S.X₂ ⋙ forget Ab).IsMittagLeffler) :
    (S.X₃ ⋙ forget Ab).IsMittagLeffler ∧
      (S.map (lim : InvSystemAb.{u} ⥤ Ab.{u})).ShortExact :=
  ⟨Ab.isMittagLeffler_X₃_of_shortExact S hS h₂,
    Ab.shortExact_lim_of_isMittagLeffler S hS h₁⟩

/-- The quasi-isomorphisms of the bounded below homotopy category satisfy the two-out-of-six
property. -/
private theorem plus_quasiIso_isSaturatedMultiplicative (C : Type*) [Category* C] [Abelian C] :
    (HomotopyCategory.Plus.quasiIso C).IsSaturatedMultiplicative := by
  refine { toIsMultiplicative := inferInstance, mem_of_comp_mem_comp := ?_ }
  intro X Y Z T f g h hfg hgh n
  let H := HomotopyCategory.Plus.ι C ⋙ HomotopyCategory.homologyFunctor C _ n
  have h₁ : IsIso (H.map f ≫ H.map g) := by
    rw [← H.map_comp]
    exact hfg n
  have h₂ : IsIso (H.map g ≫ H.map h) := by
    rw [← H.map_comp]
    exact hgh n
  have : Mono (H.map g) := mono_of_mono _ (H.map h)
  have : Epi (H.map g) := epi_of_epi (H.map f) _
  exact isIso_of_mono_of_epi (H.map g)

/-- An object of a subcategory `P` which gives a right derivability structure that derives `G`
computes the right derived functor of `G`. -/
private theorem computesRightDerived_of_derivability
    {C : Type*} {H : Type*} [Category* C] [Category* H]
    (G : C ⥤ H) (W : MorphismProperty C) [W.HasLeftCalculusOfFractions]
    (hW : W.IsSaturatedMultiplicative) (P : ObjectProperty C)
    (hΦ : (LocalizerMorphism.ofEq (F := P.ι)
      (W₁ := W.inverseImage P.ι) rfl).IsRightDerivabilityStructure)
    (hG : (LocalizerMorphism.ofEq (F := P.ι)
      (W₁ := W.inverseImage P.ι) rfl).Derives G)
    (X : C) (hX : P X) : Functor.ComputesRightDerived G W X := by
  let Φ := LocalizerMorphism.ofEq (F := P.ι) (W₁ := W.inverseImage P.ι) rfl
  let : Φ.IsRightDerivabilityStructure := hΦ
  apply (DCAG.DerivedFunctor.Computing.rightDerived_everywhereDefined_and_computes G W hW
    {Y | P Y} ?_ ?_).2 X hX
  · intro Y
    let R : Φ.RightResolution Y := Classical.arbitrary _
    exact ⟨R.X₁.obj, R.w, R.hw, R.X₁.property⟩
  · intro Y Z f hf hY hZ
    exact hG (ObjectProperty.homMk f : (⟨Y, hY⟩ : P.FullSubcategory) ⟶ ⟨Z, hZ⟩) hf

/-- An inverse system which satisfies the Mittag-Leffler condition computes the derived limit. -/
private theorem lim_computesRightDerived_of_mittagLeffler (A : InvSystemAb.{u})
    (hA : (A ⋙ forget Ab).IsMittagLeffler) :
    Functor.ComputesRightDerived
      ((lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)
      (HomotopyCategory.Plus.quasiIso InvSystemAb.{u})
      ((HomotopyCategory.Plus.singleFunctor InvSystemAb.{u} 0).obj A) := by
  let F : InvSystemAb.{u} ⥤ Ab.{u} := lim
  let I : ObjectProperty InvSystemAb.{u} := fun A ↦ (A ⋙ forget Ab).IsMittagLeffler
  let P : ObjectProperty (HomotopyCategory.Plus InvSystemAb.{u}) :=
    fun X ↦ ∀ n, I (X.obj.as.X n)
  let W := HomotopyCategory.Plus.quasiIso InvSystemAb.{u}
  have : W.HasLeftCalculusOfFractions := by
    dsimp [W]
    rw [HomotopyCategory.Plus.quasiIso_eq_subcategoryAcyclic_trW]
    infer_instance
  obtain ⟨hΦ, hderive⟩ := F.isRightDerivabilityStructure_and_derives_of_adapted I
    (fun A ↦ by
      obtain ⟨B, i, hi, hB⟩ := exists_mono_mittagLeffler A
      exact ⟨B, hB, i, hi⟩)
    mittagLeffler_shortExact_map_lim
  apply computesRightDerived_of_derivability _ W
    (plus_quasiIso_isSaturatedMultiplicative InvSystemAb.{u}) P hΦ hderive
  intro n
  change I (((HomologicalComplex.single InvSystemAb.{u} (ComplexShape.up ℤ) 0).obj A).X n)
  by_cases hn : n = 0
  · subst n
    simpa only [HomologicalComplex.single_obj_X_self] using hA
  · exact isMittagLeffler_of_isZero _
      (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)

/-- The limit on the bounded below homotopy category, with values in the derived category.  It
reduces to a composite. -/
private abbrev limPlus : HomotopyCategory.Plus InvSystemAb.{u} ⥤ DerivedCategory.Plus Ab.{u} :=
  (lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

/-- The right derived functor of `limPlus`.  It reduces to Mathlib's total right derived functor. -/
private abbrev rlimPlus
    [limPlus.{u}.HasPointwiseRightDerivedFunctor (HomotopyCategory.Plus.quasiIso InvSystemAb.{u})] :
    DerivedCategory.Plus InvSystemAb.{u} ⥤ DerivedCategory.Plus Ab.{u} :=
  limPlus.totalRightDerived DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso InvSystemAb.{u})

/-- The natural transformation from `limPlus` to its derived functor.  It reduces to that of
Mathlib. -/
private abbrev rlimPlusUnit
    [limPlus.{u}.HasPointwiseRightDerivedFunctor (HomotopyCategory.Plus.quasiIso InvSystemAb.{u})] :
    limPlus.{u} ⟶ DerivedCategory.Plus.Qh ⋙ rlimPlus :=
  limPlus.totalRightDerivedUnit DerivedCategory.Plus.Qh
    (HomotopyCategory.Plus.quasiIso InvSystemAb.{u})

/-- The bounded below derived limit exists and is exact.  It is computed by complexes with right
acyclic terms, and the inverse systems which satisfy the Mittag-Leffler condition are right acyclic.
-/
private theorem lim_hasPointwiseRightDerivedFunctor_and_computations :
    ∃ _ : limPlus.{u}.HasPointwiseRightDerivedFunctor
        (HomotopyCategory.Plus.quasiIso InvSystemAb.{u}),
      (∀ A : InvSystemAb.{u}, (A ⋙ forget Ab).IsMittagLeffler →
        (lim : InvSystemAb.{u} ⥤ Ab.{u}).rightAcyclic A) ∧
      rlimPlus.{u}.IsTriangulated ∧
      ∀ X : HomotopyCategory.Plus InvSystemAb.{u},
        (∀ n : ℤ, (lim : InvSystemAb.{u} ⥤ Ab.{u}).rightAcyclic (X.obj.as.X n)) →
        IsIso (rlimPlusUnit.app X) := by
  let F : InvSystemAb.{u} ⥤ Ab.{u} := lim
  obtain ⟨_, hML⟩ := F.hasPointwiseRightDerivedFunctor_and_le_rightAcyclic
    (fun A ↦ (A ⋙ forget Ab).IsMittagLeffler) (fun A ↦ by
      obtain ⟨B, i, hi, hB⟩ := exists_mono_mittagLeffler A
      exact ⟨B, hB, i, hi⟩) mittagLeffler_shortExact_map_lim
  let : HasDerivedCategory Ab.{u}ᵒᵖ := HasDerivedCategory.standard _
  let : HasDerivedCategory InvSystemAb.{u}ᵒᵖ := HasDerivedCategory.standard _
  obtain ⟨h, htri, hcomp⟩ :=
    (Functor.hasDerivedFunctors_of_enough_acyclic_objects F).1 fun A ↦ by
      obtain ⟨B, i, hi, hB⟩ := exists_mono_mittagLeffler A
      exact ⟨B, i, hi, lim_computesRightDerived_of_mittagLeffler B hB⟩
  exact ⟨h, hML, htri, hcomp⟩

/-- For an additive functor `F` the functor on the homotopy category, with values in the derived
category, is on complexes the termwise application of `F`. -/
private def quotientCompMapHomotopyCategoryQhIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] :
    HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (Functor.mapHomotopyCategoryFactors F (ComplexShape.up ℤ))
      DerivedCategory.Qh ≪≫
    Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.quotientCompQhIso D)

/-- An additive functor `F` on objects placed in degree `n`, with values in the derived category. -/
private def mapHomotopySingleIso {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] (n : ℤ) :
    HomotopyCategory.singleFunctor C n ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ≅ F ⋙ DerivedCategory.singleFunctor D n :=
  Functor.isoWhiskerLeft (CochainComplex.singleFunctor C n)
      (quotientCompMapHomotopyCategoryQhIso F) ≪≫
    Functor.isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n)
      DerivedCategory.Q

/-- An inverse system in degree `0`, in the bounded below derived category. -/
private def plusQhSingleIso (A : InvSystemAb.{u}) :
    DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.singleFunctor InvSystemAb.{u} 0).obj A) ≅
      (DerivedCategory.Plus.singleFunctor InvSystemAb.{u} 0).obj A :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.singleFunctorIsoCompQh InvSystemAb.{u} 0).app A).symm

/-- The complex `prefixResolution A` in the bounded below homotopy category. -/
private def prefixResolutionPlus (A : InvSystemAb.{u}) : HomotopyCategory.Plus InvSystemAb.{u} :=
  ⟨(HomotopyCategory.quotient _ _).obj (prefixResolution A),
    (HomotopyCategory.plus_quotient_obj_iff _).2 ⟨0, prefixResolution_isStrictlyGE A⟩⟩

/-- The morphism from `A` to `prefixResolution A` in the bounded below homotopy category. -/
private def prefixResolutionPlusUnit (A : InvSystemAb.{u}) :
    (HomotopyCategory.Plus.singleFunctor InvSystemAb.{u} 0).obj A ⟶ prefixResolutionPlus A :=
  ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map (prefixResolutionUnit A))

/-- The morphism from `A` to `prefixResolution A` is an isomorphism in the bounded below derived
category. -/
private theorem isIso_Qh_map_prefixResolutionPlusUnit (A : InvSystemAb.{u}) :
    IsIso (DerivedCategory.Plus.Qh.map (prefixResolutionPlusUnit A)) := by
  have : QuasiIso (prefixResolutionUnit A) := prefixResolutionUnit_quasiIso A
  suffices IsIso (DerivedCategory.Plus.ι.map
      (DerivedCategory.Plus.Qh.map (prefixResolutionPlusUnit A))) from
    isIso_of_reflects_iso _ DerivedCategory.Plus.ι
  exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso InvSystemAb.{u})
    (prefixResolutionUnit A)).2 inferInstance

/-- If `1 - shift` is surjective, then the limit of the morphism from `A` to `prefixResolution A` is
an isomorphism in the bounded below derived category. -/
private theorem isIso_limPlus_map_prefixResolutionPlusUnit (A : InvSystemAb.{u})
    (hδ : Function.Surjective (delta A)) :
    IsIso (limPlus.map (prefixResolutionPlusUnit A)) := by
  let F : InvSystemAb.{u} ⥤ Ab.{u} := lim
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (prefixResolutionUnit A)) :=
    DCAG.DoubleResolution.map_shortExactResolutionUnit_quasiIso F _
      (prefixProductTower_map_lim_shortExact A hδ)
  suffices IsIso (DerivedCategory.Plus.ι.map (limPlus.map (prefixResolutionPlusUnit A))) from
    isIso_of_reflects_iso _ DerivedCategory.Plus.ι
  exact (NatIso.isIso_map_iff (quotientCompMapHomotopyCategoryQhIso F) (prefixResolutionUnit A)).2
    (inferInstanceAs (IsIso (DerivedCategory.Q.map
      ((F.mapHomologicalComplex _).map (prefixResolutionUnit A)))))

/-- The bounded below derived limit of `A` is `deltaComplex A`. -/
private theorem derivedPlus_deltaComplex_model
    (RF : DerivedCategory.Plus InvSystemAb.{u} ⥤ DerivedCategory.Plus Ab.{u})
    (α : limPlus.{u} ⟶ DerivedCategory.Plus.Qh ⋙ RF)
    (hcompute : ∀ X : HomotopyCategory.Plus InvSystemAb.{u},
      (∀ i : ℤ, (X.obj.as.X i ⋙ forget Ab).IsMittagLeffler) → IsIso (α.app X))
    (A : InvSystemAb.{u}) :
    Nonempty (DerivedCategory.Plus.ι.obj
        (RF.obj ((DerivedCategory.Plus.singleFunctor InvSystemAb.{u} 0).obj A)) ≅
      DerivedCategory.Q.obj (deltaComplex A)) := by
  have := isIso_Qh_map_prefixResolutionPlusUnit A
  have : IsIso (α.app (prefixResolutionPlus A)) :=
    hcompute _ (prefixResolution_terms_mittagLeffler A)
  let e : DerivedCategory.Plus.ι.obj (limPlus.obj (prefixResolutionPlus A)) ≅
      DerivedCategory.Q.obj (((lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (prefixResolution A)) :=
    (quotientCompMapHomotopyCategoryQhIso (lim : InvSystemAb.{u} ⥤ Ab.{u})).app
      (prefixResolution A)
  exact ⟨DerivedCategory.Plus.ι.mapIso (RF.mapIso ((plusQhSingleIso A).symm ≪≫
      asIso (DerivedCategory.Plus.Qh.map (prefixResolutionPlusUnit A)))) ≪≫
    (DerivedCategory.Plus.ι.mapIso (asIso (α.app (prefixResolutionPlus A)))).symm ≪≫ e ≪≫
      DerivedCategory.Q.mapIso (prefixResolutionLimitIso A)⟩

/-- If `1 - shift` is surjective, then `A` is right acyclic for the limit. -/
private theorem rightAcyclic_of_delta_surjective
    [limPlus.{u}.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso InvSystemAb.{u})]
    (hcompute : ∀ X : HomotopyCategory.Plus InvSystemAb.{u},
      (∀ i : ℤ, (X.obj.as.X i ⋙ forget Ab).IsMittagLeffler) → IsIso (rlimPlusUnit.app X))
    (A : InvSystemAb.{u}) (hδ : Function.Surjective (delta A)) :
    (lim : InvSystemAb.{u} ⥤ Ab.{u}).rightAcyclic A := by
  have := isIso_limPlus_map_prefixResolutionPlusUnit A hδ
  have := isIso_Qh_map_prefixResolutionPlusUnit A
  have : IsIso (rlimPlusUnit.app (prefixResolutionPlus A)) :=
    hcompute _ (prefixResolution_terms_mittagLeffler A)
  have : IsIso ((DerivedCategory.Plus.Qh ⋙ rlimPlus).map (prefixResolutionPlusUnit A)) :=
    inferInstanceAs (IsIso (rlimPlus.map
      (DerivedCategory.Plus.Qh.map (prefixResolutionPlusUnit A))))
  have : IsIso (rlimPlusUnit.app
      ((HomotopyCategory.Plus.singleFunctor InvSystemAb.{u} 0).obj A) ≫
        (DerivedCategory.Plus.Qh ⋙ rlimPlus).map (prefixResolutionPlusUnit A)) := by
    rw [← rlimPlusUnit.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((DerivedCategory.Plus.Qh ⋙ rlimPlus).map (prefixResolutionPlusUnit A))

/-- If `A` is right acyclic for the limit, then `1 - shift` is surjective. -/
private theorem delta_surjective_of_rightAcyclic
    [limPlus.{u}.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso InvSystemAb.{u})]
    (hcompute : ∀ X : HomotopyCategory.Plus InvSystemAb.{u},
      (∀ i : ℤ, (X.obj.as.X i ⋙ forget Ab).IsMittagLeffler) → IsIso (rlimPlusUnit.app X))
    (A : InvSystemAb.{u}) (hA : (lim : InvSystemAb.{u} ⥤ Ab.{u}).rightAcyclic A) :
    Function.Surjective (delta A) := by
  let F : InvSystemAb.{u} ⥤ Ab.{u} := lim
  have : IsIso (rlimPlusUnit.app
    ((HomotopyCategory.Plus.singleFunctor InvSystemAb.{u} 0).obj A)) := hA
  obtain ⟨e⟩ := derivedPlus_deltaComplex_model rlimPlus rlimPlusUnit hcompute A
  let e' : DerivedCategory.Q.obj (deltaComplex A) ≅
      (DerivedCategory.singleFunctor Ab.{u} 0).obj (F.obj A) :=
    e.symm ≪≫ DerivedCategory.Plus.ι.mapIso (rlimPlus.mapIso (plusQhSingleIso A).symm) ≪≫
      (DerivedCategory.Plus.ι.mapIso (asIso (rlimPlusUnit.app _))).symm ≪≫
        (mapHomotopySingleIso F 0).app A
  refine (isZero_cokernel_delta_iff A).1
    ((HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0
      (F.obj A) 1 (by norm_num)).of_iso ?_)
  exact (deltaComplexHomologyOneIso A).symm ≪≫
    ((DerivedCategory.homologyFunctorFactors Ab.{u} 1).app (deltaComplex A)).symm ≪≫
      (DerivedCategory.homologyFunctor Ab.{u} 1).mapIso e' ≪≫
        (DerivedCategory.homologyFunctorFactors Ab.{u} 1).app _

/-- The second cohomology of the bounded below derived limit of an inverse system is zero. -/
private theorem isZero_homology_two_rlimPlus
    [limPlus.{u}.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso InvSystemAb.{u})]
    (hcompute : ∀ X : HomotopyCategory.Plus InvSystemAb.{u},
      (∀ i : ℤ, (X.obj.as.X i ⋙ forget Ab).IsMittagLeffler) → IsIso (rlimPlusUnit.app X))
    (A : InvSystemAb.{u}) :
    IsZero ((DerivedCategory.Plus.homologyFunctor Ab.{u} (2 : ℕ)).obj
      (rlimPlus.obj ((DerivedCategory.Plus.singleFunctor InvSystemAb.{u} 0).obj A))) := by
  obtain ⟨e⟩ := derivedPlus_deltaComplex_model rlimPlus rlimPlusUnit hcompute A
  exact (deltaComplex_higher_vanishes A 2 (by norm_num)).of_iso
    ((DerivedCategory.homologyFunctor Ab.{u} 2).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors Ab.{u} 2).app (deltaComplex A))

/-- An additive natural transformation which is an isomorphism on `X` and on `Y` is one on `X ⊞ Y`.
-/
private theorem isIso_app_biprod {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasBinaryBiproducts C] {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
    (X Y : C) [IsIso (α.app X)] [IsIso (α.app Y)] :
    IsIso (α.app (X ⊞ Y)) := by
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  have h : α.app (X ⊞ Y) = (F.mapBiprod X Y).hom ≫
      biprod.map (α.app X) (α.app Y) ≫ (G.mapBiprod X Y).inv := by
    rw [← cancel_mono (G.mapBiprod X Y).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply biprod.hom_ext
    · simp only [Category.assoc, Functor.mapBiprod_hom, biprod.lift_fst,
        biprod.map_fst, biprod.lift_fst_assoc]
      exact (α.naturality biprod.fst).symm
    · simp only [Category.assoc, Functor.mapBiprod_hom, biprod.lift_snd,
        biprod.map_snd, biprod.lift_snd_assoc]
      exact (α.naturality biprod.snd).symm
  rw [h]
  exact ((F.mapBiprod X Y) ≪≫ biprod.mapIso (asIso (α.app X)) (asIso (α.app Y)) ≪≫
    (G.mapBiprod X Y).symm).isIso_hom

/-- The direct sum of two inverse systems which are right acyclic for the limit is right acyclic. -/
private theorem rightAcyclic_biprod
    [limPlus.{u}.HasPointwiseRightDerivedFunctor (HomotopyCategory.Plus.quasiIso InvSystemAb.{u})]
    (X Y : InvSystemAb.{u}) (hX : (lim : InvSystemAb.{u} ⥤ Ab.{u}).rightAcyclic X)
    (hY : (lim : InvSystemAb.{u} ⥤ Ab.{u}).rightAcyclic Y) [rlimPlus.{u}.IsTriangulated] :
    (lim : InvSystemAb.{u} ⥤ Ab.{u}).rightAcyclic (X ⊞ Y) := by
  let β := Functor.whiskerLeft (HomotopyCategory.Plus.singleFunctor InvSystemAb.{u} 0)
    rlimPlusUnit
  have : IsIso (β.app X) := hX
  have : IsIso (β.app Y) := hY
  exact isIso_app_biprod β X Y

/-! ### The unbounded derived limit -/

/-- Let `RF` with the transformation `α` be the derived functor of the limit.  If `α` is an
isomorphism on `K`, then `RF K` is the termwise limit of `K`. -/
private theorem termwise_limit_model_of_isIso_unit
    (RF : DerivedCategory InvSystemAb.{u} ⥤ DerivedCategory Ab.{u})
    (α : (lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    (K : CochainComplex InvSystemAb.{u} ℤ)
    [IsIso (α.app ((HomotopyCategory.quotient InvSystemAb.{u} (ComplexShape.up ℤ)).obj K))] :
    Nonempty (RF.obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (((lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)) :=
  ⟨(RF.mapIso ((DerivedCategory.quotientCompQhIso InvSystemAb.{u}).app K)).symm ≪≫
    (asIso (α.app ((HomotopyCategory.quotient InvSystemAb.{u}
      (ComplexShape.up ℤ)).obj K))).symm ≪≫
    (quotientCompMapHomotopyCategoryQhIso (lim : InvSystemAb.{u} ⥤ Ab.{u})).app K⟩

/-- The derived limit of `A` is `deltaComplex A`. -/
private theorem derived_deltaComplex_model
    (RF : DerivedCategory InvSystemAb.{u} ⥤ DerivedCategory Ab.{u})
    (α : (lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    (hcompute : ∀ K : CochainComplex InvSystemAb.{u} ℤ,
      (∀ i : ℤ, (K.X i ⋙ forget Ab).IsMittagLeffler) →
        IsIso (α.app ((HomotopyCategory.quotient _ _).obj K)))
    (A : InvSystemAb.{u}) :
    Nonempty (RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A) ≅
      DerivedCategory.Q.obj (deltaComplex A)) := by
  have : QuasiIso (prefixResolutionUnit A) := prefixResolutionUnit_quasiIso A
  have : IsIso (α.app ((HomotopyCategory.quotient _ _).obj (prefixResolution A))) :=
    hcompute _ (prefixResolution_terms_mittagLeffler A)
  obtain ⟨e⟩ := termwise_limit_model_of_isIso_unit RF α (prefixResolution A)
  exact ⟨RF.mapIso (asIso (DerivedCategory.Q.map (prefixResolutionUnit A))) ≪≫
    e ≪≫ DerivedCategory.Q.mapIso (prefixResolutionLimitIso A)⟩

/-- In each degree the cohomology of the derived limit of `A` is that of `deltaComplex A`. -/
private def derivedHomologyIso {RF : DerivedCategory InvSystemAb.{u} ⥤ DerivedCategory Ab.{u}}
    {A : InvSystemAb.{u}}
    (e : RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A) ≅
      DerivedCategory.Q.obj (deltaComplex A)) (p : ℤ) :
    (DerivedCategory.homologyFunctor Ab.{u} p).obj
        (RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A)) ≅
      (deltaComplex A).homology p :=
  (DerivedCategory.homologyFunctor Ab.{u} p).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors Ab.{u} p).app (deltaComplex A)

/-- The derived limit of the morphism from `A` to `prefixResolution A` is an isomorphism on
cohomology in degree `0`, before the limit is derived. -/
private theorem isIso_homology_zero_map_prefixResolutionUnit (A : InvSystemAb.{u}) :
    IsIso ((DerivedCategory.homologyFunctor Ab.{u} 0).map (DerivedCategory.Qh.map
      (((lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategory (ComplexShape.up ℤ)).map
        ((HomotopyCategory.quotient _ _).map (prefixResolutionUnit A))))) := by
  let F : InvSystemAb.{u} ⥤ Ab.{u} := lim
  have hS := prefixProductTower_shortExact A
  have : Mono (toPrefixProductTower A) := hS.mono_f
  have : QuasiIsoAt ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (prefixResolutionUnit A)) 0 :=
    DCAG.DoubleResolution.map_shortExactResolutionUnit_quasiIsoAt_zero F _
      (hS.exact.map_of_mono_of_preservesKernel F inferInstance inferInstance)
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (quotientCompMapHomotopyCategoryQhIso F)
        (DerivedCategory.homologyFunctor Ab.{u} 0) ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (DerivedCategory.homologyFunctorFactors Ab.{u} 0)) (prefixResolutionUnit A)).2
    ((quasiIsoAt_iff_isIso_homologyMap _ 0).1 inferInstance)

/-- The transformation from the limit to its derived functor is an isomorphism on cohomology in
degree `0`. -/
private theorem isIso_homology_zero_unit
    (RF : DerivedCategory InvSystemAb.{u} ⥤ DerivedCategory Ab.{u})
    (α : (lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    (hcompute : ∀ K : CochainComplex InvSystemAb.{u} ℤ,
      (∀ i : ℤ, (K.X i ⋙ forget Ab).IsMittagLeffler) →
        IsIso (α.app ((HomotopyCategory.quotient _ _).obj K)))
    (A : InvSystemAb.{u}) :
    IsIso ((DerivedCategory.homologyFunctor Ab.{u} 0).map
      (α.app ((HomotopyCategory.singleFunctor InvSystemAb.{u} 0).obj A))) := by
  let H := DerivedCategory.homologyFunctor Ab.{u} 0
  let a : (HomotopyCategory.singleFunctor InvSystemAb.{u} 0).obj A ⟶
      (HomotopyCategory.quotient _ _).obj (prefixResolution A) :=
    (HomotopyCategory.quotient _ _).map (prefixResolutionUnit A)
  have : IsIso (H.map (DerivedCategory.Qh.map
      (((lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategory (ComplexShape.up ℤ)).map a))) :=
    isIso_homology_zero_map_prefixResolutionUnit A
  have : IsIso (α.app ((HomotopyCategory.quotient _ _).obj (prefixResolution A))) :=
    hcompute _ (prefixResolution_terms_mittagLeffler A)
  have : QuasiIso (prefixResolutionUnit A) := prefixResolutionUnit_quasiIso A
  have : IsIso (DerivedCategory.Qh.map a) :=
    (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso InvSystemAb.{u})
      (prefixResolutionUnit A)).2 inferInstance
  have : IsIso (H.map (α.app ((HomotopyCategory.singleFunctor InvSystemAb.{u} 0).obj A)) ≫
      H.map (RF.map (DerivedCategory.Qh.map a))) := by
    have hw : H.map (DerivedCategory.Qh.map
        (((lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategory (ComplexShape.up ℤ)).map a)) ≫
          H.map (α.app ((HomotopyCategory.quotient _ _).obj (prefixResolution A))) =
        H.map (α.app ((HomotopyCategory.singleFunctor InvSystemAb.{u} 0).obj A)) ≫
          H.map (RF.map (DerivedCategory.Qh.map a)) :=
      (H.map_comp _ _).symm.trans ((congrArg H.map (α.naturality a)).trans (H.map_comp _ _))
    rw [← hw]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (H.map (RF.map (DerivedCategory.Qh.map a)))

/-- The limit is the cohomology of its derived functor in degree `0`. -/
private theorem lim_iso_derived_homology_zero
    (RF : DerivedCategory InvSystemAb.{u} ⥤ DerivedCategory Ab.{u})
    (α : (lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    (hcompute : ∀ K : CochainComplex InvSystemAb.{u} ℤ,
      (∀ i : ℤ, (K.X i ⋙ forget Ab).IsMittagLeffler) →
        IsIso (α.app ((HomotopyCategory.quotient _ _).obj K))) :
    Nonempty ((lim : InvSystemAb.{u} ⥤ Ab.{u}) ≅
      DerivedCategory.singleFunctor InvSystemAb.{u} 0 ⋙ RF ⋙
        DerivedCategory.homologyFunctor Ab.{u} 0) := by
  let F : InvSystemAb.{u} ⥤ Ab.{u} := lim
  let H := DerivedCategory.homologyFunctor Ab.{u} 0
  let β := Functor.whiskerRight
    (Functor.whiskerLeft (HomotopyCategory.singleFunctor InvSystemAb.{u} 0) α) H
  have (A : InvSystemAb.{u}) : IsIso (β.app A) := isIso_homology_zero_unit RF α hcompute A
  have : IsIso β := NatIso.isIso_of_isIso_app β
  let e : HomotopyCategory.singleFunctor InvSystemAb.{u} 0 ⋙
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⋙ H ≅ F :=
    Functor.isoWhiskerRight (mapHomotopySingleIso F 0) H ≪≫
      Functor.isoWhiskerLeft F (DerivedCategory.singleFunctorCompHomologyFunctorIso Ab.{u} 0) ≪≫
        F.rightUnitor
  exact ⟨e.symm ≪≫ asIso β ≪≫
    Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQh InvSystemAb.{u} 0).symm
      (RF ⋙ H)⟩

/-- The limit has a right derived functor on the unbounded derived category, which is exact.  It is
computed by the complexes on whose terms `1 - shift` is surjective, and each complex is
quasi-isomorphic to one of these. -/
private theorem exists_isRightDerivedFunctor_lim :
    ∃ (RF : DerivedCategory InvSystemAb.{u} ⥤ DerivedCategory Ab.{u})
      (α : (lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF),
      RF.IsRightDerivedFunctor α
        (HomotopyCategory.quasiIso InvSystemAb.{u} (ComplexShape.up ℤ)) ∧
      (∀ K : CochainComplex InvSystemAb.{u} ℤ, (∀ i, Function.Surjective (delta (K.X i))) →
        IsIso (α.app ((HomotopyCategory.quotient _ _).obj K))) ∧
      (∀ K : CochainComplex InvSystemAb.{u} ℤ,
        ∃ (L : CochainComplex InvSystemAb.{u} ℤ) (f : K ⟶ L) (_ : QuasiIso f),
          ∀ i, Function.Surjective (delta (L.X i))) ∧
      ∃ (commShift : RF.CommShift ℤ),
        letI : RF.CommShift ℤ := commShift
        NatTrans.CommShift α ℤ ∧ RF.IsTriangulated := by
  obtain ⟨_, hML, _, hcompPlus⟩ := lim_hasPointwiseRightDerivedFunctor_and_computations.{u}
  let F : InvSystemAb.{u} ⥤ Ab.{u} := lim
  have hML' (X : HomotopyCategory.Plus InvSystemAb.{u})
      (hX : ∀ i : ℤ, (X.obj.as.X i ⋙ forget Ab).IsMittagLeffler) : IsIso (rlimPlusUnit.app X) :=
    hcompPlus X fun i ↦ hML _ (hX i)
  have hac (A : InvSystemAb.{u}) : F.rightAcyclic A ↔ Function.Surjective (delta A) :=
    ⟨delta_surjective_of_rightAcyclic hML' A, rightAcyclic_of_delta_surjective hML' A⟩
  obtain ⟨_, hreplace, hcompute⟩ :=
    Functor.hasRightDerivedFunctor_of_isZero_rightDerived F rlimPlus rlimPlusUnit F.rightAcyclic
      (fun A ↦ (Functor.computesRightDerived_iff_isIso_unit_of_enough_source_acyclic_objects
        F (fun A ↦ by
          obtain ⟨B, i, hi, hB⟩ := exists_mono_mittagLeffler A
          exact ⟨B, i, hi, lim_computesRightDerived_of_mittagLeffler B hB⟩)
        rlimPlus rlimPlusUnit ((HomotopyCategory.Plus.singleFunctor _ 0).obj A)).symm)
      (fun A ↦ by
        obtain ⟨B, i, hi, hB⟩ := exists_mono_mittagLeffler A
        exact ⟨B, i, hi, hML B hB⟩) 2 (isZero_homology_two_rlimPlus hML')
  let W := HomotopyCategory.quasiIso InvSystemAb.{u} (ComplexShape.up ℤ)
  let G := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let RF := G.totalRightDerived DerivedCategory.Qh W
  let α := G.totalRightDerivedUnit DerivedCategory.Qh W
  let : RF.CommShift ℤ := Functor.IsRightDerivedFunctor.commShift RF α W ℤ
  refine ⟨RF, α, inferInstance, fun K hK ↦ (hcompute RF α).1 K fun i ↦ (hac _).2 (hK i),
    fun K ↦ ?_, inferInstance, inferInstance, ?_⟩
  · obtain ⟨L, f, hf, hL⟩ := hreplace K
    exact ⟨L, f, hf, fun i ↦ (hac _).1 (hL i)⟩
  · exact DCAG.RightDerivedBoundedDimension.isTriangulated_of_acyclic_replacements F RF α
      F.rightAcyclic (fun e ↦ (NatTrans.isIso_app_iff_of_iso rlimPlusUnit
        ((HomotopyCategory.Plus.singleFunctor InvSystemAb.{u} 0).mapIso e)).1)
      (fun X Y hX hY ↦ rightAcyclic_biprod X Y hX hY) hreplace (hcompute RF α).1

/-- The limit of inverse systems of abelian groups has a right derived functor `RF` on the unbounded
derived category, which is exact.  For an inverse system `A` the complex `∏ A_n → ∏ A_n` with
differential `(x_n) ↦ (x_n - f_n(x_{n+1}))` represents `RF A`.  Its cohomology in degree `0` is the
limit, in degree `1` the cokernel of this differential, and zero above; it is zero in degree `1` if
`A` satisfies the Mittag-Leffler condition.  Each complex is quasi-isomorphic to one with terms
whose first derived limit is zero, and on such a complex `RF` is the termwise limit.  The cokernel
is the first cohomology of each right derived functor of the limit. -/
@[stacks 07KW]
theorem lim_hasRightDerivedFunctor_and_computations :
    let F : InvSystemAb.{u} ⥤ Ab.{u} := lim
    let P := product.{u}
    let δ := delta.{u}
    ∃ (RF : DerivedCategory InvSystemAb.{u} ⥤ DerivedCategory Ab.{u})
      (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
        DerivedCategory.Qh ⋙ RF),
      RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso InvSystemAb.{u} (ComplexShape.up
        ℤ)) ∧
      (∀ (A : InvSystemAb.{u}) (p : ℤ), 1 < p →
        IsZero ((DerivedCategory.homologyFunctor Ab.{u} p).obj
          (RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A)))) ∧
      (∀ A : InvSystemAb.{u}, ∃ (K : CochainComplex Ab.{u} ℤ)
          (e₀ : K.X 0 ≅ P A) (e₁ : K.X 1 ≅ P A),
        (∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (K.X i)) ∧
        e₀.inv ≫ K.d 0 1 ≫ e₁.hom = δ A ∧
        Nonempty (RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A) ≅
          DerivedCategory.Q.obj K)) ∧
      (∀ A : InvSystemAb.{u}, (A ⋙ forget Ab).IsMittagLeffler →
        IsZero ((DerivedCategory.homologyFunctor Ab.{u} 1).obj
          (RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A)))) ∧
      (∀ K : CochainComplex InvSystemAb.{u} ℤ,
        ∃ (L : CochainComplex InvSystemAb.{u} ℤ) (f : K ⟶ L) (_ : QuasiIso f),
          ∀ p : ℤ, IsZero ((DerivedCategory.homologyFunctor Ab.{u} 1).obj
            (RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj (L.X p))))) ∧
      (∀ K : CochainComplex InvSystemAb.{u} ℤ,
        (∀ p : ℤ, IsZero ((DerivedCategory.homologyFunctor Ab.{u} 1).obj
          (RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj (K.X p))))) →
        Nonempty (RF.obj (DerivedCategory.Q.obj K) ≅
          DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))) ∧
      (∀ A : InvSystemAb.{u},
        ∃ e : limit A ≅ kernel (δ A),
          ∀ n : ℕ, e.hom ≫ kernel.ι (δ A) ≫
            Pi.π (fun n : ℕ ↦ A.obj (Opposite.op n)) n =
              limit.π A (Opposite.op n)) ∧
      (∀ A : InvSystemAb.{u},
        Nonempty (((DerivedCategory.homologyFunctor Ab.{u} 1).obj
          (RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A))) ≅
            cokernel (δ A))) ∧
      (∀ A : InvSystemAb.{u},
        IsZero ((DerivedCategory.homologyFunctor Ab.{u} 1).obj
          (RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A))) →
        ∃ w : limitToProduct A ≫ δ A = 0,
          (ShortComplex.mk (limitToProduct A) (δ A) w).ShortExact) ∧
      (∀ (RF' : DerivedCategory InvSystemAb.{u} ⥤ DerivedCategory Ab.{u})
        (α' : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
          DerivedCategory.Qh ⋙ RF'),
        RF'.IsRightDerivedFunctor α'
          (HomotopyCategory.quasiIso InvSystemAb.{u} (ComplexShape.up ℤ)) →
        ∀ A : InvSystemAb.{u},
          Nonempty (((DerivedCategory.homologyFunctor Ab.{u} 1).obj
            (RF'.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A))) ≅
              cokernel (δ A))) ∧
      ∃ (commShift : RF.CommShift ℤ),
        letI : RF.CommShift ℤ := commShift
        NatTrans.CommShift α ℤ ∧ RF.IsTriangulated ∧
          Nonempty (F ≅ DerivedCategory.singleFunctor InvSystemAb.{u} 0 ⋙ RF ⋙
            DerivedCategory.homologyFunctor Ab.{u} 0) := by
  obtain ⟨RF, α, hRF, hcomp, hreplace, hshift, hα, htri⟩ := exists_isRightDerivedFunctor_lim.{u}
  have hcompML (K : CochainComplex InvSystemAb.{u} ℤ)
      (hK : ∀ i : ℤ, (K.X i ⋙ forget Ab).IsMittagLeffler) :
      IsIso (α.app ((HomotopyCategory.quotient _ _).obj K)) :=
    hcomp K fun i ↦ surjective_delta_of_isMittagLeffler _ (hK i)
  have hmodel := derived_deltaComplex_model RF α hcompML
  let e (A : InvSystemAb.{u}) :=
    derivedHomologyIso (hmodel A).some 1 ≪≫ deltaComplexHomologyOneIso A
  have h₁ (A : InvSystemAb.{u}) := (e A).isZero_iff.trans (isZero_cokernel_delta_iff A)
  refine ⟨RF, α, hRF, fun A p hp ↦ (deltaComplex_higher_vanishes A p hp).of_iso
      (derivedHomologyIso (hmodel A).some p), fun A ↦ ?_,
    fun A hA ↦ (h₁ A).2 (surjective_delta_of_isMittagLeffler A hA), fun K ↦ ?_, fun K hK ↦ ?_,
    limit_kernel_iso, fun A ↦ ⟨e A⟩, fun A hA ↦ ⟨limitToProduct_comp_delta A,
      shortExact_limitToProduct_delta A ((h₁ A).1 hA)⟩, fun RF' α' _ A ↦ ?_,
    hshift, hα, htri, lim_iso_derived_homology_zero RF α hcompML⟩
  · obtain ⟨e₀, e₁, hz, hd⟩ := deltaComplex_model_data A
    exact ⟨deltaComplex A, e₀, e₁, hz, hd, hmodel A⟩
  · obtain ⟨L, f, hf, hL⟩ := hreplace K
    exact ⟨L, f, hf, fun i ↦ (h₁ _).2 (hL i)⟩
  · have := hcomp K fun i ↦ (h₁ _).1 (hK i)
    exact termwise_limit_model_of_isIso_unit RF α K
  · exact ⟨(DerivedCategory.homologyFunctor Ab.{u} 1).mapIso
      ((Functor.rightDerivedUnique RF' RF α' α
        (HomotopyCategory.quasiIso InvSystemAb.{u} (ComplexShape.up ℤ))).app
          ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A)) ≪≫ e A⟩

/-- The first cohomology of each right derived functor of the limit is the cokernel of `1 - shift`.
-/
theorem firstDerivedLimit_iso_cokernel_of_isRightDerivedFunctor
    (RF : DerivedCategory InvSystemAb.{u} ⥤ DerivedCategory Ab.{u})
    (α : (lim : InvSystemAb.{u} ⥤ Ab.{u}).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    (hRF : RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso InvSystemAb.{u} (ComplexShape.up ℤ)))
    (A : InvSystemAb.{u}) :
    Nonempty (((DerivedCategory.homologyFunctor Ab.{u} 1).obj
      (RF.obj ((DerivedCategory.singleFunctor InvSystemAb.{u} 0).obj A))) ≅
        firstDerivedLimit A) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hAny, _⟩ :=
    lim_hasRightDerivedFunctor_and_computations.{u}
  exact hAny RF α hRF A

end Rlim

end
