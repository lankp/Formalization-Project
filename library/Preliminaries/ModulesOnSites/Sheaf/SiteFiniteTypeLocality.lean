/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SiteFiniteTypeLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceSums
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite type is a local condition

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules

universe u v w m

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {S : Cᵒᵖ ⥤ RingCat.{w}}

/-- A morphism of presheaves of modules respects linear combinations of restricted sections. -/
private theorem sum_smul_map_eq {A B : PresheafOfModules.{m} S} (φ : A ⟶ B) {U Z : C}
    (f : Z ⟶ U) {n : ℕ} (s : Fin n → A.obj (op U)) (a : Fin n → S.obj (op Z))
    (z : A.obj (op Z)) (ha : ∑ i, a i • A.restrictₛₗ f.op (s i) = z) :
    ∑ i, a i • B.restrictₛₗ f.op (φ.app (op U) (s i)) = φ.app (op Z) z := by
  have h := congrArg (fun y ↦ φ.app (op Z) y) ha
  simp only [map_sum, map_smul] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
  exact congrArg (fun y ↦ a i • y) (PresheafOfModules.naturality_apply φ f.op (s i)).symm

/-- A locally surjective morphism takes a generating family to a generating family. -/
theorem generates_of_locallySurjective {A B : PresheafOfModules.{m} S} (φ : A ⟶ B)
    (hφ : ∀ (V : C) (x : B.obj (op V)), ∃ T : Sieve V, T ∈ J V ∧
      ∀ (W : C) (g : W ⟶ V), T g →
        ∃ y : A.obj (op W), φ.app (op W) y = B.restrictₛₗ g.op x)
    {U : C} {n : ℕ} (s : Fin n → A.obj (op U))
    (hs : PresheafOfModules.Generates J A s) :
    PresheafOfModules.Generates J B (fun j ↦ φ.app (op U) (s j)) := by
  intro V f x
  obtain ⟨T₀, hT₀, hT₀img⟩ := hφ V x
  refine exists_cover_comb_of_bind _ f x hT₀ ?_
  intro W g hg
  obtain ⟨y, hy⟩ := hT₀img W g hg
  obtain ⟨T, hT, hTgen⟩ := hs W (g ≫ f) y
  refine ⟨T, hT, fun Z k hk ↦ ?_⟩
  obtain ⟨a, ha⟩ := hTgen Z k hk
  refine ⟨a, ?_⟩
  rw [Category.assoc]
  exact (sum_smul_map_eq φ _ s a _ ha).trans
    ((PresheafOfModules.naturality_apply φ k.op y).trans
      ((congrArg (B.restrictₛₗ k.op) hy).trans (restrict_restrict g k x)))

/-- The target of a locally surjective morphism from a presheaf of finite type is of finite type. -/
theorem isFiniteType_of_locallySurjective {A B : PresheafOfModules.{m} S} (φ : A ⟶ B)
    (hφ : ∀ (V : C) (x : B.obj (op V)), ∃ T : Sieve V, T ∈ J V ∧
      ∀ (W : C) (g : W ⟶ V), T g →
        ∃ y : A.obj (op W), φ.app (op W) y = B.restrictₛₗ g.op x)
    (hA : PresheafOfModules.IsFiniteType J A) :
    PresheafOfModules.IsFiniteType J B := by
  obtain ⟨I, U, hU, hgen⟩ := hA.exists_generators
  refine ⟨I, U, hU, fun i ↦ ?_⟩
  obtain ⟨n, s, hs⟩ := hgen i
  exact ⟨n, fun j ↦ φ.app (op (U i)) (s j), generates_of_locallySurjective φ hφ s hs⟩

/-- A presheaf of modules whose sections lie locally in a submodule of finite type is of finite
type. -/
theorem isFiniteType_of_locallyMem {M : PresheafOfModules.{m} S} (N : M.Submodule)
    (hloc : ∀ (V : C) (x : M.obj (op V)), ∃ T : Sieve V, T ∈ J V ∧
      ∀ (W : C) (g : W ⟶ V), T g → M.restrictₛₗ g.op x ∈ N.obj (op W))
    (hN : PresheafOfModules.IsFiniteType J N.toPresheafOfModules) :
    PresheafOfModules.IsFiniteType J M :=
  isFiniteType_of_locallySurjective N.ι
    (fun V x ↦ by
      obtain ⟨T, hT, hmem⟩ := hloc V x
      exact ⟨T, hT, fun W g hg ↦ ⟨⟨_, hmem W g hg⟩, rfl⟩⟩) hN

/-- The image of a morphism of presheaves of modules. -/
noncomputable def imageSubmodule {A B : PresheafOfModules.{m} S} (φ : A ⟶ B) : B.Submodule where
  obj X := LinearMap.range (φ.app X).hom
  map {X Y} f := by
    rintro y ⟨z, rfl⟩
    exact ⟨A.map f z, PresheafOfModules.naturality_apply φ f z⟩

/-- The images of generators generate the image. -/
theorem generates_imageSubmodule {A B : PresheafOfModules.{m} S} (φ : A ⟶ B)
    {U : C} {n : ℕ} (s : Fin n → A.obj (op U))
    (hs : PresheafOfModules.Generates J A s) :
    PresheafOfModules.Generates J (imageSubmodule φ).toPresheafOfModules
      (fun j ↦ ⟨φ.app (op U) (s j), ⟨s j, rfl⟩⟩) := by
  refine generates_submodule _ _ ?_
  intro V f t
  obtain ⟨z, hz⟩ := t.2
  obtain ⟨T, hT, hTgen⟩ := hs V f z
  refine ⟨T, hT, fun W g hg ↦ ?_⟩
  obtain ⟨a, ha⟩ := hTgen W g hg
  refine ⟨a, ?_⟩
  exact (sum_smul_map_eq φ _ s a _ ha).trans
    ((PresheafOfModules.naturality_apply φ g.op z).trans (congrArg (B.restrictₛₗ g.op) hz))

/-- The image of a presheaf of modules of finite type is of finite type. -/
theorem isFiniteType_imageSubmodule {A B : PresheafOfModules.{m} S} (φ : A ⟶ B)
    (hA : PresheafOfModules.IsFiniteType J A) :
    PresheafOfModules.IsFiniteType J (imageSubmodule φ).toPresheafOfModules := by
  obtain ⟨I, U, hU, hgen⟩ := hA.exists_generators
  refine ⟨I, U, hU, fun i ↦ ?_⟩
  obtain ⟨n, s, hs⟩ := hgen i
  exact ⟨n, _, generates_imageSubmodule φ s hs⟩

/-- The relations among restrictions of sections depend on the composed arrow only. -/
private theorem relations_ker_eq_of_eq {Q : PresheafOfModules.{m} S} {U : C} {n : ℕ}
    (t : Fin n → Q.obj (op U)) {Y V : C} {g : V ⟶ U} {a : Y ⟶ V} {b : Y ⟶ U}
    (hab : a ≫ g = b) :
    LinearMap.ker (Fintype.linearCombination (S.obj (op Y))
        (fun j ↦ Q.restrictₛₗ a.op (Q.restrictₛₗ g.op (t j)))) =
      LinearMap.ker (Fintype.linearCombination (S.obj (op Y))
        (fun j ↦ Q.restrictₛₗ b.op (t j))) := by
  congr 1
  congr 1
  funext j
  rw [restrict_restrict g a (t j), hab]

/-- A relation among the restrictions along `g`, as one among the sections. -/
private def relCast {Q : PresheafOfModules.{m} S} {U : C} {n : ℕ}
    (t : Fin n → Q.obj (op U)) {V : C} (g : V ⟶ U) (Z : Over V)
    (z : (PresheafOfModules.relations Q (fun j ↦ Q.restrictₛₗ g.op (t j))).obj (op Z)) :
    (PresheafOfModules.relations Q t).obj (op ((Over.map g).obj Z)) :=
  ⟨z.val, relations_ker_eq_of_eq t (g := g) (a := Z.hom) (b := Z.hom ≫ g) rfl ▸ z.2⟩

/-- A relation among the sections, as one among their restrictions along `g`. -/
private def relCastSymm {Q : PresheafOfModules.{m} S} {U : C} {n : ℕ}
    (t : Fin n → Q.obj (op U)) {V : C} (g : V ⟶ U) (Y : Over U) (a : Y.left ⟶ V)
    (hab : a ≫ g = Y.hom) (z : (PresheafOfModules.relations Q t).obj (op Y)) :
    (PresheafOfModules.relations Q
      (fun j ↦ Q.restrictₛₗ g.op (t j))).obj (op (Over.mk a)) :=
  ⟨z.val, (relations_ker_eq_of_eq t (g := g) (a := a) hab).symm ▸ z.2⟩

/-- The coefficients of a linear combination of relations. -/
theorem relations_comb_val {M : PresheafOfModules.{m} S} {U : C} {n : ℕ}
    (s : Fin n → M.obj (op U)) {X Y : (Over U)ᵒᵖ} (φ : X ⟶ Y) {q : ℕ}
    (b : Fin q → S.obj (op Y.unop.left))
    (z : Fin q → (PresheafOfModules.relations M s).obj X) (j : Fin n) :
    (∑ l, b l • (PresheafOfModules.relations M s).restrictₛₗ φ (z l)).val j
      = ∑ l, b l * ConcreteCategory.hom (S.map φ.unop.left.op) ((z l).val j) := by
  rw [relations_coe_sum]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg (fun y ↦ b l * y)
    (relations_coe_restrict s φ (z l) j)

/-- Generators of the relations among the restrictions along `g` generate the relations among the
sections. -/
private theorem generates_relations_overMap (Q : PresheafOfModules.{m} S) {U : C} {n : ℕ}
    (t : Fin n → Q.obj (op U)) {V : C} (g : V ⟶ U) {Z : Over V} {q : ℕ}
    (c : Fin q → (PresheafOfModules.relations Q
      (fun j ↦ Q.restrictₛₗ g.op (t j))).obj (op Z))
    (hc : PresheafOfModules.Generates (J.over V)
      (PresheafOfModules.relations Q (fun j ↦ Q.restrictₛₗ g.op (t j))) c) :
    PresheafOfModules.Generates (J.over U) (PresheafOfModules.relations Q t)
      (fun k ↦ relCast t g Z (c k)) := by
  intro Y f x
  have hYV : (f.left ≫ Z.hom) ≫ g = Y.hom := by simpa using Over.w f
  obtain ⟨T, hT, hTgen⟩ := hc (Over.mk (f.left ≫ Z.hom)) (Over.homMk f.left)
    (relCastSymm t g Y (f.left ≫ Z.hom) hYV x)
  refine ⟨(Sieve.overEquiv Y).symm (Sieve.overEquiv (Over.mk (f.left ≫ Z.hom)) T),
    J.overEquiv_symm_mem_over Y _ ((J.mem_over_iff T).mp hT), ?_⟩
  intro Y'' h hh
  rw [Sieve.overEquiv_symm_iff, Sieve.overEquiv_iff] at hh
  obtain ⟨a, ha⟩ := hTgen _ _ hh
  refine ⟨a, Subtype.ext (funext fun j ↦ ?_)⟩
  have h1 := Eq.trans (relations_comb_val (fun j ↦ Q.restrictₛₗ g.op (t j)) _ a c j).symm
    (Eq.trans (congrArg (fun z ↦ z.val j) ha)
      (relations_coe_restrict (fun j ↦ Q.restrictₛₗ g.op (t j)) _ _ j))
  exact Eq.trans (relations_comb_val t (h ≫ f).op a _ j)
    (Eq.trans h1 (relations_coe_restrict t h.op x j).symm)

/-- If the relations among the restrictions of sections to each member of a covering are of finite
type, then so are the relations among the sections. -/
@[ega "0 5.3.1" "Locality of condition b)"]
theorem isFiniteType_relations_of_cover (Q : PresheafOfModules.{m} S) {U : C} {n : ℕ}
    (t : Fin n → Q.obj (op U)) {S₀ : Sieve U} (hS₀ : S₀ ∈ J U)
    (h : ∀ ⦃V : C⦄ (g : V ⟶ U), S₀ g →
      PresheafOfModules.IsFiniteType (J.over V)
        (PresheafOfModules.relations Q (fun j ↦ Q.restrictₛₗ g.op (t j)))) :
    PresheafOfModules.IsFiniteType (J.over U) (PresheafOfModules.relations Q t) := by
  classical
  choose Ii Zc hZc hgen using fun (V : C) (g : V ⟶ U) (hg : S₀ g) ↦ (h g hg).exists_generators
  refine isFiniteType_presheaf_of_coversTop
    (J := J.over U)
    (fun j : Σ p : Σ V : C, {g : V ⟶ U // S₀.arrows g}, Ii p.1 p.2.1 p.2.2 ↦
      (Over.map j.1.2.1).obj (Zc j.1.1 j.1.2.1 j.1.2.2 j.2)) ?_ ?_
  · intro Y
    rw [J.mem_over_iff]
    apply J.transitive (J.pullback_stable Y.hom hS₀)
    intro Y₁ k hk
    have hk' : S₀ (k ≫ Y.hom) := hk
    have hcov := (J.mem_over_iff _).mp (hZc Y₁ (k ≫ Y.hom) hk' (Over.mk (𝟙 Y₁)))
    apply J.superset_covering ?_ hcov
    intro Y₂ m hm
    rw [Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff] at hm
    obtain ⟨i, ⟨θ⟩⟩ := hm
    rw [Sieve.pullback_apply, Sieve.overEquiv_iff, Sieve.mem_ofObjects_iff]
    refine ⟨⟨⟨Y₁, ⟨k ≫ Y.hom, hk'⟩⟩, i⟩, ⟨Over.homMk θ.left ?_⟩⟩
    have hθ := Over.w θ
    dsimp at hθ ⊢
    rw [← Category.assoc, hθ]
    simp
  · rintro ⟨⟨V, g, hg⟩, i⟩
    obtain ⟨q, c, hc⟩ := hgen V g hg i
    exact ⟨q, _, generates_relations_overMap Q t g c hc⟩

end DCAG.SheafOfModules
