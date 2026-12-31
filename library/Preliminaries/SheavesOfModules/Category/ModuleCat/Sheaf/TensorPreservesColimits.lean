/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPreservesColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Colimit.TensorProduct
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

/-!
# Tensor products of sheaves of modules commute with colimits

## Main definitions

* `DCAG.SheafOfModules.TensorColimits.tensorSheafificationIsoGeneral`: the tensor product with `F`
  commutes with sheafification.

## Main results

* `DCAG.SheafOfModules.TensorColimits.TensorLocalization.W_whiskerRight`: if `f` is locally
  bijective, then so is `f ⊗ X`.
* `DCAG.SheafOfModules.TensorColimits.tensorLeft_preservesColimits`: the functor `F ⊗ -` on sheaves
  of modules preserves colimits.

## References

* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open PresheafOfModules (tensorObj tensorHom)

universe u v w z a

namespace DCAG.SheafOfModules.TensorColimits

attribute [local implicit_reducible] tensorObj tensorHom

namespace TensorLocalization
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

/-- A morphism lies in the sieve of the equality of `x` and `0` if and only if the restriction of
`x` is zero. -/
private lemma mem_equalizerSieve_zero_iff {F : Cᵒᵖ ⥤ AddCommGrpCat.{z}} {V : C}
    (x : ToType (F.obj (.op V))) {W : C} (ψ : W ⟶ V) :
    (Presheaf.equalizerSieve (F := F) (X := .op V) x 0).arrows ψ ↔
      ConcreteCategory.hom (F.map ψ.op) x = 0 :=
  ⟨fun h ↦ h.trans (map_zero _), fun h ↦ h.trans (map_zero _).symm⟩

/-- If `f` is locally surjective, then so is `f ⊗ X`. -/
theorem W_whiskerRight_isLocallySurjective
    {A B : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat)} (f : A ⟶ B)
    (X : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat))
    (hf : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f)) :
    Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map
        (tensorHom (O := 𝒪) f (𝟙 X))) := by
  have simple : ∀ {U : C} (b : B.obj (.op U)) (x : X.obj (.op U)),
      Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map f) b ≤
        Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map (tensorHom (O := 𝒪) f (𝟙 X)))
          (b ⊗ₜ[𝒪.obj (.op U)] x) := by
    intro U b x V φ ⟨a, ha⟩
    refine ⟨a ⊗ₜ[𝒪.obj (.op V)] (X.map φ.op).hom x, ?_⟩
    change (ConcreteCategory.hom (f.app (.op V))) a ⊗ₜ[𝒪.obj (.op V)]
          (ConcreteCategory.hom (X.map φ.op)) x
        = (ConcreteCategory.hom (B.map φ.op)) b ⊗ₜ[𝒪.obj (.op V)]
          (ConcreteCategory.hom (X.map φ.op)) x
    exact congrArg
      (fun t ↦ t ⊗ₜ[𝒪.obj (.op V)] (ConcreteCategory.hom (X.map φ.op)) x) ha
  constructor
  intro U t
  change Presheaf.imageSieve ((PresheafOfModules.toPresheaf _).map
    (tensorHom (O := 𝒪) f (𝟙 X))) t ∈ J U
  induction t using TensorProduct.inductionOn with
  | tmul b x =>
    exact J.superset_covering (simple b x) (hf.imageSieve_mem b)
  | add s t hs ht =>
    refine J.superset_covering ?_ (J.intersection_covering hs ht)
    rintro V φ ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    refine ⟨a + c, ?_⟩
    rw [map_add, ha, hc]
    exact (map_add _ _ _).symm

/-- If the restriction of `k` is zero, then so is that of `k ⊗ y`. -/
theorem restrict_tmul_ker_eq_zero
    {A : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat)}
    (X : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat))
    {V : C} (k : A.obj (.op V)) (y : X.obj (.op V)) {W : C} (ψ : W ⟶ V)
    (hψ : (ConcreteCategory.hom (A.map ψ.op)) k = 0) :
    ((tensorObj (O := 𝒪) A X).map ψ.op).hom (k ⊗ₜ[𝒪.obj (.op V)] y) = 0 := by
  change (ConcreteCategory.hom (A.map ψ.op)) k ⊗ₜ[𝒪.obj (.op W)]
      (ConcreteCategory.hom (X.map ψ.op)) y = 0
  rw [hψ, TensorProduct.zero_tmul]

/-- Let `f` be locally injective.  If `f k = 0`, then `k ⊗ y` is locally zero. -/
theorem c3_single
    {A B : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat)} (f : A ⟶ B)
    (X : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat))
    (hinj : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f))
    {V : C} (k : A.obj (.op V)) (y : X.obj (.op V))
    (hk : (f.app (.op V)).hom k = 0) :
    Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj
        (tensorObj (O := 𝒪) A X))
      (X := .op V)
      (k ⊗ₜ[𝒪.obj (.op V)] y) 0 ∈ J V := by
  have hcov : Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj A) (X := .op V)
      k 0 ∈ J V := by
    apply Presheaf.IsLocallyInjective.equalizerSieve_mem
      (φ := (PresheafOfModules.toPresheaf _).map f)
    change (f.app (.op V)).hom k = (f.app (.op V)).hom 0
    rw [hk, map_zero]
  refine J.superset_covering ?_ hcov
  intro W ψ hψ
  exact (mem_equalizerSieve_zero_iff _ ψ).mpr
    (restrict_tmul_ker_eq_zero 𝒪 X k y ψ ((mem_equalizerSieve_zero_iff _ ψ).mp hψ))

/-- The sum of two sections of `A ⊗ X` that are locally zero is locally zero. -/
theorem eq_sieve_add
    {A : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat)}
    (X : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat))
    {V : C} (u v : (tensorObj (O := 𝒪) A X).obj (.op V))
    (hu : Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj
        (tensorObj (O := 𝒪) A X)) (X := .op V)
      u 0 ∈ J V)
    (hv : Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj
        (tensorObj (O := 𝒪) A X)) (X := .op V)
      v 0 ∈ J V) :
    Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj
        (tensorObj (O := 𝒪) A X)) (X := .op V)
      (u + v) 0 ∈ J V := by
  refine J.superset_covering ?_ (J.intersection_covering hu hv)
  intro W ψ ⟨h1, h2⟩
  have e1 := (mem_equalizerSieve_zero_iff _ ψ).mp h1
  have e2 := (mem_equalizerSieve_zero_iff _ ψ).mp h2
  refine (mem_equalizerSieve_zero_iff _ ψ).mpr ?_
  calc (ConcreteCategory.hom
        (((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj
          (tensorObj (O := 𝒪) A X)).map ψ.op)) (u + v)
      = _ + _ := map_add _ u v
    _ = (0 : _) + 0 := congrArg₂ (· + ·) e1 e2
    _ = 0 := add_zero 0

/-- Let `f` be locally injective.  A finite sum of tensors `k ⊗ y` with `f k = 0` is locally zero.
-/
theorem c3_sum
    {A B : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat)} (f : A ⟶ B)
    (X : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat))
    (hinj : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f))
    {V : C} (S : Finset (A.obj (.op V) × X.obj (.op V)))
    (hS : ∀ p ∈ S, (f.app (.op V)).hom p.1 = 0) :
    Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj
        (tensorObj (O := 𝒪) A X)) (X := .op V)
      (∑ p ∈ S, p.1 ⊗ₜ[𝒪.obj (.op V)] p.2) 0 ∈ J V := by
  classical
  induction S using Finset.induction with
  | empty =>
    refine J.superset_covering (fun W ψ _ ↦ ?_) (J.top_mem V)
    exact (mem_equalizerSieve_zero_iff _ ψ).mpr (map_zero _)
  | insert a s ha ih =>
    have hsplit : ∑ p ∈ insert a s, p.1 ⊗ₜ[𝒪.obj (.op V)] p.2
        = a.1 ⊗ₜ[𝒪.obj (.op V)] a.2 + ∑ p ∈ s, p.1 ⊗ₜ[𝒪.obj (.op V)] p.2 :=
      Finset.sum_insert ha
    refine Eq.mpr (congrArg (fun t ↦ Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj
        (tensorObj (O := 𝒪) A X))
      (X := .op V) t 0 ∈ J V) hsplit) ?_
    exact eq_sieve_add 𝒪 X _ _
      (c3_single 𝒪 f X hinj a.1 a.2 (hS a (Finset.mem_insert_self a s)))
      (ih (fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)))

/-- An element that `f ⊗ X` annihilates is a sum of tensors `k ⊗ y` with `f k = 0`. -/
private theorem exists_eq_sum_tmul_of_rTensor_rangeRestrict_eq_zero {R : Type w} [CommRing R]
    {A B X : Type z} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X]
    [Module R A] [Module R B] [Module R X] (f : A →ₗ[R] B) (t : TensorProduct R A X)
    (ht : LinearMap.rTensor X f.rangeRestrict t = 0) :
    ∃ S : Finset (A × X), (∀ p ∈ S, f p.1 = 0) ∧ t = ∑ p ∈ S, p.1 ⊗ₜ[R] p.2 := by
  classical
  obtain ⟨w, rfl⟩ := (rTensor_exact X (LinearMap.exact_subtype_ker_map f.rangeRestrict)
    f.surjective_rangeRestrict t).1 ht
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset w
  refine ⟨S.map ⟨fun p ↦ (p.1.1, p.2), fun p q h ↦ ?_⟩, fun p hp ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext h₁) h₂
  · obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hp
    exact congrArg Subtype.val q.1.2
  · rw [map_sum, Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ ↦ LinearMap.rTensor_tmul _ _ _ _

/-- If `f ⊗ X` annihilates a sum of tensors, then after restriction the sum is one of tensors `k ⊗
y` with `f k = 0`. -/
theorem sum_tmul_restrict_ker_decomp
    {RU RV : Type w} [CommRing RU] [CommRing RV] (ρ : RU →+* RV)
    {AU BU XU AV BV XV : Type z}
    [AddCommGroup AU] [AddCommGroup BU] [AddCommGroup XU]
    [AddCommGroup AV] [AddCommGroup BV] [AddCommGroup XV]
    [Module RU AU] [Module RU BU] [Module RU XU]
    [Module RV AV] [Module RV BV] [Module RV XV]
    (fU : AU →ₗ[RU] BU) (fV : AV →ₗ[RV] BV)
    (rA : AU →ₛₗ[ρ] AV) (rB : BU →ₛₗ[ρ] BV) (rX : XU →ₛₗ[ρ] XV)
    (hnat : ∀ a, rB (fU a) = fV (rA a))
    {ι : Type z} [Fintype ι] (a : ι → AU) (x : ι → XU)
    (P : Submodule RU BU)
    (hmemP : ∀ i, fU (a i) ∈ P)
    (hsum0 : ∑ i, (⟨fU (a i), hmemP i⟩ : ↥P) ⊗ₜ[RU] x i = 0)
    (hlift : ∀ b : ↥P, rB b ∈ LinearMap.range fV) :
    ∃ S : Finset (AV × XV), (∀ p ∈ S, fV p.1 = 0) ∧
      ∑ i, (rA (a i)) ⊗ₜ[RV] (rX (x i)) = ∑ p ∈ S, p.1 ⊗ₜ[RV] p.2 := by
  classical
  let σ : ↥P →ₛₗ[ρ] ↥(LinearMap.range fV) :=
    { toFun := fun b ↦ ⟨rB b, hlift b⟩
      map_add' := by intro b c; apply Subtype.ext; simp [map_add]
      map_smul' := by intro r b; apply Subtype.ext; simp [map_smulₛₗ] }
  let Φ := TensorProduct.map σ rX
  have hΦ0 : Φ (∑ i, (⟨fU (a i), hmemP i⟩ : ↥P) ⊗ₜ[RU] x i) = 0 := by
    rw [hsum0, map_zero]
  have hΦval : Φ (∑ i, (⟨fU (a i), hmemP i⟩ : ↥P) ⊗ₜ[RU] x i)
      = ∑ i, (fV.rangeRestrict (rA (a i))) ⊗ₜ[RV] (rX (x i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ⊗ₜ[RV] rX (x i)) (Subtype.ext (hnat (a i)))
  have hzero : ∑ i, (fV.rangeRestrict (rA (a i))) ⊗ₜ[RV] (rX (x i)) = 0 := by
    rw [← hΦval, hΦ0]
  refine exists_eq_sum_tmul_of_rTensor_rangeRestrict_eq_zero fV _ ?_
  rw [map_sum]
  exact hzero

/-- A finite intersection of covering sieves is covering. -/
theorem iInf_finset_covering {U : C} {β : Type z} (s : Finset β) (Gs : β → Sieve U)
    (hGs : ∀ b ∈ s, Gs b ∈ J U) : (⨅ b ∈ s, Gs b) ∈ J U := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.iInf_insert]
    exact J.intersection_covering (hGs b (Finset.mem_insert_self b s))
      (ih (fun x hx ↦ hGs x (Finset.mem_insert_of_mem hx)))

variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]

/-- If a sum of tensors `b i ⊗ x i` is zero, then it is zero already in `N ⊗ X`, for a finitely
generated submodule `N` that contains the `b i`. -/
private theorem exists_fg_sum_tmul_eq_zero {R : Type w} [CommRing R] {B X : Type z}
    [AddCommGroup B] [AddCommGroup X] [Module R B] [Module R X] {ι : Type*} [Fintype ι]
    (b : ι → B) (x : ι → X) (h : ∑ i, b i ⊗ₜ[R] x i = 0) :
    ∃ N : Submodule R B, N.FG ∧ ∃ hb : ∀ i, b i ∈ N, ∑ i, (⟨b i, hb i⟩ : N) ⊗ₜ[R] x i = 0 := by
  let N₀ := Submodule.span R (Set.range b)
  have hb (i) : b i ∈ N₀ := Submodule.subset_span (Set.mem_range_self i)
  have h₀ : LinearMap.rTensor X N₀.subtype (∑ i, (⟨b i, hb i⟩ : N₀) ⊗ₜ[R] x i) =
      LinearMap.rTensor X N₀.subtype 0 := by
    rw [map_sum, map_zero]
    exact h
  obtain ⟨N, hN, hle, hN'⟩ :=
    (Submodule.fg_span (Set.finite_range b)).exists_rTensor_fg_inclusion_eq h₀
  refine ⟨N, hN, fun i ↦ hle (hb i), ?_⟩
  rw [map_sum, map_zero] at hN'
  exact hN'

omit [J.WEqualsLocallyBijective AddCommGrpCat.{z}] in
/-- The restrictions of the elements of a finitely generated submodule lie locally in the image of a
locally surjective morphism. -/
private theorem exists_covering_restrict_mem_range
    {A B : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat)} (f : A ⟶ B)
    (hf : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f))
    (U : C) (N : Submodule (𝒪.obj (.op U)) (B.obj (.op U))) (hN : N.FG) :
    ∃ G ∈ J U, ∀ ⦃V : C⦄ (ψ : V ⟶ U), G.arrows ψ → ∀ b : N,
      (B.restrictₛₗ ψ.op) (b : B.obj (.op U)) ∈ LinearMap.range (f.app (.op V)).hom := by
  classical
  obtain ⟨gens, rfl⟩ := hN
  refine ⟨⨅ g ∈ gens, Presheaf.imageSieve
    ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f) g,
    iInf_finset_covering gens _ fun g _ ↦ hf.imageSieve_mem g, fun V ψ hψ ⟨b, hb⟩ ↦ ?_⟩
  change (B.map ψ.op).hom b ∈ _
  induction hb using Submodule.span_induction with
  | mem g hg => exact (iInf_le_of_le (ι := B.obj (.op U)) g (iInf_le_of_le hg le_rfl) :
      _ ≤ Presheaf.imageSieve
        ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f) g) _ hψ
  | zero => rw [map_zero]; exact zero_mem _
  | add u v hu hv ihu ihv => rw [map_add]; exact add_mem ihu ihv
  | smul r u hu ihu => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ ihu

/-- If `f ⊗ X` annihilates a sum of tensors, then the sum is locally one of tensors `k ⊗ y` with `f
k = 0`. -/
theorem exists_locally_ker_decomp
    {A B : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat)} (f : A ⟶ B)
    (X : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat))
    (hf : J.W ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f))
    (U : C) (z : (tensorObj (O := 𝒪) A X).obj (.op U))
    (hz : ((tensorHom (O := 𝒪) f (𝟙 X)).app (.op U)).hom z = 0) :
    ∃ G : Sieve U, G ∈ J U ∧
      ∀ ⦃V : C⦄ (ψ : V ⟶ U), G.arrows ψ →
        ∃ S : Finset (A.obj (.op V) × X.obj (.op V)),
          (∀ p ∈ S, (f.app (.op V)).hom p.1 = 0) ∧
          ((tensorObj (O := 𝒪) A X).map ψ.op).hom z = ∑ p ∈ S, p.1 ⊗ₜ[𝒪.obj (.op V)] p.2 := by
  obtain ⟨S₀, hS₀⟩ := TensorProduct.exists_finset z
  have hzsum : z = ∑ i : S₀, i.1.1 ⊗ₜ[𝒪.obj (.op U)] i.1.2 :=
    hS₀.trans (Finset.sum_coe_sort S₀ (fun p ↦ p.1 ⊗ₜ[𝒪.obj (.op U)] p.2)).symm
  have hzero : ∑ i : S₀, (f.app (.op U)).hom i.1.1 ⊗ₜ[𝒪.obj (.op U)] i.1.2 = 0 := by
    rw [hzsum, map_sum] at hz
    exact hz
  obtain ⟨N, hN, hmem, hsum⟩ := exists_fg_sum_tmul_eq_zero _ _ hzero
  obtain ⟨G, hG, hlift⟩ := exists_covering_restrict_mem_range 𝒪 f hf.isLocallySurjective U N hN
  refine ⟨G, hG, fun V ψ hψ ↦ ?_⟩
  obtain ⟨S, hS, hSsum⟩ := sum_tmul_restrict_ker_decomp
    (ρ := ((𝒪 ⋙ forget₂ CommRingCat RingCat).map ψ.op).hom)
    (fU := (f.app (.op U)).hom) (fV := (f.app (.op V)).hom)
    (rA := A.restrictₛₗ ψ.op) (rB := B.restrictₛₗ ψ.op) (rX := X.restrictₛₗ ψ.op)
    (hnat := fun a ↦ (PresheafOfModules.naturality_apply f ψ.op a).symm)
    (P := N) (hmemP := hmem) (hsum0 := hsum) (hlift := hlift ψ hψ)
  refine ⟨S, hS, ?_⟩
  rw [hzsum, map_sum]
  exact hSsum

/-- If `f` is locally bijective, then every section that `f ⊗ X` annihilates is locally zero. -/
theorem equalizerSieve_zero_mem_of_whiskerRight_eq_zero
    {A B : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat)} (f : A ⟶ B)
    (X : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat))
    (hf : J.W ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f))
    (hinj : Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f))
    (U : C) (z : (tensorObj (O := 𝒪) A X).obj (.op U))
    (hz : ((tensorHom (O := 𝒪) f (𝟙 X)).app (.op U)).hom z = 0) :
    Presheaf.equalizerSieve
      (F := (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj
        (tensorObj (O := 𝒪) A X)) (X := .op U)
      z 0 ∈ J U := by
  obtain ⟨G, hG, hGdec⟩ := exists_locally_ker_decomp 𝒪 f X hf U z hz
  apply J.transitive hG
  intro V ψ hψ
  obtain ⟨S, hSker, hSdec⟩ := hGdec ψ hψ
  refine J.superset_covering ?_ (c3_sum 𝒪 f X hinj S hSker)
  intro W φ hφ
  have hφ' := (mem_equalizerSieve_zero_iff _ φ).mp hφ
  refine (mem_equalizerSieve_zero_iff _ (φ ≫ ψ)).mpr ?_
  exact (PresheafOfModules.map_comp_apply (tensorObj (O := 𝒪) A X) ψ.op φ.op z).trans
    ((congrArg (fun t ↦ ((tensorObj (O := 𝒪) A X).map φ.op).hom t) hSdec).trans hφ')

/-- If `f` is locally bijective, then `f ⊗ X` is locally injective. -/
theorem W_whiskerRight_isLocallyInjective_of_W
    {A B : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat)} (f : A ⟶ B)
    (X : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat))
    (hf : J.W ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f)) :
    Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map
        (tensorHom (O := 𝒪) f (𝟙 X))) := by
  have hinj := hf.isLocallyInjective
  apply Presheaf.IsLocallyInjective.mk
  intro U z₁ z₂ hz
  have hzeq : Presheaf.equalizerSieve z₁ z₂
      = Presheaf.equalizerSieve
          (F := (PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj
            (tensorObj (O := 𝒪) A X)) (X := U)
          (z₁ - z₂) 0 := by
    apply Sieve.ext
    intro W ψ
    rw [Presheaf.equalizerSieve_apply, Presheaf.equalizerSieve_apply]
    constructor
    · intro h
      rw [map_sub, map_zero, sub_eq_zero]; exact h
    · intro h
      rw [map_sub, map_zero, sub_eq_zero] at h; exact h
  rw [hzeq]
  have hz' : ((tensorHom (O := 𝒪) f (𝟙 X)).app U).hom (z₁ - z₂) = 0 :=
    (map_sub ((tensorHom (O := 𝒪) f (𝟙 X)).app U).hom z₁ z₂).trans
      (sub_eq_zero_of_eq
        (show ((tensorHom (O := 𝒪) f (𝟙 X)).app U).hom z₁ =
          ((tensorHom (O := 𝒪) f (𝟙 X)).app U).hom z₂ from hz))
  exact equalizerSieve_zero_mem_of_whiskerRight_eq_zero 𝒪 f X hf hinj (Opposite.unop U)
    (z₁ - z₂) (by simpa using hz')

/-- If `f` is locally bijective, then so is `f ⊗ X`. -/
theorem W_whiskerRight
    {A B : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat)} (f : A ⟶ B)
    (X : PresheafOfModules.{z} (𝒪 ⋙ forget₂ CommRingCat RingCat))
    (hf : J.W ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map f)) :
    J.W ((PresheafOfModules.toPresheaf (𝒪 ⋙ forget₂ CommRingCat RingCat)).map
      (tensorHom (O := 𝒪) f (𝟙 X))) := by
  have := W_whiskerRight_isLocallyInjective_of_W 𝒪 f X hf
  have := W_whiskerRight_isLocallySurjective 𝒪 f X hf.isLocallySurjective
  exact J.W_of_isLocallyBijective _

end TensorLocalization

open scoped TensorProduct
open Opposite

/-- The functor `N ↦ M ⊗ N` on modules in a universe independent of the ring. -/
noncomputable def moduleTensorLeft {R : Type w} [CommRing R] (M : ModuleCat.{z} R) :
    ModuleCat.{z} R ⥤ ModuleCat.{z} R where
  obj N := ModuleCat.of R (M ⊗[R] N)
  map f := ModuleCat.ofHom (TensorProduct.map LinearMap.id f.hom)
  map_id N := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intros
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intros
    rfl

/-- The bijection `Hom(M ⊗ N, P) ≅ Hom(N, Hom(M, P))`. -/
noncomputable def moduleTensorHomEquiv {R : Type w} [CommRing R] (M N P : ModuleCat.{z} R) :
    ((moduleTensorLeft M).obj N ⟶ P) ≃
      (N ⟶ ((linearCoyoneda R (ModuleCat.{z} R)).obj (op M)).obj P) where
  toFun f := ModuleCat.ofHom₂ (TensorProduct.curry f.hom).flip
  invFun f := ModuleCat.ofHom (TensorProduct.lift f.hom₂.flip)
  left_inv f := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intros
    rfl
  right_inv f := by
    ext x y
    rfl

/-- The functor `M ⊗ -` is left adjoint to `Hom(M, -)`. -/
noncomputable def moduleTensorAdjunction {R : Type w} [CommRing R] (M : ModuleCat.{z} R) :
    moduleTensorLeft M ⊣ (linearCoyoneda R (ModuleCat.{z} R)).obj (op M) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun N P ↦ moduleTensorHomEquiv M N P
      homEquiv_naturality_left_symm := by
        intros
        apply ModuleCat.hom_ext
        apply TensorProduct.ext'
        intros
        rfl
      homEquiv_naturality_right := by
        intros
        ext x
        rfl }

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The isomorphism `F ⊗ - ≅ - ⊗ F` of functors on presheaves of modules. -/
noncomputable def tensorCommIso (R : Sheaf J CommRingCat.{w})
    (F : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :
    ((PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).obj F) ≅
      ((PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).flip.obj F) :=
  letI modF (X : Cᵒᵖ) : Module (ToType (R.obj.obj X)) (ToType (F.obj X)) :=
    (F.obj X).isModule
  letI modG (G : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) (X : Cᵒᵖ) :
      Module (ToType (R.obj.obj X)) (ToType (G.obj X)) := (G.obj X).isModule
  NatIso.ofComponents (fun G ↦ PresheafOfModules.isoMk
    (fun X ↦ (TensorProduct.comm (R.obj.obj X) (F.obj X) (G.obj X)).toModuleIso)
    (by
      intro X Y f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      induction t using TensorProduct.inductionOn with
      | add x y hx hy =>
        exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
      | tmul x y => rfl)) (by
        intro G H f
        ext X : 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro t
        induction t using TensorProduct.inductionOn with
        | add x y hx hy =>
        exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
        | tmul x y => rfl)

variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]
  [HasWeakSheafify J AddCommGrpCat.{z}]

/-- If the sheafification of `f` is an isomorphism, then so is that of `F ⊗ f`. -/
lemma sheafification_inverts_tensorLeft (R : Sheaf J CommRingCat.{w})
    (F : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
    {P Q : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj} (f : P ⟶ Q)
    (hf : IsIso ((PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map f)) :
    IsIso ((PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).map
        ((((PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).obj F)).map f)) := by
  let L := PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
  have key : ∀ {P Q : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj}
      (g : P ⟶ Q),
      IsIso (L.map g) ↔ J.W ((PresheafOfModules.toPresheaf _).map g) := by
    intro P Q g
    exact Iff.of_eq (congrArg (fun W : MorphismProperty _ ↦ W g)
      (PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms ..).symm)
  have hright : IsIso (L.map
      ((((PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).flip.obj F)).map f)) :=
    (key _).mpr (TensorLocalization.W_whiskerRight R.obj f F ((key f).mp hf))
  let e := tensorCommIso J R F
  have he : (((PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).obj F)).map f =
      e.hom.app P ≫ (((PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).flip.obj F)).map f ≫
        e.inv.app Q := by
    exact ((Iso.eq_comp_inv (e.app Q)).2 (e.hom.naturality f)).trans
      (Category.assoc _ _ _)
  have hcomp : L.map ((((PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).obj F)).map f)
      = L.map (e.hom.app P) ≫
        L.map ((((PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).flip.obj F)).map f) ≫
          L.map (e.inv.app Q) :=
    (congrArg L.map he).trans
      ((L.map_comp _ _).trans
        (congrArg (fun t ↦ L.map (e.hom.app P) ≫ t) (L.map_comp _ _)))
  exact hcomp.symm ▸ ((L.mapIso (e.app P)) ≪≫
    (@asIso _ _ _ _ (L.map
      (((PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).flip.obj F).map f)) hright) ≪≫
        (L.mapIso (e.app Q)).symm).isIso_hom

/-- The morphism `P ⟶ P^#` from a presheaf of modules to its sheafification, naturally in `P`. -/
noncomputable def toSheafificationForget (R : Sheaf J CommRingCat.{w}) :
    𝟭 (PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) ⟶
      PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) ⋙
        SheafOfModules.forget.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R) where
  app P := (PresheafOfModules.sheafificationAdjunction (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).unit.app P ≫
    (PresheafOfModules.isoMk (fun X ↦ ModuleCat.restrictScalarsId'App _ rfl (_ : ModuleCat _))
      (fun _ _ _ ↦ rfl)).hom
  naturality P Q m := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((PresheafOfModules.sheafificationAdjunction (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).unit_naturality m).symm).trans ?_)
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _).symm

/-- The tensor product with `F` commutes with sheafification. -/
noncomputable def tensorSheafificationIsoGeneral
    (R : Sheaf J CommRingCat.{w})
    (F : SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (show PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj ⥤
        PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj from
      (PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).obj F.val) ⋙
        PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) ≅
      PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
          (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) ⋙
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} R).obj F) :=
  let L := PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
  let T : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj ⥤
      PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj :=
    (PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).obj F.val
  let η := toSheafificationForget J R
  have (P : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :
      IsIso (L.map (T.map (η.app P))) :=
    sheafification_inverts_tensorLeft J R F.val (η.app P) (by
      refine (Functor.map_comp L _ _).symm ▸ IsIso.comp_isIso'
        (PresheafOfModules.sheafification_map_unit_isIso _ _ P) (Iso.isIso_hom (L.mapIso _)))
  NatIso.ofComponents (F := T ⋙ L)
      (G := (L ⋙ SheafOfModules.forget.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ⋙ T ⋙ L)
      (fun P ↦ asIso (L.map (T.map (η.app P))))
      (fun m ↦ (Functor.whiskerRight (Functor.whiskerRight η T) L).naturality m) ≪≫
    Functor.isoWhiskerLeft
      ((L ⋙ SheafOfModules.forget.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R)) ⋙ T)
      (eqToIso (DCAG.SheafOfModules.Tensor.sheafification_def R).symm)

/-- The functor `F ⊗ -` on presheaves of modules preserves colimits. -/
private theorem tensorBifunctor_obj_preservesColimits (R : Cᵒᵖ ⥤ CommRingCat.{w})
    (F : PresheafOfModules.{z} (R ⋙ forget₂ CommRingCat RingCat)) :
    PreservesColimitsOfSize.{a, z}
      ((PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R).obj F) where
  preservesColimitsOfShape := { preservesColimit := { preserves := fun hc ↦
    ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _ fun X ↦
      have : PreservesColimitsOfSize.{a, z} (moduleTensorLeft (F.obj X)) :=
        (moduleTensorAdjunction _).leftAdjoint_preservesColimits
      isColimitOfPreserves (moduleTensorLeft (F.obj X))
        (isColimitOfPreserves (PresheafOfModules.evaluation _ X) hc)⟩ } }

omit [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}] in
/-- The functor `F ⊗ -` on sheaves of modules preserves colimits. -/
@[stacks 05NB, sga "5 V 1.2.1" "inductive limits"]
theorem tensorLeft_preservesColimits (R : Sheaf J CommRingCat.{w})
    [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}]
    (F : SheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    PreservesColimitsOfSize.{a, z}
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} R).obj F)) := by
  have : HasColimitsOfSize.{a, z} AddCommGrpCat.{z} := ⟨fun {_ _} ↦ inferInstance⟩
  let adj := PresheafOfModules.sheafificationAdjunction
    (R := DCAG.SheafOfModules.Tensor.ringSheaf R) (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
  have := adj.fullyFaithfulROfIsIsoCounit.full
  have := adj.fullyFaithfulROfIsIsoCounit.faithful
  let T : PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj ⥤
      PresheafOfModules.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj :=
    (PresheafOfModules.tensorBifunctor.{v, u, w, z, z} R.obj).obj F.val
  let L := PresheafOfModules.sheafification (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
  have : PreservesColimitsOfSize.{a, z} T := tensorBifunctor_obj_preservesColimits R.obj F.val
  have : PreservesColimitsOfSize.{a, z} L := adj.leftAdjoint_preservesColimits
  apply (PresheafOfModules.sheafificationAdjunction
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).preservesColimitsOfSize_iff
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, z, z} R).obj F)) |>.mpr
  exact preservesColimits_of_natIso (F := T ⋙ L) (tensorSheafificationIsoGeneral J R F)

attribute [instance] tensorLeft_preservesColimits

end DCAG.SheafOfModules.TensorColimits

end
