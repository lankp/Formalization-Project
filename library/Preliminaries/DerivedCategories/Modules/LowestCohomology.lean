/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactAdjunctionUnboundedSource
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero

/-!
# Adjunctions of derived categories and the lowest cohomology object

Let $K$ be an object of $D(\mathcal{A})$ without cohomology in the degrees below $n$.  Then the
morphisms $M[-n] \to K$ are the morphisms $M \to H^n(K)$, for every object $M$ of $\mathcal{A}$.
If $F \colon \mathcal{A} \to \mathcal{B}$ is exact and $G$ is right adjoint to
$F \colon D(\mathcal{A}) \to D(\mathcal{B})$, then, for $K$ in $D(\mathcal{B})$ without cohomology
in the degrees below $n$, the object $H^n(G(K))$ represents the functor
$M \mapsto \operatorname{Hom}(F(M), H^n(K))$.

## Main definitions

* `DerivedCategory.lowestCohomologyCounit`: the morphism $F(H^n(G(K))) \to H^n(K)$ induced by the
  counit.

## Main results

* `DerivedCategory.bijective_homologyFunctor_map_of_isGE`: the morphisms from $M[-n]$ to $K$.
* `DerivedCategory.isGE_obj_of_adjunction`: $G(K)$ has no cohomology in the degrees below $n$.
* `DerivedCategory.bijective_map_comp_lowestCohomologyCounit`: the universal property of
  $H^n(G(K))$.
* `DerivedCategory.nonempty_homologyFunctor_obj_iso_of_adjunction`: $H^n(G(K)) \cong R(H^n(K))$ for
  a right adjoint $R$ of $F$.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe w w' v v' u u'

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- For $K$ without cohomology in the degrees below $n$, the morphisms $M[-n] \to K$ are the
morphisms $M \to H^n(K)$. -/
theorem bijective_homologyFunctor_map_of_isGE (K : DerivedCategory A) (n : ℤ) [K.IsGE n] (M : A) :
    Function.Bijective fun φ : (singleFunctor A n).obj M ⟶ K ↦
      (singleFunctorCompHomologyFunctorIso A n).inv.app M ≫ (homologyFunctor A n).map φ := by
  let t := TStructure.t (C := A)
  let W := (t.truncLE n).obj K
  have : t.IsGE W n := by dsimp [W]; infer_instance
  have : t.IsLE W n := by dsimp [W]; infer_instance
  obtain ⟨N, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE W n
  let q : (singleFunctor A n).obj N ⟶ K := e.inv ≫ (t.truncLEι n).app K
  have hq : IsIso ((homologyFunctor A n).map q) := by
    have := DCAG.SmallDerivedCategory.isIso_homologyFunctor_map_truncLEι K n n le_rfl
    rw [Functor.map_comp]
    infer_instance
  have : IsIso ((singleFunctorCompHomologyFunctorIso A n).inv.app N ≫
    (homologyFunctor A n).map q) := inferInstance
  have hφ (g : M ⟶ N) : (singleFunctorCompHomologyFunctorIso A n).inv.app M ≫
      (homologyFunctor A n).map ((singleFunctor A n).map g ≫ q) =
        g ≫ (singleFunctorCompHomologyFunctorIso A n).inv.app N ≫ (homologyFunctor A n).map q := by
    rw [Functor.map_comp]
    exact (NatTrans.naturality_assoc (singleFunctorCompHomologyFunctorIso A n).inv g _).symm
  have hsurj (φ : (singleFunctor A n).obj M ⟶ K) :
      ∃ g : M ⟶ N, (singleFunctor A n).map g ≫ q = φ := by
    refine ⟨(singleFunctor A n).preimage (t.liftTruncLE φ n ≫ e.hom), ?_⟩
    simp [q]
  refine ⟨fun φ φ' h ↦ ?_, fun u ↦ ⟨(singleFunctor A n).map
    (u ≫ inv ((singleFunctorCompHomologyFunctorIso A n).inv.app N ≫ (homologyFunctor A n).map q))
      ≫ q, (hφ _).trans (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])⟩⟩
  obtain ⟨g, rfl⟩ := hsurj φ
  obtain ⟨g', rfl⟩ := hsurj φ'
  have h' := (hφ g).symm.trans (h.trans (hφ g'))
  rw [cancel_mono] at h'
  rw [h']

section Adjunction

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  {F : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {G : DerivedCategory B ⥤ DerivedCategory A} (adj : F.mapDerivedCategory ⊣ G)

include adj in
/-- If $K$ has no cohomology in the degrees below $n$, then neither has $G(K)$. -/
theorem isGE_obj_of_adjunction (K : DerivedCategory B) (n : ℤ) [K.IsGE n] : (G.obj K).IsGE n := by
  let t := TStructure.t (C := A)
  let W := (t.truncLE (n - 1)).obj (G.obj K)
  have : W.IsLE (n - 1) := inferInstanceAs (t.IsLE ((t.truncLE (n - 1)).obj (G.obj K)) (n - 1))
  have : (F.mapDerivedCategory.obj W).IsLE (n - 1) := F.isLE_obj_mapDerivedCategory W (n - 1) this
  have h0 (φ : W ⟶ G.obj K) : φ = 0 := by
    refine (adj.homEquiv W K).symm.injective ?_
    exact (TStructure.t.zero_of_isLE_of_isGE _ (n - 1) n (by lia) inferInstance
      inferInstance).trans (TStructure.t.zero_of_isLE_of_isGE _ (n - 1) n (by lia) inferInstance
        inferInstance).symm
  refine (t.isGE_iff_isZero_truncLE_obj (n - 1) n (by lia) (G.obj K)).2
    ((IsZero.iff_id_eq_zero _).2 (t.to_truncLE_obj_ext (n := n - 1) ?_))
  exact (h0 _).trans (h0 _).symm

/-- The morphism $F(H^n(G(K))) \to H^n(K)$ induced by the counit $F(G(K)) \to K$. -/
def lowestCohomologyCounit (K : DerivedCategory B) (n : ℤ) :
    F.obj ((homologyFunctor A n).obj (G.obj K)) ⟶ (homologyFunctor B n).obj K :=
  (F.mapDerivedCategoryHomologyIso n).inv.app (G.obj K) ≫
    (homologyFunctor B n).map (adj.counit.app K)

/-- **The object $H^n(G(K))$ represents the functor
$M \mapsto \operatorname{Hom}(F(M), H^n(K))$**, for $K$ without cohomology in the degrees
below $n$. -/
theorem bijective_map_comp_lowestCohomologyCounit (K : DerivedCategory B) (n : ℤ) [K.IsGE n]
    (M : A) :
    Function.Bijective fun u : M ⟶ (homologyFunctor A n).obj (G.obj K) ↦
      F.map u ≫ lowestCohomologyCounit adj K n := by
  have := isGE_obj_of_adjunction adj K n
  let i := singleFunctorCompHomologyFunctorIso A n
  let i' := singleFunctorCompHomologyFunctorIso B n
  let s := (F.mapDerivedCategorySingleFunctor n).app M
  let c : F.obj M ≅ F.obj M := F.mapIso (i.symm.app M) ≪≫
    (F.mapDerivedCategoryHomologyIso n).symm.app ((singleFunctor A n).obj M) ≪≫
      (homologyFunctor B n).mapIso s ≪≫ i'.app (F.obj M)
  have hc (φ : (singleFunctor A n).obj M ⟶ G.obj K) :
      F.map (i.inv.app M ≫ (homologyFunctor A n).map φ) ≫ lowestCohomologyCounit adj K n =
        c.hom ≫ i'.inv.app (F.obj M) ≫
          (homologyFunctor B n).map (s.inv ≫ (adj.homEquiv _ _).symm φ) := by
    have h := (F.mapDerivedCategoryHomologyIso n).inv.naturality φ
    simp only [Functor.comp_map] at h
    simp [c, lowestCohomologyCounit, Adjunction.homEquiv_counit, reassoc_of% h]
  have h := ((c.homFromEquiv (Z := (homologyFunctor B n).obj K)).symm.bijective.comp
    (bijective_homologyFunctor_map_of_isGE K n (F.obj M))).comp
      ((s.homFromEquiv (Z := K)).bijective.comp (adj.homEquiv _ _).symm.bijective)
  refine (Function.Bijective.of_comp_iff _
    (bijective_homologyFunctor_map_of_isGE (G.obj K) n M)).1 ?_
  convert h using 1
  exact funext hc

include adj in
/-- If $R$ is right adjoint to $F$ and $K$ has no cohomology in the degrees below $n$, then
$H^n(G(K)) \cong R(H^n(K))$. -/
theorem nonempty_homologyFunctor_obj_iso_of_adjunction {R : B ⥤ A} (adj₀ : F ⊣ R)
    (K : DerivedCategory B) (n : ℤ) [K.IsGE n] :
    Nonempty ((homologyFunctor A n).obj (G.obj K) ≅ R.obj ((homologyFunctor B n).obj K)) := by
  let t := adj₀.homEquiv _ _ (lowestCohomologyCounit adj K n)
  have : IsIso t := by
    refine isIso_of_yoneda_map_bijective t fun M ↦ ?_
    refine (Function.Bijective.of_comp_iff' (adj₀.homEquiv M _).symm.bijective _).1 ?_
    convert bijective_map_comp_lowestCohomologyCounit adj K n M using 1
    funext u
    simp [t, Adjunction.homEquiv_naturality_left_symm]
  exact ⟨asIso t⟩

end Adjunction

end DerivedCategory
