/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ext/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat

/-!
# Flat base change for Ext

Let `R → R'` be a flat ring map, `M` an `R`-module and `N'` an `R'`-module.

## Main definitions

* `extendScalarsExtComparison`: the map `Ext^i_{R'}(M ⊗_R R', N') → Ext^i_R(M, N')`.

## Main results

* `extendScalarsExtComparison_bijective`: this map is an isomorphism.

## Implementation notes

The rings lie in universes `uR` and `uS`, and the modules in `ModuleCat.{max uS v}`, as
`ModuleCat.extendScalars` needs it; `Small.{max uS v} R` gives enough projectives. The induction on
`i` is done for an adjunction of exact functors between abelian categories (`adjExtComparison`).

## References

* [Stacks Project, Tag 087N](https://stacks.math.columbia.edu/tag/087N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian

section Universes

universe uR uS v

/-- The map `Ext^i_{R'}(M ⊗_R R', N') → Ext^i_R(M, N')`: restriction of scalars, followed by
composition with `M → M ⊗_R R'`. -/
noncomputable def extendScalarsExtComparison {R : Type uR} {R' : Type uS}
    [CommRing R] [CommRing R'] [Small.{max uS v} R]
    (f : R →+* R') (M : ModuleCat.{max uS v} R) (N' : ModuleCat.{max uS v} R') (i : ℕ) :
    Ext.{max uS v} ((ModuleCat.extendScalars f).obj M) N' i →+
      Ext.{max uS v} M ((ModuleCat.restrictScalars f).obj N') i :=
  ((Ext.mk₀ ((ModuleCat.extendRestrictScalarsAdj.{v, uR, uS} f).unit.app M)).precomp
      ((ModuleCat.restrictScalars f).obj N') (zero_add i)).comp
    ((ModuleCat.restrictScalars f).mapExtAddHom ((ModuleCat.extendScalars f).obj M) N' i)

/-- Under `Ext.homEquiv₀`, the map `extendScalarsExtComparison f M N' 0` is the adjunction bijection
`(ModuleCat.extendRestrictScalarsAdj.{v, uR, uS} f).homEquiv M N'`. -/
theorem extendScalarsExtComparison_zero_bijective {R : Type uR} {R' : Type uS}
    [CommRing R] [CommRing R'] [Small.{max uS v} R]
    (f : R →+* R') (M : ModuleCat.{max uS v} R) (N' : ModuleCat.{max uS v} R') :
    Function.Bijective (extendScalarsExtComparison f M N' 0) := by
  have key : ⇑(extendScalarsExtComparison f M N' 0)
      = ⇑Ext.homEquiv₀.symm ∘ ⇑((ModuleCat.extendRestrictScalarsAdj.{v, uR, uS} f).homEquiv M N')
          ∘ ⇑Ext.homEquiv₀ := by
    funext x
    obtain ⟨g, rfl⟩ := Ext.homEquiv₀.symm.surjective x
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    have hinner : (ModuleCat.restrictScalars f).mapExtAddHom
          ((ModuleCat.extendScalars f).obj M) N' 0 (Ext.homEquiv₀.symm g)
        = Ext.mk₀ ((ModuleCat.restrictScalars f).map g) := by
      rw [Functor.mapExtAddHom_apply, Ext.homEquiv₀_symm_apply, Ext.mapExactFunctor_mk₀]
    have hrhs : Ext.homEquiv₀.symm
          ((ModuleCat.extendRestrictScalarsAdj.{v, uR, uS} f).homEquiv M N' g)
        = (Ext.mk₀ ((ModuleCat.extendRestrictScalarsAdj.{v, uR, uS} f).unit.app M)).precomp
            ((ModuleCat.restrictScalars f).obj N') (zero_add 0)
            (Ext.mk₀ ((ModuleCat.restrictScalars f).map g)) := by
      rw [Adjunction.homEquiv_apply, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀]; rfl
    rw [hrhs]
    change (Ext.mk₀ ((ModuleCat.extendRestrictScalarsAdj.{v, uR, uS} f).unit.app M)).precomp
        ((ModuleCat.restrictScalars f).obj N') (zero_add 0)
        ((ModuleCat.restrictScalars f).mapExtAddHom
          ((ModuleCat.extendScalars f).obj M) N' 0 (Ext.homEquiv₀.symm g)) = _
    rw [hinner]
  rw [key]
  exact Ext.homEquiv₀.symm.bijective.comp
    (((ModuleCat.extendRestrictScalarsAdj.{v, uR, uS} f).homEquiv M N').bijective.comp
      Ext.homEquiv₀.bijective)

section Adjunction

universe w u₁ u₂ v₁ v₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{w} D] {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G)
  [G.Additive] [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]

/-- The comparison `Ext^i_D(L X, Y) → Ext^i_C(X, G Y)` attached to an adjunction `L ⊣ G` with
`G` exact: the action of `G` on Ext followed by precomposition with the unit. -/
private noncomputable def adjExtComparison (X : C) (Y : D) (i : ℕ) :
    Ext.{w} (L.obj X) Y i →+ Ext.{w} X (G.obj Y) i :=
  ((Ext.mk₀ (adj.unit.app X)).precomp (G.obj Y) (zero_add i)).comp
    (G.mapExtAddHom (L.obj X) Y i)

/-- `adjExtComparison` sends `y` to the unit class composed with the image of `y` under `G`. -/
private theorem adjExtComparison_apply (X : C) (Y : D) (k : ℕ) (y : Ext.{w} (L.obj X) Y k) :
    adjExtComparison adj X Y k y =
      (Ext.mk₀ (adj.unit.app X)).comp (Ext.mapExactFunctor G y) (zero_add k) := by
  rw [adjExtComparison]
  change ((Ext.mk₀ (adj.unit.app X)).precomp (G.obj Y) (zero_add k))
      (G.mapExtAddHom (L.obj X) Y k y) = _
  rw [Ext.precomp, Ext.bilinearComp_apply_apply, Functor.mapExtAddHom_apply]

/-- `adjExtComparison` commutes with composition with a morphism `f`. -/
private theorem adjExtComparison_mk₀_comp {X X' : C} (f : X ⟶ X') (Y : D) (n : ℕ)
    (x : Ext.{w} (L.obj X') Y n) :
    (Ext.mk₀ f).comp (adjExtComparison adj X' Y n x) (zero_add n) =
      adjExtComparison adj X Y n ((Ext.mk₀ (L.map f)).comp x (zero_add n)) := by
  have hnat := adj.unit.naturality f
  simp only [Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
  rw [adjExtComparison_apply, adjExtComparison_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc (Ext.mk₀ f) _ _ (zero_add 0) (zero_add n) (by lia),
    ← Ext.comp_assoc (Ext.mk₀ (adj.unit.app X)) _ _ (zero_add 0) (zero_add n) (by lia),
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, hnat]

/-- `adjExtComparison` commutes with composition with the class of a short exact sequence. -/
private theorem adjExtComparison_extClass_comp [L.Additive] {S : ShortComplex C} (hS : S.ShortExact)
    (hLS : (S.map L).ShortExact) (Y : D) (n : ℕ) (x : Ext.{w} (L.obj S.X₁) Y n) :
    hS.extClass.comp (adjExtComparison adj S.X₁ Y n x) (add_comm 1 n) =
      adjExtComparison adj S.X₃ Y (n + 1) (hLS.extClass.comp x (add_comm 1 n)) := by
  rw [adjExtComparison_apply, adjExtComparison_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc (Ext.mk₀ (adj.unit.app S.X₃))
      ((ShortComplex.ShortExact.map_of_exact hLS G).extClass)
      (Ext.mapExactFunctor G x) (zero_add 1) (add_comm 1 n) (by lia),
    ← Ext.comp_assoc hS.extClass (Ext.mk₀ (adj.unit.app S.X₁))
      (Ext.mapExactFunctor G x) (add_zero 1) (zero_add n) (by lia)]
  congr 1
  exact hS.extClass_naturality (ShortComplex.ShortExact.map_of_exact hLS G)
    (S.mapNatTrans adj.unit)

/-- The dimension-shifting step for `adjExtComparison`. -/
private theorem adjExtComparison_bijective_succ
    [L.Additive] [Limits.PreservesFiniteLimits L] [Limits.PreservesFiniteColimits L]
    [L.PreservesProjectiveObjects]
    (S : ShortComplex C) (hS : S.ShortExact) [Projective S.X₂] (Y : D) (n : ℕ)
    (h₂ : Function.Bijective (adjExtComparison adj S.X₂ Y n))
    (h₁ : Function.Bijective (adjExtComparison adj S.X₁ Y n)) :
    Function.Bijective (adjExtComparison adj S.X₃ Y (n + 1)) := by
  have hLS : (S.map L).ShortExact := hS.map_of_exact _
  have : Projective (S.map L).X₂ := L.projective_obj_of_projective inferInstance
  refine AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
    (adjExtComparison adj S.X₂ Y n) (adjExtComparison adj S.X₁ Y n)
    (adjExtComparison adj S.X₃ Y (n + 1)) ?_ ?_
    ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.contravariant_sequence_exact₁' hLS Y n (n + 1) (add_comm 1 n)))
    ((ShortComplex.ab_exact_iff_function_exact _).mp
      (Ext.contravariant_sequence_exact₁' hS (G.obj Y) n (n + 1) (add_comm 1 n)))
    h₂.surjective h₁
    (fun x₃ ↦ Ext.contravariant_sequence_exact₃ hLS _ x₃ (Ext.eq_zero_of_projective _)
      (add_comm 1 n))
    (fun y₃ ↦ Ext.contravariant_sequence_exact₃ hS _ y₃ (Ext.eq_zero_of_projective _)
      (add_comm 1 n))
  · ext x
    exact adjExtComparison_mk₀_comp adj S.f Y n x
  · ext x
    exact adjExtComparison_extClass_comp adj hS hLS Y n x

end Adjunction

/-- Let `S : 0 → K → P → M → 0` be short exact in `ModuleCat R` with `P` projective, and let `f` be
flat. If the comparison maps for `K` and `P` in degree `n` are bijective, then the comparison map
for `M` in degree `n + 1` is bijective. -/
private theorem extendScalarsExtComparison_succ_bijective {R : Type uR} {R' : Type uS}
    [CommRing R] [CommRing R'] [Small.{max uS v} R] (f : R →+* R') (hf : f.Flat)
    (S : ShortComplex (ModuleCat.{max uS v} R)) (hS : S.ShortExact) [Projective S.X₂]
    (N' : ModuleCat.{max uS v} R') (n : ℕ)
    (h₂ : Function.Bijective (extendScalarsExtComparison f S.X₂ N' n))
    (h₁ : Function.Bijective (extendScalarsExtComparison f S.X₁ N' n)) :
    Function.Bijective (extendScalarsExtComparison f S.X₃ N' (n + 1)) := by
  have hlim : Limits.PreservesFiniteLimits (ModuleCat.extendScalars.{uR, uS, max uS v} f) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat f hf
  have hcolim : Limits.PreservesFiniteColimits (ModuleCat.extendScalars.{uR, uS, max uS v} f) :=
    ModuleCat.extendScalars_preservesFiniteColimits f
  have hproj : (ModuleCat.extendScalars.{uR, uS, max uS v} f).PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj.{v, uR, uS} f)
  exact adjExtComparison_bijective_succ (ModuleCat.extendRestrictScalarsAdj.{v, uR, uS} f)
    S hS N' n h₂ h₁

/-- Let `R → R'` be flat, `M` an `R`-module and `N'` an `R'`-module. Then
`Ext^i_{R'}(M ⊗_R R', N') → Ext^i_R(M, N')` is an isomorphism for all `i`. -/
@[stacks 087N]
theorem extendScalarsExtComparison_bijective {R : Type uR} {R' : Type uS}
    [CommRing R] [CommRing R'] [Small.{max uS v} R]
    (f : R →+* R') (hf : f.Flat) (M : ModuleCat.{max uS v} R) (N' : ModuleCat.{max uS v} R')
    (i : ℕ) :
    Function.Bijective (extendScalarsExtComparison f M N' i) := by
  induction i generalizing M with
  | zero => exact extendScalarsExtComparison_zero_bijective f M N'
  | succ n ih =>
    exact extendScalarsExtComparison_succ_bijective f hf M.projectiveShortComplex
      M.shortExact_projectiveShortComplex N' n (ih _) (ih _)

end Universes
