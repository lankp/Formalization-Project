/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/StalkFormalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Preliminaries.CommutativeAlgebra.AdicCompletion.IntertwinedFiltration
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.Fibres.SectionsFromFibre
public import SchemeTheory.CohomologyOfSchemes.InfinitesimalIdempotentTower
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.Schemes.PullbackSections.Stalk

/-!
# Completed stalks and infinitesimal neighborhoods of a fibre

Let `f : X ⟶ Y` be a morphism of schemes, `y` a point of `Y`, and `X_n` the closed subscheme of `X`
over `Spec 𝒪_{Y,y}/𝔪_yⁿ`.  Restriction of functions defines a homomorphism from the completion of
the stalk `(f_* 𝒪_X)_y` to the limit of the `Γ(X_n, 𝒪)`.  It is an isomorphism under uniform bounds
for the kernels and images of `(f_* 𝒪_X)_y ⟶ Γ(X_n, 𝒪)`.  Then every idempotent function on the
fibre extends to a neighborhood of `y`.

## Main definitions

* `infinitesimalFunctions`: the ring `Γ(X_n, 𝒪)` as a module over `𝒪_{Y,y}`.
* `infinitesimalStalkRestrict`: the map `(f_* 𝒪_X)_y ⟶ Γ(X_n, 𝒪)`.
* `canonicalStalkComparison`: the map from the completion to the limit.
* `IsFormalFunctionsStalk`: the property that it is bijective.

## Main results

* `isFormalFunctionsStalk_of_uniformBounds`: the bounds suffice.
* `extendsOverNeighbourhood_of_isFormalFunctionsStalk`: idempotent functions extend.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02OB, 02OD, 0G7X
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace Topology
open DCAG.IntertwinedFiltration

universe u

namespace DCAG.FormalFunctions

variable {X Y : Scheme.{u}}

/-! ### The base ring map of an infinitesimal neighbourhood -/

/-- The homomorphism `𝒪_{Y,y} ⟶ Γ(X_n, 𝒪)` of the structure morphism of `X_n`. -/
def infinitesimalBaseRingHom (f : X ⟶ Y) (y : Y) (n : ℕ) :
    Y.presheaf.stalk y →+* Γ(infinitesimalNeighbourhood f y n, ⊤) :=
  RingHom.comp
    (((Scheme.ΓSpecIso (stalkQuotient y n)).inv ≫
      (infinitesimalStructure f y n).appTop).hom)
    (toStalkQuotient y n).hom

/-- The homomorphism `𝒪_{Y,y} ⟶ Γ(X_n, 𝒪)` is zero on `𝔪_yⁿ`. -/
theorem infinitesimalBaseRingHom_eq_zero (f : X ⟶ Y) (y : Y) (n : ℕ)
    {r : Y.presheaf.stalk y} (hr : r ∈ stalkMaximalIdeal y ^ n) :
    infinitesimalBaseRingHom f y n r = 0 := by
  have h : (Ideal.Quotient.mk (stalkMaximalIdeal y ^ n)) r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hr
  change (((Scheme.ΓSpecIso (stalkQuotient y n)).inv ≫
    (infinitesimalStructure f y n).appTop).hom) ((Ideal.Quotient.mk _) r) = 0
  rw [h, map_zero]

/-- The base ring maps are compatible with the transition morphisms `X_m ⟶ X_n` for
`m ≤ n`. -/
theorem infinitesimalBaseRingHom_transition (f : X ⟶ Y) (y : Y) {m n : ℕ} (h : m ≤ n)
    (r : Y.presheaf.stalk y) :
    (infinitesimalTransition f y h).appTop.hom (infinitesimalBaseRingHom f y n r) =
      infinitesimalBaseRingHom f y m r := by
  have key : toStalkQuotient y n ≫ (Scheme.ΓSpecIso (stalkQuotient y n)).inv ≫
        (infinitesimalStructure f y n).appTop ≫ (infinitesimalTransition f y h).appTop =
      toStalkQuotient y m ≫ (Scheme.ΓSpecIso (stalkQuotient y m)).inv ≫
        (infinitesimalStructure f y m).appTop := by
    rw [← Scheme.Hom.comp_appTop, infinitesimalTransition_structure, Scheme.Hom.comp_appTop,
      show (baseTransition y h).appTop =
        (Spec.map (stalkQuotientFactor y h)).appTop from rfl,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, ← Category.assoc,
      toStalkQuotient_comp_stalkQuotientFactor]
  exact ConcreteCategory.congr_hom key r

/-! ### The inverse system `n ↦ Γ(X_n, 𝒪)` of modules over the local ring -/

/-- `Γ(X_n, 𝒪_{X_n})` as a module over the local ring `𝒪_{Y,y}`, the scalars acting through
`infinitesimalBaseRingHom`. -/
abbrev infinitesimalFunctions (f : X ⟶ Y) (y : Y) (n : ℕ) : Type u :=
  Γ(infinitesimalNeighbourhood f y n, ⊤)

/-- The `𝒪_{Y,y}`-module structure on `Γ(X_n, 𝒪_{X_n})`, the scalars acting through
`infinitesimalBaseRingHom`. -/
instance moduleInfinitesimalFunctions (f : X ⟶ Y) (y : Y) (n : ℕ) :
    Module (Y.presheaf.stalk y) (infinitesimalFunctions f y n) :=
  Module.compHom (infinitesimalFunctions f y n) (infinitesimalBaseRingHom f y n)

/-- A scalar `r : 𝒪_{Y,y}` acts on `Γ(X_n, 𝒪_{X_n})` by multiplication with its image under
`infinitesimalBaseRingHom`. -/
theorem infinitesimalFunctions_smul_def (f : X ⟶ Y) (y : Y) (n : ℕ)
    (r : Y.presheaf.stalk y) (x : infinitesimalFunctions f y n) :
    r • x = infinitesimalBaseRingHom f y n r * x :=
  rfl

/-- The transition map `Γ(X_n, 𝒪) ⟶ Γ(X_m, 𝒪)` of the inverse system, for `m ≤ n`:
restriction along the closed immersion `X_m ⟶ X_n`. -/
def infinitesimalFunctionsMap (f : X ⟶ Y) (y : Y) (m n : ℕ) (h : m ≤ n) :
    infinitesimalFunctions f y n →ₗ[Y.presheaf.stalk y] infinitesimalFunctions f y m where
  toFun x := (infinitesimalTransition f y h).appTop.hom x
  map_add' a b := map_add _ a b
  map_smul' r x := by
    change (infinitesimalTransition f y h).appTop.hom
        (infinitesimalBaseRingHom f y n r * x) =
      infinitesimalBaseRingHom f y m r * (infinitesimalTransition f y h).appTop.hom x
    rw [map_mul, infinitesimalBaseRingHom_transition f y h r]

/-- The transition map `infinitesimalFunctionsMap` is the map on global sections of the
transition morphism `X_m ⟶ X_n`. -/
@[simp]
theorem infinitesimalFunctionsMap_apply (f : X ⟶ Y) (y : Y) (m n : ℕ) (h : m ≤ n)
    (x : infinitesimalFunctions f y n) :
    infinitesimalFunctionsMap f y m n h x = (infinitesimalTransition f y h).appTop.hom x :=
  rfl

/-- The transition maps compose, because the transition morphisms do. -/
theorem infinitesimalFunctionsMap_comp (f : X ⟶ Y) (y : Y) {k m n : ℕ} (h₁ : k ≤ m)
    (h₂ : m ≤ n) (h₃ : k ≤ n) (x : infinitesimalFunctions f y n) :
    infinitesimalFunctionsMap f y k m h₁ (infinitesimalFunctionsMap f y m n h₂ x) =
      infinitesimalFunctionsMap f y k n h₃ x := by
  change (infinitesimalTransition f y h₁).appTop.hom
      ((infinitesimalTransition f y h₂).appTop.hom x) =
    (infinitesimalTransition f y h₃).appTop.hom x
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, infinitesimalTransition_comp]

/-- The transition map at a reflexive inequality is the identity. -/
theorem infinitesimalFunctionsMap_refl (f : X ⟶ Y) (y : Y) (n : ℕ) (h : n ≤ n)
    (x : infinitesimalFunctions f y n) : infinitesimalFunctionsMap f y n n h x = x := by
  change (infinitesimalTransition f y h).appTop.hom x = x
  exact congr($((congrArg Scheme.Hom.appTop (infinitesimalTransition_refl f y n)).trans
    Scheme.Hom.id_appTop).hom x)

/-- A family compatible with the successor transitions lies in the inverse limit. -/
theorem exists_towerLimit_of_succ (f : X ⟶ Y) (y : Y)
    (b : ∀ n, infinitesimalFunctions f y n)
    (hb : ∀ n, infinitesimalFunctionsMap f y n (n + 1) (Nat.le_succ n) (b (n + 1)) = b n) :
    ∃ z : towerLimit (infinitesimalFunctions f y) (infinitesimalFunctionsMap f y),
      (z : ∀ k, infinitesimalFunctions f y k) = b := by
  refine ⟨⟨b, ?_⟩, rfl⟩
  intro m n h
  induction n, h using Nat.le_induction with
  | base => exact infinitesimalFunctionsMap_refl f y m _ (b m)
  | succ n h ih =>
      refine ((infinitesimalFunctionsMap_comp f y h (Nat.le_succ n) _ (b (n + 1))).symm.trans
        ?_).trans ih
      exact congrArg (fun t ↦ infinitesimalFunctionsMap f y m n h t) (hb n)

/-! ### The stalk of the direct image of the structure sheaf -/

/-- The direct image `f_* 𝒪_X` of the structure sheaf, as a presheaf of rings on `Y`. -/
abbrev pushforwardStructurePresheaf (f : X ⟶ Y) := f.base _* X.presheaf

/-- The canonical ring map `𝒪_{Y,y} ⟶ (f_* 𝒪_X)_y` on stalks, induced by the comorphism
of `f`. -/
def toPushforwardStalk (f : X ⟶ Y) (y : Y) :
    Y.presheaf.stalk y ⟶ (pushforwardStructurePresheaf f).stalk y :=
  (TopCat.Presheaf.stalkFunctor CommRingCat.{u} y).map f.c

/-- The stalk `(f_* 𝒪_X)_y`, as a module over the local ring `𝒪_{Y,y}`. -/
abbrev pushforwardStalkModule (f : X ⟶ Y) (y : Y) : Type u :=
  (pushforwardStructurePresheaf f).stalk y

/-- The `𝒪_{Y,y}`-module structure on the stalk `(f_* 𝒪_X)_y`, the scalars acting through
`toPushforwardStalk`. -/
instance modulePushforwardStalk (f : X ⟶ Y) (y : Y) :
    Module (Y.presheaf.stalk y) (pushforwardStalkModule f y) :=
  Module.compHom (pushforwardStalkModule f y) (toPushforwardStalk f y).hom

/-- The germ at `y` of a function on `f ⁻¹ U`, as an element of the stalk `(f_* 𝒪_X)_y`. -/
def pushforwardStalkGerm (f : X ⟶ Y) (y : Y) (U : Y.Opens) (hy : y ∈ U)
    (s : Γ(X, f ⁻¹ᵁ U)) : pushforwardStalkModule f y :=
  ((pushforwardStructurePresheaf f).germ U y hy) s

/-- Every element of `(f_* 𝒪_X)_y` is the germ of a function on `f ⁻¹ U` for some open
neighbourhood `U` of `y`. -/
theorem exists_pushforwardStalkGerm_eq (f : X ⟶ Y) (y : Y)
    (a : pushforwardStalkModule f y) :
    ∃ (U : Y.Opens) (hy : y ∈ U) (s : Γ(X, f ⁻¹ᵁ U)), pushforwardStalkGerm f y U hy s = a :=
  TopCat.Presheaf.exists_germ_eq (pushforwardStructurePresheaf f) a

/-! ### The restriction of a function to an infinitesimal neighbourhood -/

/-- Every infinitesimal neighbourhood of the fibre lies over every open neighbourhood of `y`:
the projection `i_n : X_n ⟶ X` has the fibre of `f` over `y` as its range. -/
theorem top_le_preimage_infinitesimalι (f : X ⟶ Y) (y : Y) (n : ℕ) (U : Y.Opens)
    (hy : y ∈ U) :
    (⊤ : (infinitesimalNeighbourhood f y n).Opens) ≤ infinitesimalι f y n ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  intro x _
  change f.base ((infinitesimalι f y n).base x) ∈ U
  have hmem : f.base ((infinitesimalι f y n).base x) ∈
      Set.range (infinitesimalBase y n).base := by
    refine ⟨(infinitesimalStructure f y n).base x, ?_⟩
    exact congrArg (fun k : Scheme.Hom _ _ ↦ k.base x) (infinitesimalι_comp f y n).symm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Y.presheaf.stalk y ⧸ stalkMaximalIdeal y ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr ((pow_zero _).trans Ideal.one_eq_top)
    obtain ⟨p, -⟩ := hmem
    refine absurd (Ideal.eq_top_iff_one p.asIdeal |>.mpr ?_) p.isPrime.ne_top
    have h0 : (1 : Y.presheaf.stalk y ⧸ stalkMaximalIdeal y ^ 0) = 0 :=
      Subsingleton.elim _ _
    exact h0 ▸ p.asIdeal.zero_mem
  · rw [range_infinitesimalBase y hn] at hmem
    have heq : f.base ((infinitesimalι f y n).base x) = y := hmem
    exact Set.mem_of_eq_of_mem heq hy

/-- The restriction of a function on `f ⁻¹ U` to the `n`-th infinitesimal neighbourhood of the
fibre. -/
def infinitesimalRestrict (f : X ⟶ Y) (y : Y) (n : ℕ) (U : Y.Opens) (hy : y ∈ U)
    (s : Γ(X, f ⁻¹ᵁ U)) : infinitesimalFunctions f y n :=
  ((infinitesimalι f y n).appLE (f ⁻¹ᵁ U) ⊤
    (top_le_preimage_infinitesimalι f y n U hy)).hom s

/-! ### The canonical restriction map out of the stalk -/

/-- Every scheme lies over the whole of its target. -/
theorem top_le_preimage_top {Z W : Scheme.{u}} (g : Z ⟶ W) :
    (⊤ : Z.Opens) ≤ g ⁻¹ᵁ (⊤ : W.Opens) := by simp

/-- The map on sections over the whole schemes is that on global functions. -/
theorem appLE_top_eq_appTop {Z W : Scheme.{u}} (g : Z ⟶ W) (e : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤) :
    g.appLE ⊤ ⊤ e = g.appTop :=
  g.appLE_eq_app

/-- The map on sections over a pair of opens depends only on the morphism. -/
theorem appLE_congr_hom {Z W : Scheme.{u}} {g g' : Z ⟶ W} (hgg : g = g') (U : W.Opens)
    (V : Z.Opens) (e : V ≤ g ⁻¹ᵁ U) (e' : V ≤ g' ⁻¹ᵁ U) : g.appLE U V e = g'.appLE U V e' := by
  subst hgg
  rfl

/-- The maps on sections of a composite, with values in global functions. -/
private theorem appLE_top_comp_appTop {Z W V : Scheme.{u}} (f : Z ⟶ W) (g : W ⟶ V) (U : V.Opens)
    (e : ⊤ ≤ g ⁻¹ᵁ U) :
    g.appLE U ⊤ e ≫ f.appTop = (f ≫ g).appLE U ⊤
      ((top_le_preimage_top f).trans ((Opens.map f.base).map (homOfLE e)).le) := by
  rw [← appLE_top_eq_appTop f (top_le_preimage_top f), Scheme.Hom.appLE_comp_appLE]

/-- The whole of `Spec (𝒪_{Y,y}/𝔪_y ^ n)` lies over every open neighbourhood of `y`, since `c_n`
factors through `Spec 𝒪_{Y,y} ⟶ Y`. -/
theorem top_le_preimage_infinitesimalBase (y : Y) (n : ℕ) (U : Y.Opens) (hy : y ∈ U) :
    (⊤ : (Spec (stalkQuotient y n)).Opens) ≤ infinitesimalBase y n ⁻¹ᵁ U :=
  fun p _ ↦ le_preimage_fromSpecStalk_of_mem y U hy (x := (Spec.map (toStalkQuotient y n)).base p)
    trivial

/-- Restricting a function from `f ⁻¹ U` to `f ⁻¹ V` and then to `X_n` is restricting it to `X_n`
directly: the infinitesimal neighbourhood lies over both. -/
theorem infinitesimalRestrict_res (f : X ⟶ Y) (y : Y) (n : ℕ) {U V : Y.Opens}
    (hVU : V ≤ U) (hyV : y ∈ V) (s : Γ(X, f ⁻¹ᵁ U)) :
    infinitesimalRestrict f y n V hyV
        ((X.presheaf.map ((Opens.map f.base).map (homOfLE hVU)).op).hom s) =
      infinitesimalRestrict f y n U (hVU hyV) s := by
  change ((infinitesimalι f y n).appLE (f ⁻¹ᵁ V) ⊤
      (top_le_preimage_infinitesimalι f y n V hyV)).hom
    ((X.presheaf.map ((Opens.map f.base).map (homOfLE hVU)).op).hom s) = _
  exact congr($(Scheme.Hom.map_appLE ..).hom s)

/-- The restrictions to `X_n` of the functions on the `f ⁻¹ U`, for `U` an open neighbourhood of
`y`, as a cocone on the diagram whose colimit is the stalk `(f_* 𝒪_X)_y`. -/
def infinitesimalRestrictCocone (f : X ⟶ Y) (y : Y) (n : ℕ) :
    Cocone ((OpenNhds.inclusion y).op ⋙ pushforwardStructurePresheaf f) where
  pt := Γ(infinitesimalNeighbourhood f y n, ⊤)
  ι :=
    { app U := (infinitesimalι f y n).appLE (f ⁻¹ᵁ U.unop.1) ⊤
        (top_le_preimage_infinitesimalι f y n U.unop.1 U.unop.2)
      naturality := fun U V i ↦ by
        refine (Category.comp_id _).symm.trans ?_ |>.symm
        exact CommRingCat.hom_ext (RingHom.ext fun s ↦
          (infinitesimalRestrict_res f y n (U := U.unop.1) (V := V.unop.1) i.unop.le
            V.unop.2 s).symm) }

/-- The homomorphism `(f_* 𝒪_X)_y ⟶ Γ(X_n, 𝒪)` of rings, given by restriction of functions. -/
def infinitesimalStalkRestrictHom (f : X ⟶ Y) (y : Y) (n : ℕ) :
    (pushforwardStructurePresheaf f).stalk y ⟶ Γ(infinitesimalNeighbourhood f y n, ⊤) :=
  colimit.desc _ (infinitesimalRestrictCocone f y n)

/-- `infinitesimalStalkRestrictHom` sends the germ at `y` of a function on `f ⁻¹ U` to its
restriction to the `n`-th infinitesimal neighbourhood of the fibre. -/
@[simp]
theorem infinitesimalStalkRestrictHom_germ (f : X ⟶ Y) (y : Y) (n : ℕ) (U : Y.Opens)
    (hy : y ∈ U) (s : Γ(X, f ⁻¹ᵁ U)) :
    (infinitesimalStalkRestrictHom f y n).hom (pushforwardStalkGerm f y U hy s) =
      infinitesimalRestrict f y n U hy s :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (infinitesimalRestrictCocone f y n) (op ⟨U, hy⟩)) s

/-- The homomorphism from the functions on `U` to `𝒪_{Y,y}/𝔪_yⁿ` is that of the morphism from its
spectrum to `Y`. -/
theorem germ_comp_toStalkQuotient_comp_ΓSpecIso_inv (y : Y) (n : ℕ) (U : Y.Opens)
    (hy : y ∈ U) :
    Y.presheaf.germ U y hy ≫ toStalkQuotient y n ≫
        (Scheme.ΓSpecIso (stalkQuotient y n)).inv =
      (infinitesimalBase y n).appLE U ⊤ (top_le_preimage_infinitesimalBase y n U hy) := by
  have hg : Y.presheaf.germ U y hy ≫ (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv =
      (Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy) := by
    rw [← fromSpecStalk_appLE_germ Y U y hy (le_preimage_fromSpecStalk_of_mem y U hy),
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Scheme.ΓSpecIso_inv_naturality, ← Category.assoc, hg, appLE_top_comp_appTop]
  exact appLE_congr_hom rfl U ⊤ _ _

/-- The restriction to `X_n` of the inverse image of a function on `U` is the image of its germ at
`y`. -/
theorem infinitesimalRestrict_app (f : X ⟶ Y) (y : Y) (n : ℕ) (U : Y.Opens) (hy : y ∈ U)
    (t : Γ(Y, U)) :
    infinitesimalRestrict f y n U hy ((f.app U).hom t) =
      infinitesimalBaseRingHom f y n (Y.presheaf.germ U y hy t) := by
  have hsq : (⊤ : (infinitesimalNeighbourhood f y n).Opens) ≤
      (infinitesimalStructure f y n ≫ infinitesimalBase y n) ⁻¹ᵁ U := by
    rw [← infinitesimalι_comp f y n]
    exact top_le_preimage_infinitesimalι f y n U hy
  have hfn : (infinitesimalBase y n).appLE U ⊤ (top_le_preimage_infinitesimalBase y n U hy) ≫
        (infinitesimalStructure f y n).appTop =
      (infinitesimalStructure f y n ≫ infinitesimalBase y n).appLE U ⊤ hsq := by
    exact appLE_top_comp_appTop _ _ _ _
  have key : f.app U ≫ (infinitesimalι f y n).appLE (f ⁻¹ᵁ U) ⊤
        (top_le_preimage_infinitesimalι f y n U hy) =
      Y.presheaf.germ U y hy ≫ toStalkQuotient y n ≫
        (Scheme.ΓSpecIso (stalkQuotient y n)).inv ≫
          (infinitesimalStructure f y n).appTop := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      appLE_congr_hom (infinitesimalι_comp f y n) U ⊤ _ hsq, ← hfn,
      ← germ_comp_toStalkQuotient_comp_ΓSpecIso_inv y n U hy]
    simp only [Category.assoc]
  exact ConcreteCategory.congr_hom key t

/-- The homomorphism `(f_* 𝒪_X)_y ⟶ Γ(X_n, 𝒪)` is one of algebras over `𝒪_{Y,y}`. -/
theorem infinitesimalStalkRestrictHom_toPushforwardStalk (f : X ⟶ Y) (y : Y) (n : ℕ)
    (r : Y.presheaf.stalk y) :
    (infinitesimalStalkRestrictHom f y n).hom ((toPushforwardStalk f y).hom r) =
      infinitesimalBaseRingHom f y n r := by
  obtain ⟨U, hyU, t, ht⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf r
  have hmap : (toPushforwardStalk f y).hom (Y.presheaf.germ U y hyU t) =
      pushforwardStalkGerm f y U hyU ((f.app U).hom t) :=
    ConcreteCategory.congr_hom
      (TopCat.Presheaf.stalkFunctor_map_germ U y hyU f.c) t
  rw [← ht, hmap, infinitesimalStalkRestrictHom_germ, infinitesimalRestrict_app]

/-- The map `(f_* 𝒪_X)_y ⟶ Γ(X_n, 𝒪)` of modules over `𝒪_{Y,y}`, given by restriction of functions.
-/
def infinitesimalStalkRestrict (f : X ⟶ Y) (y : Y) (n : ℕ) :
    pushforwardStalkModule f y →ₗ[Y.presheaf.stalk y] infinitesimalFunctions f y n where
  toFun a := (infinitesimalStalkRestrictHom f y n).hom a
  map_add' a b := map_add _ a b
  map_smul' r a := by
    change (infinitesimalStalkRestrictHom f y n).hom ((toPushforwardStalk f y).hom r * a) =
      infinitesimalBaseRingHom f y n r * (infinitesimalStalkRestrictHom f y n).hom a
    rw [map_mul, infinitesimalStalkRestrictHom_toPushforwardStalk]

/-- `infinitesimalStalkRestrict` sends the germ at `y` of a function on `f ⁻¹ U` to its
restriction to the `n`-th infinitesimal neighbourhood of the fibre. -/
@[simp]
theorem infinitesimalStalkRestrict_germ (f : X ⟶ Y) (y : Y) (n : ℕ) (U : Y.Opens)
    (hy : y ∈ U) (s : Γ(X, f ⁻¹ᵁ U)) :
    infinitesimalStalkRestrict f y n (pushforwardStalkGerm f y U hy s) =
      infinitesimalRestrict f y n U hy s :=
  infinitesimalStalkRestrictHom_germ f y n U hy s

/-- The canonical restriction maps are compatible with the transitions of the inverse system:
restricting to `X_n` and then to `X_m` is restricting to `X_m`, because the transition morphisms
are compatible with the projections `i_n`. -/
theorem infinitesimalFunctionsMap_comp_infinitesimalStalkRestrict (f : X ⟶ Y) (y : Y)
    (m n : ℕ) (h : m ≤ n) :
    (infinitesimalFunctionsMap f y m n h).comp (infinitesimalStalkRestrict f y n) =
      infinitesimalStalkRestrict f y m := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨U, hy, s, rfl⟩ := exists_pushforwardStalkGerm_eq f y a
  change (infinitesimalTransition f y h).appTop.hom
      (infinitesimalStalkRestrict f y n (pushforwardStalkGerm f y U hy s)) =
    infinitesimalStalkRestrict f y m (pushforwardStalkGerm f y U hy s)
  rw [infinitesimalStalkRestrict_germ, infinitesimalStalkRestrict_germ]
  change (infinitesimalTransition f y h).appTop.hom
      (((infinitesimalι f y n).appLE (f ⁻¹ᵁ U) ⊤
        (top_le_preimage_infinitesimalι f y n U hy)).hom s) = _
  rw [← CommRingCat.comp_apply, appLE_top_comp_appTop]
  exact ConcreteCategory.congr_hom
    (appLE_congr_hom (infinitesimalTransition_ι f y h) (f ⁻¹ᵁ U) ⊤ _
      (top_le_preimage_infinitesimalι f y m U hy)) s

/-! ### The comparison map and the statement of the theorem -/

/-- `𝔪_y ^ n` annihilates `Γ(X_n, 𝒪_{X_n})`, hence `𝔪_y ^ n (f_* 𝒪_X)_y` lies in the kernel
of every `𝒪_{Y,y}`-linear map `(f_* 𝒪_X)_y ⟶ Γ(X_n, 𝒪_{X_n})`. -/
theorem pow_smul_top_le_ker (f : X ⟶ Y) (y : Y) (n : ℕ)
    (g : pushforwardStalkModule f y →ₗ[Y.presheaf.stalk y] infinitesimalFunctions f y n) :
    (stalkMaximalIdeal y ^ n) • (⊤ : Submodule (Y.presheaf.stalk y)
        (pushforwardStalkModule f y)) ≤ LinearMap.ker g := by
  refine Submodule.smul_le.mpr fun r hr x _ ↦ ?_
  rw [LinearMap.mem_ker, map_smul, infinitesimalFunctions_smul_def,
    infinitesimalBaseRingHom_eq_zero f y n hr, zero_mul]

/-- The comparison map `(f_* 𝒪_X)_y ^∧ ⟶ limₙ Γ(X_n, 𝒪_{X_n})` assembled from a family of
`𝒪_{Y,y}`-linear maps compatible with the transitions. The `n`-th component of the image of a
Cauchy family is the `n`-th map applied to any representative of its `n`-th component, which is
legitimate because `𝔪_y ^ n` annihilates the target. -/
def stalkCompletionComparison (f : X ⟶ Y) (y : Y)
    (q : ∀ n, pushforwardStalkModule f y →ₗ[Y.presheaf.stalk y] infinitesimalFunctions f y n)
    (hq : ∀ (m n : ℕ) (h : m ≤ n), (infinitesimalFunctionsMap f y m n h).comp (q n) = q m) :
    AdicCompletion (stalkMaximalIdeal y) (pushforwardStalkModule f y) →ₗ[Y.presheaf.stalk y]
      towerLimit (infinitesimalFunctions f y) (infinitesimalFunctionsMap f y) :=
  (towerComparison (infinitesimalFunctions f y) (infinitesimalFunctionsMap f y) q hq).comp
    (ofAdicCompletion (stalkMaximalIdeal y) (fun n ↦ LinearMap.ker (q n))
      (antitone_ker (infinitesimalFunctions f y) (infinitesimalFunctionsMap f y) q hq)
      fun n ↦ pow_smul_top_le_ker f y n (q n))

/-- Every component of the image of an element of the completion comes from `(f_* 𝒪_X)_y`. -/
theorem exists_apply_eq_proj (f : X ⟶ Y) (y : Y)
    (q : ∀ n, pushforwardStalkModule f y →ₗ[Y.presheaf.stalk y] infinitesimalFunctions f y n)
    (hq : ∀ (m n : ℕ) (h : m ≤ n), (infinitesimalFunctionsMap f y m n h).comp (q n) = q m)
    (z : AdicCompletion (stalkMaximalIdeal y) (pushforwardStalkModule f y)) (n : ℕ) :
    ∃ a : pushforwardStalkModule f y,
      q n a = towerLimit.proj n (stalkCompletionComparison f y q hq z) := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective
    (stalkMaximalIdeal y ^ n • (⊤ : Submodule (Y.presheaf.stalk y)
      (pushforwardStalkModule f y))) (z.val n)
  refine ⟨a, ?_⟩
  rw [towerLimit.proj_apply, show (stalkCompletionComparison f y q hq z :
      ∀ k, infinitesimalFunctions f y k) n =
    quotKerEmbed (infinitesimalFunctions f y) q n
      (Submodule.factor (pow_smul_top_le_ker f y n (q n)) (z.val n)) from rfl,
    ← ha]
  rfl

/-- There are linear maps `(f_* 𝒪_X)_y ⟶ Γ(X_n, 𝒪)`, given by restriction of functions, such that
the map from the completion of the stalk to the limit of the `Γ(X_n, 𝒪)` is bijective. -/
def IsFormalFunctionsStalk (f : X ⟶ Y) (y : Y) : Prop :=
  ∃ (q : ∀ n, pushforwardStalkModule f y →ₗ[Y.presheaf.stalk y] infinitesimalFunctions f y n)
    (hq : ∀ (m n : ℕ) (h : m ≤ n), (infinitesimalFunctionsMap f y m n h).comp (q n) = q m),
    (∀ (n : ℕ) (U : Y.Opens) (hy : y ∈ U) (s : Γ(X, f ⁻¹ᵁ U)),
        q n (pushforwardStalkGerm f y U hy s) = infinitesimalRestrict f y n U hy s) ∧
      Function.Bijective (stalkCompletionComparison f y q hq)

/-- The canonical comparison map `(f_* 𝒪_X)_y ^∧ ⟶ limₙ Γ(X_n, 𝒪_{X_n})`, assembled from the
canonical restriction maps `DCAG.FormalFunctions.infinitesimalStalkRestrict`. The theorem on formal
functions ([Stacks, Tag 02OD]), in degree zero and for the structure sheaf, says that this map is
bijective. -/
abbrev canonicalStalkComparison (f : X ⟶ Y) (y : Y) :
    AdicCompletion (stalkMaximalIdeal y) (pushforwardStalkModule f y) →ₗ[Y.presheaf.stalk y]
      towerLimit (infinitesimalFunctions f y) (infinitesimalFunctionsMap f y) :=
  stalkCompletionComparison f y (infinitesimalStalkRestrict f y)
    (infinitesimalFunctionsMap_comp_infinitesimalStalkRestrict f y)

/-- If the canonical map from the completion to the limit is bijective, then the property holds. -/
theorem isFormalFunctionsStalk_of_bijective (f : X ⟶ Y) (y : Y)
    (hbij : Function.Bijective (canonicalStalkComparison f y)) :
    IsFormalFunctionsStalk f y :=
  ⟨infinitesimalStalkRestrict f y,
    infinitesimalFunctionsMap_comp_infinitesimalStalkRestrict f y,
    fun n U hy s ↦ infinitesimalStalkRestrict_germ f y n U hy s, hbij⟩

/-- Let `c` be such that the kernel of `(f_* 𝒪_X)_y ⟶ Γ(X_n, 𝒪)` lies in `𝔪_y^{n-c} (f_* 𝒪_X)_y` for
`n ≥ c`, and the image of `Γ(X_k, 𝒪) ⟶ Γ(X_n, 𝒪)` is that of the stalk for `k ≥ n + c`.  Then the
completion of the stalk is the limit of the `Γ(X_n, 𝒪)`. -/
theorem isFormalFunctionsStalk_of_uniformBounds (f : X ⟶ Y) (y : Y) (c : ℕ)
    (hker : ∀ n : ℕ, c ≤ n →
      LinearMap.ker (infinitesimalStalkRestrict f y n) ≤
        stalkMaximalIdeal y ^ (n - c) • (⊤ : Submodule (Y.presheaf.stalk y)
          (pushforwardStalkModule f y)))
    (hrange : ∀ (n k : ℕ) (h : n ≤ k), n + c ≤ k →
      LinearMap.range (infinitesimalFunctionsMap f y n k h) =
        LinearMap.range (infinitesimalStalkRestrict f y n)) :
    IsFormalFunctionsStalk f y :=
  isFormalFunctionsStalk_of_bijective f y
    (adicCompletionEquivTowerLimit (infinitesimalFunctions f y) (infinitesimalFunctionsMap f y)
      (infinitesimalStalkRestrict f y) (stalkMaximalIdeal y) c
      (infinitesimalFunctionsMap_comp_infinitesimalStalkRestrict f y)
      (fun n ↦ pow_smul_top_le_ker f y n (infinitesimalStalkRestrict f y n)) hker
      hrange).bijective

/-! ### Idempotent functions on the fibre -/

/-- The idempotent functions on the `X_n` that lift an idempotent function on the fibre. -/
def infinitesimalIdempotentFamily (f : X ⟶ Y) (y : Y) (e : Γ(f.fiber y, ⊤))
    (he : IsIdempotentElem e) : (n : ℕ) → infinitesimalFunctions f y n
  | 0 => infinitesimalFunctionsMap f y 0 1 (Nat.zero_le 1)
      (infinitesimalIdempotent f y e he 0).1
  | n + 1 => (infinitesimalIdempotent f y e he n).1

/-- These idempotent functions are compatible with restriction. -/
theorem infinitesimalIdempotentFamily_restrict (f : X ⟶ Y) (y : Y) (e : Γ(f.fiber y, ⊤))
    (he : IsIdempotentElem e) (n : ℕ) :
    infinitesimalFunctionsMap f y n (n + 1) (Nat.le_succ n)
        (infinitesimalIdempotentFamily f y e he (n + 1)) =
      infinitesimalIdempotentFamily f y e he n := by
  cases n with
  | zero => rfl
  | succ k => exact infinitesimalIdempotent_restrict f y e he k

/-- The fibre lies over every open neighbourhood of `y`. -/
theorem top_le_preimage_fiberι (f : X ⟶ Y) (y : Y) (U : Y.Opens) (hy : y ∈ U) :
    (⊤ : (f.fiber y).Opens) ≤ f.fiberι y ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  intro x _
  change f.base ((f.fiberι y).base x) ∈ U
  rw [← Scheme.Hom.comp_apply, Scheme.Hom.fiber_fac]
  simpa using hy

/-- The first infinitesimal neighbourhood sits over an open neighbourhood of `y` compatibly with
the identification `X_y ≅ X_1`: restricting a function on `f ⁻¹ U` to `X_1` and then transporting
to the fibre is restricting it to the fibre. -/
theorem appTop_infinitesimalRestrict_one (f : X ⟶ Y) (y : Y) (U : Y.Opens) (hy : y ∈ U)
    (s : Γ(X, f ⁻¹ᵁ U)) :
    (fiberIsoInfinitesimalNeighbourhoodOne f y).hom.appTop.hom
        (infinitesimalRestrict f y 1 U hy s) =
      ((f.fiberι y).appLE (f ⁻¹ᵁ U) ⊤ (top_le_preimage_fiberι f y U hy)).hom s := by
  have hcomp : (fiberIsoInfinitesimalNeighbourhoodOne f y).hom ≫ infinitesimalι f y 1 =
      f.fiberι y := pullback.lift_fst _ _ _
  have h2 : ((infinitesimalι f y 1).appLE (f ⁻¹ᵁ U) ⊤
        (top_le_preimage_infinitesimalι f y 1 U hy) ≫
      (fiberIsoInfinitesimalNeighbourhoodOne f y).hom.appTop) =
      (f.fiberι y).appLE (f ⁻¹ᵁ U) ⊤ (top_le_preimage_fiberι f y U hy) := by
    exact (appLE_top_comp_appTop _ _ _ _).trans (appLE_congr_hom hcomp _ _ _ _)
  exact congr($(h2).hom s)

/-- Let the completion of `(f_* 𝒪_X)_y` be the limit of the `Γ(X_n, 𝒪)`.  Then every idempotent
function on the fibre over `y` is the restriction of a function on `f⁻¹(U)`, for some open `U` that
contains `y`. -/
theorem exists_section_appLE_fiber_eq_of_isFormalFunctionsStalk (f : X ⟶ Y) (y : Y)
    (hFF : IsFormalFunctionsStalk f y) (e : Γ(f.fiber y, ⊤)) (he : IsIdempotentElem e) :
    ∃ (U : Y.Opens) (hy : y ∈ U) (a : Γ(X, f ⁻¹ᵁ U)),
      ((f.fiberι y).appLE (f ⁻¹ᵁ U) ⊤ (top_le_preimage_fiberι f y U hy)).hom a = e := by
  obtain ⟨q, hq, hnorm, hbij⟩ := hFF
  obtain ⟨z, hz⟩ := exists_towerLimit_of_succ f y (infinitesimalIdempotentFamily f y e he)
    (infinitesimalIdempotentFamily_restrict f y e he)
  obtain ⟨w, hw⟩ := hbij.2 z
  obtain ⟨α, hα⟩ := exists_apply_eq_proj f y q hq w 1
  obtain ⟨U, hy, s, hs⟩ := exists_pushforwardStalkGerm_eq f y α
  refine ⟨U, hy, s, ?_⟩
  have h1 : infinitesimalRestrict f y 1 U hy s = (infinitesimalIdempotent f y e he 0).1 := by
    rw [← hnorm 1 U hy s, hs, hα, hw, towerLimit.proj_apply]
    exact congrFun hz 1
  rw [← appTop_infinitesimalRestrict_one f y U hy s, h1,
    infinitesimalIdempotent_zero f y e he]

/-- Let the completion of `(f_* 𝒪_X)_y` be the limit of the `Γ(X_n, 𝒪)`.  Then every idempotent
function on the fibre over `y` extends to a neighborhood. -/
theorem extendsOverNeighbourhood_of_isFormalFunctionsStalk (f : X ⟶ Y) (y : Y)
    (hFF : IsFormalFunctionsStalk f y) (e : Γ(f.fiber y, ⊤)) (he : IsIdempotentElem e) :
    DCAG.AlgebraicGeometry.Fibres.ExtendsOverNeighbourhood f y e := by
  obtain ⟨U, hy, a, ha⟩ := exists_section_appLE_fiber_eq_of_isFormalFunctionsStalk f y hFF e he
  exact ⟨U, hy, a, ha⟩

end DCAG.FormalFunctions

end
