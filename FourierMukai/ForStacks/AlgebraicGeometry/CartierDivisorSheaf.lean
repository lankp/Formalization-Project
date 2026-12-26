/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.SiteConverse
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyTrivialInvertible.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.CartierWeilDivisor
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.BasicOpenVanishing
public import StacksFrontier.AlgebraicGeometry.Meromorphic.TensorComparison

/-!
# The invertible module of a Cartier divisor

Let `X` be a scheme and `𝒦_X` its sheaf of total quotient rings. A Cartier divisor `D` is a global
section of `𝒦_X^*/𝒪_X^*` (AxiomMath's `AlgebraicGeometry.Scheme.CartierDivisor`); over the members
of an open covering it is given by units `v` of `𝒦_X`, its local equations. The `𝒪_X`-module
`𝒪_X(D)` is the submodule of `𝒦_X` of the sections `t` with `t v ∈ 𝒪_X` for every local equation
`v` of `D` ([GW20, (11.12)]), so that `𝒪_X(D) = 𝒪_X v⁻¹` where `v` is defined.

## Main definitions

* `AlgebraicGeometry.Scheme.CartierDivisor.IsLocalEquation`: local equations of a divisor.
* `AlgebraicGeometry.Scheme.CartierDivisor.sheaf`: the module `𝒪_X(D)`.
* `AlgebraicGeometry.IsDivisorEmbedding`: a morphism `M ⟶ 𝒦_X` with image `𝒪_X(D)`.

## Main results

* `AlgebraicGeometry.Scheme.CartierDivisor.mem_submodule_iff`: `𝒪_X(D)` in terms of one local
  equation.
* `AlgebraicGeometry.IsDivisorEmbedding.nonempty_iso`: a module with such an embedding is
  isomorphic to `𝒪_X(D)`.
* `AlgebraicGeometry.IsDivisorEmbedding.isInvertible`,
  `AlgebraicGeometry.isDivisorEmbedding_ι`: `𝒪_X(D)` is invertible.

## References

* [GW20] U. Görtz, T. Wedhorn, *Algebraic geometry I*, (11.11), (11.12).
* [Stacks Project, Tag 02AR](https://stacks.math.columbia.edu/tag/02AR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}}

/-- The ring `𝒦_X(V)` of sections of the sheaf of total quotient rings. An abbreviation, so that its
ring structure is found. -/
abbrev sectionsK (X : Scheme.{u}) (V : X.Opens) : CommRingCat.{u} :=
  X.totalQuotientSheaf.obj.obj (op V)

@[inherit_doc sectionsK] scoped notation3:max "𝒦(" X ", " V ")" => sectionsK X V

/-- The restriction map `𝒦_X(V) → 𝒦_X(W)`. An abbreviation for the restriction of the sheaf. -/
abbrev resK {V W : X.Opens} (h : W ≤ V) : 𝒦(X, V) →+* 𝒦(X, W) :=
  (X.totalQuotientSheaf.obj.map (homOfLE h).op).hom

/-- The map `𝒪_X(V) → 𝒦_X(V)`. An abbreviation for the sections of AxiomMath's
`AlgebraicGeometry.Scheme.toTotalQuotientSheaf`. -/
abbrev toK (V : X.Opens) : Γ(X, V) →+* 𝒦(X, V) := (X.toTotalQuotientSheaf.hom.app (op V)).hom

/-- `𝒪_X → 𝒦_X` is compatible with restriction. -/
theorem resK_toK {V W : X.Opens} (h : W ≤ V) (a : Γ(X, V)) :
    resK h (toK V a) = toK W (X.presheaf.map (homOfLE h).op a) :=
  (ConcreteCategory.congr_hom (X.toTotalQuotientSheaf.hom.naturality (homOfLE h).op) a).symm

/-- Restricting twice is restricting once. -/
theorem resK_resK {V W W' : X.Opens} (h : W ≤ V) (h' : W' ≤ W) (a : 𝒦(X, V)) :
    resK h' (resK h a) = resK (h'.trans h) a :=
  (ConcreteCategory.congr_hom (X.totalQuotientSheaf.obj.map_comp (homOfLE h).op (homOfLE h').op)
    a).symm

/-- `𝒪_X(V) → 𝒦_X(V)` is injective. -/
theorem toK_injective (V : X.Opens) : Function.Injective (toK V) :=
  toTotalQuotientSheaf_app_injective X V

/-- Sections of `𝒦_X` that agree locally are equal. -/
theorem sectionK_ext {V : X.Opens} {s t : 𝒦(X, V)}
    (h : ∀ x ∈ V, ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧ resK hW s = resK hW t) : s = t := by
  choose! W hW hx hst using h
  refine TopCat.Sheaf.eq_of_locally_eq' X.totalQuotientSheaf (fun x : V ↦ W x) V
    (fun x ↦ homOfLE (hW x x.2)) (fun x hx' ↦ ?_) s t fun x ↦ hst x x.2
  exact Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx x hx'⟩

/-- A section of `𝒦_X` that is locally a section of `𝒪_X` is a section of `𝒪_X`. -/
theorem mem_range_toK_of_locally {V : X.Opens} (t : 𝒦(X, V))
    (h : ∀ x ∈ V, ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧ resK hW t ∈ (toK W).range) :
    t ∈ (toK V).range := by
  choose! W hW hx a ha using h
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf (fun x : V ↦ W x) V
    (fun x ↦ homOfLE (hW x x.2)) (fun x hx' ↦ Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx x hx'⟩)
    (fun x ↦ a x) (fun x y ↦ by
      refine toK_injective _ ?_
      have h₁ := resK_toK (inf_le_left : W x ⊓ W y ≤ W x) (a x)
      have h₂ := resK_toK (inf_le_right : W x ⊓ W y ≤ W y) (a y)
      rw [ha x x.2, resK_resK] at h₁
      rw [ha y y.2, resK_resK] at h₂
      exact h₁.symm.trans h₂)
  refine ⟨s, sectionK_ext fun x hx' ↦ ⟨W x, hW x hx', hx x hx', ?_⟩⟩
  exact (resK_toK (hW x hx') s).trans ((congrArg (toK (W x)) (hs ⟨x, hx'⟩)).trans (ha x hx'))

/-- `v ∈ 𝒦_X(V)^*` is a local equation of the Cartier divisor `D` over `V`: the restriction of `D`
to `V` is the class of `v` in `𝒦_X^*/𝒪_X^*`. -/
def Scheme.CartierDivisor.IsLocalEquation (D : X.CartierDivisor) (V : X.Opens) (v : 𝒦(X, V)ˣ) :
    Prop :=
  (rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op V) (Additive.ofMul v) =
    (unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map (homOfLE le_top).op D

variable {D : X.CartierDivisor}

/-- `v` is a local equation of `D` over `V` if and only if its class is the restriction of `D`. -/
theorem Scheme.CartierDivisor.isLocalEquation_iff {V : X.Opens} {v : 𝒦(X, V)ˣ} :
    D.IsLocalEquation V v ↔
      (rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op V) (Additive.ofMul v) =
        (unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map (homOfLE le_top).op D :=
  Iff.rfl

/-- The restriction of a local equation is a local equation. -/
theorem Scheme.CartierDivisor.IsLocalEquation.res {V W : X.Opens} {v : 𝒦(X, V)ˣ}
    (hv : D.IsLocalEquation V v) (h : W ≤ V) :
    D.IsLocalEquation W (Units.map (resK h).toMonoidHom v) :=
  rawUnitGroupQuotientMap_app_map_eq h D hv

/-- A Cartier divisor has a local equation near every point. -/
private theorem Scheme.CartierDivisor.exists_isLocalEquation (D : X.CartierDivisor) (x : X) :
    ∃ (V : X.Opens) (v : 𝒦(X, V)ˣ), x ∈ V ∧ D.IsLocalEquation V v := by
  obtain ⟨V, hVle, ⟨c, hc⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp
    (isLocallySurjective_toSheafify_addCommGrpCat
      (cokernel (unitGroupMap X.toTotalQuotientSheaf))) ⊤ D x (by simp)
  obtain ⟨v, hv⟩ := (AddCommGrpCat.epi_iff_surjective
    ((cokernel.π (unitGroupMap X.toTotalQuotientSheaf)).app (op V))).mp inferInstance c
  refine ⟨V, Additive.toMul v, hxV, ?_⟩
  change (toSheafify (Opens.grothendieckTopology X)
    (cokernel (unitGroupMap X.toTotalQuotientSheaf))).app (op V)
      ((cokernel.π (unitGroupMap X.toTotalQuotientSheaf)).app (op V) v) = _
  rw [hv]
  exact hc

/-- The quotient of two local equations of a divisor over the same open set is a section of
`𝒪_X`. -/
theorem inv_mul_mem_range_of_isLocalEquation {V : X.Opens} {v w : 𝒦(X, V)ˣ}
    (hv : D.IsLocalEquation V v) (hw : D.IsLocalEquation V w) :
    ((v⁻¹ * w : 𝒦(X, V)ˣ) : 𝒦(X, V)) ∈ (toK V).range := by
  let g := unitGroupMap X.toTotalQuotientSheaf
  let z : (unitGroupPresheaf X.totalQuotientSheaf).obj (op V) := Additive.ofMul (v⁻¹ * w)
  have hz : (rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op V) z = 0 := by
    let q := ((rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op V)).hom
    let v' : (unitGroupPresheaf X.totalQuotientSheaf).obj (op V) := Additive.ofMul v
    let w' : (unitGroupPresheaf X.totalQuotientSheaf).obj (op V) := Additive.ofMul w
    have h : q (-v' + w') = 0 := by
      rw [map_add, map_neg]
      exact (congrArg₂ (fun a b ↦ -a + b) hv hw).trans (neg_add_cancel _)
    exact h
  refine mem_range_toK_of_locally _ fun x hx ↦ ?_
  have hloc := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (toSheafify (Opens.grothendieckTopology X) (cokernel g)) ((cokernel.π g).app (op V) z) 0
      (hz.trans (map_zero _).symm)
  obtain ⟨W, i, hi, hxW⟩ := hloc x hx
  refine ⟨W, i.le, hxW, ?_⟩
  have hi' : (cokernel.π g).app (op W)
      ((unitGroupPresheaf X.totalQuotientSheaf).map i.op z) = 0 := by
    refine (ConcreteCategory.congr_hom ((cokernel.π g).naturality i.op) z).trans ?_
    exact hi.trans (map_zero _)
  have hex := (ShortComplex.cokernelSequence_exact g).map ((evaluation _ _).obj (op W))
  obtain ⟨u, hu⟩ := (ShortComplex.ab_exact_iff _).1 hex _ hi'
  exact ⟨((Additive.toMul u : (Γ(X, W))ˣ) : Γ(X, W)), congrArg
    (fun a : (unitGroupPresheaf X.totalQuotientSheaf).obj (op W) ↦
      ((Additive.toMul a : 𝒦(X, W)ˣ) : 𝒦(X, W))) hu⟩

/-- `𝒪_X(D)` as a submodule of `𝒦_X` ([GW20, (11.12)]): the sections `t` such that `t v` is a
section of `𝒪_X` for every local equation `v` of `D`. -/
def Scheme.CartierDivisor.submodule (D : X.CartierDivisor) :
    (totalQuotientSheafAsModule X).Submodule where
  obj V :=
    { carrier := {t : 𝒦(X, V.unop) | ∀ (W : X.Opens) (hW : W ≤ V.unop) (v : 𝒦(X, W)ˣ),
        D.IsLocalEquation W v → resK hW t * v ∈ (toK W).range}
      zero_mem' W hW v _ := by
        refine ⟨0, ?_⟩
        rw [map_zero]
        exact ((congrArg (· * (v : 𝒦(X, W))) (map_zero (resK hW))).trans (zero_mul _)).symm
      add_mem' {s t} hs ht W hW v hv := by
        refine (congrArg (· ∈ (toK W).range) ?_).mpr (add_mem (hs W hW v hv) (ht W hW v hv))
        exact (congrArg (· * (v : 𝒦(X, W))) (map_add (resK hW) s t)).trans (add_mul _ _ _)
      smul_mem' r t ht W hW v hv := by
        refine (congrArg (· ∈ (toK W).range) ?_).mpr (mul_mem
          ⟨X.presheaf.map (homOfLE hW).op r, (resK_toK hW r).symm⟩ (ht W hW v hv))
        exact (congrArg (· * (v : 𝒦(X, W))) (map_mul (resK hW) (toK V.unop r) t)).trans
          (mul_assoc _ _ _) }
  map {V V'} i t ht W hW v hv := by
    refine (congrArg (· ∈ (toK W).range) ?_).mpr (ht W (hW.trans i.unop.le) v hv)
    exact congrArg (· * (v : 𝒦(X, W))) (resK_resK i.unop.le hW t)
  isSheaf V t ht W hW v hv := by
    refine mem_range_toK_of_locally _ fun x hx ↦ ?_
    obtain ⟨U, i, hi, hxU⟩ := ht x (hW hx)
    refine ⟨U ⊓ W, inf_le_right, ⟨hxU, hx⟩, ?_⟩
    refine (congrArg (· ∈ (toK (U ⊓ W)).range) ?_).mpr
      (hi (U ⊓ W) inf_le_left _ (hv.res inf_le_right))
    exact (map_mul (resK _) _ _).trans (congrArg₂ (· * ·) ((resK_resK hW inf_le_right t).trans
      (resK_resK i.le inf_le_left t).symm) rfl)

/-- **`𝒪_X(D) = 𝒪_X v⁻¹` over an open set where `D` has the local equation `v`**
([GW20, (11.12)]). -/
theorem Scheme.CartierDivisor.mem_submodule_iff {V U : X.Opens} (hV : V ≤ U) {v : 𝒦(X, U)ˣ}
    (hv : D.IsLocalEquation U v) (t : 𝒦(X, V)) :
    t ∈ D.submodule.obj (op V) ↔ t * resK hV v ∈ (toK V).range := by
  constructor
  · intro h
    refine (congrArg (· ∈ (toK V).range) ?_).mpr (h V le_rfl _ (hv.res hV))
    refine congrArg (· * _) ?_
    exact (ConcreteCategory.congr_hom (X.totalQuotientSheaf.obj.map_id (op V)) t).symm
  · intro h W hW w hw
    have h₁ := inv_mul_mem_range_of_isLocalEquation (hv.res (hW.trans hV)) hw
    have h₂ : resK hW (t * resK hV v) ∈ (toK W).range := by
      obtain ⟨a, ha⟩ := h
      exact ⟨_, (resK_toK hW a).symm.trans (congrArg (resK hW) ha)⟩
    refine (congrArg (· ∈ (toK W).range) ?_).mpr (mul_mem h₂ h₁)
    have h₃ : resK hW (t * resK hV v) =
        resK hW t * ((Units.map (resK (hW.trans hV)).toMonoidHom v : 𝒦(X, W)ˣ) : 𝒦(X, W)) :=
      (map_mul (resK hW) t _).trans (congrArg (resK hW t * ·) (resK_resK hV hW v))
    rw [h₃, mul_assoc, ← Units.val_mul, mul_inv_cancel_left]

/-- **The `𝒪_X`-module `𝒪_X(D)` of a Cartier divisor `D`** ([GW20, (11.12)]). -/
def Scheme.CartierDivisor.sheaf (D : X.CartierDivisor) : X.Modules := D.submodule.toSheafOfModules

/-- The map on sections over `V` of a morphism `M ⟶ 𝒦_X`. An abbreviation that fixes the target as a
ring. -/
abbrev appK {M : X.Modules} (j : M ⟶ (totalQuotientSheafAsModule X : X.Modules)) (V : X.Opens)
    (m : Γ(M, V)) : 𝒦(X, V) := Scheme.Modules.Hom.app j V m

/-- `appK` is linear. -/
theorem appK_smul {M : X.Modules} (j : M ⟶ (totalQuotientSheafAsModule X : X.Modules))
    (V : X.Opens) (a : Γ(X, V)) (m : Γ(M, V)) : appK j V (a • m) = toK V a * appK j V m :=
  (j.val.app (op V)).hom.map_smul a m

/-- `appK` is compatible with restriction. -/
theorem appK_map {M : X.Modules} (j : M ⟶ (totalQuotientSheafAsModule X : X.Modules))
    {V W : X.Opens} (h : W ≤ V) (m : Γ(M, V)) :
    appK j W (M.presheaf.map (homOfLE h).op m) = resK h (appK j V m) :=
  PresheafOfModules.naturality_apply j.val (homOfLE h).op m

/-- The morphism `j : M ⟶ 𝒦_X` is an embedding with divisor `D`: it is injective, and near every
point `M` has a generator `l` such that `j(l)` is the inverse of a local equation of `D`. Its image
is then `𝒪_X(D)` (`IsDivisorEmbedding.range`). -/
structure IsDivisorEmbedding {M : X.Modules} (j : M ⟶ (totalQuotientSheafAsModule X : X.Modules))
    (D : X.CartierDivisor) : Prop where
  /-- `j` is injective on sections. -/
  injective : ∀ V : X.Opens, Function.Injective (appK j V)
  /-- Local generators correspond to local equations. -/
  exists_generator : ∀ x : X, ∃ (V : X.Opens) (_ : x ∈ V) (l : Γ(M, V)) (v : 𝒦(X, V)ˣ),
    D.IsLocalEquation V v ∧ appK j V l * v = 1 ∧ ∀ (W : X.Opens) (h : W ≤ V) (m : Γ(M, W)),
      ∃ a : Γ(X, W), m = a • M.presheaf.map (homOfLE h).op l

namespace IsDivisorEmbedding

variable {M : X.Modules} {j : M ⟶ (totalQuotientSheafAsModule X : X.Modules)}

/-- A section of `𝒪_X(D)` is locally in the image of an embedding with divisor `D`. -/
private theorem exists_appK_eq_resK (hj : IsDivisorEmbedding j D) {V : X.Opens} {t : 𝒦(X, V)}
    (ht : t ∈ D.submodule.obj (op V)) {x : X} (hx : x ∈ V) :
    ∃ (W : X.Opens) (hW : W ≤ V) (_ : x ∈ W) (m : Γ(M, W)), appK j W m = resK hW t := by
  obtain ⟨U, hxU, l, v, hv, hl, -⟩ := hj.exists_generator x
  obtain ⟨a, ha⟩ := ht (V ⊓ U) inf_le_left _ (hv.res inf_le_right)
  refine ⟨V ⊓ U, inf_le_left, ⟨hx, hxU⟩, a • M.presheaf.map (homOfLE inf_le_right).op l, ?_⟩
  rw [appK_smul, ha, appK_map j inf_le_right l, mul_assoc]
  have h₁ : (((Units.map (resK (inf_le_right : V ⊓ U ≤ U)).toMonoidHom) v : 𝒦(X, V ⊓ U)ˣ) :
      𝒦(X, V ⊓ U)) * resK inf_le_right (appK j U l) = 1 :=
    map_mul_eq_one (resK inf_le_right) ((mul_comm _ _).trans hl)
  rw [h₁, mul_one]

/-- A section of `𝒦_X` that is locally in the image of an embedding is in the image. -/
private theorem exists_appK_eq_of_locally (hj : IsDivisorEmbedding j D) {V : X.Opens} (t : 𝒦(X, V))
    (h : ∀ x ∈ V, ∃ (W : X.Opens) (hW : W ≤ V) (_ : x ∈ W) (m : Γ(M, W)),
      appK j W m = resK hW t) : ∃ m : Γ(M, V), appK j V m = t := by
  choose! W hW hx m hm using h
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨M.presheaf, M.isSheaf⟩
    (fun x : V ↦ W x) V (fun x ↦ homOfLE (hW x x.2))
    (fun x hx' ↦ Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx x hx'⟩) (fun x ↦ m x) (fun x y ↦ by
      refine hj.injective _ ?_
      refine (appK_map j (inf_le_left : W x ⊓ W y ≤ W x) (m x)).trans (Eq.trans ?_
        (appK_map j (inf_le_right : W x ⊓ W y ≤ W y) (m y)).symm)
      rw [hm x x.2, hm y y.2, resK_resK, resK_resK])
  exact ⟨s, sectionK_ext fun x hx' ↦ ⟨W x, hW x hx', hx x hx',
    (appK_map j (hW x hx') s).symm.trans
      ((congrArg (appK j (W x)) (hs ⟨x, hx'⟩)).trans (hm x hx'))⟩⟩

/-- The image of an embedding with divisor `D` is contained in `𝒪_X(D)`. -/
private theorem appK_mem_submodule (hj : IsDivisorEmbedding j D) {V : X.Opens} (m : Γ(M, V)) :
    appK j V m ∈ D.submodule.obj (op V) := by
  intro W hW v hv
  refine mem_range_toK_of_locally _ fun x hx ↦ ?_
  obtain ⟨U, hxU, l, w, hw, hl, hgen⟩ := hj.exists_generator x
  refine ⟨W ⊓ U, inf_le_left, ⟨hx, hxU⟩, ?_⟩
  obtain ⟨a, ha⟩ := hgen (W ⊓ U) inf_le_right
    (M.presheaf.map (homOfLE (inf_le_left.trans hW : W ⊓ U ≤ V)).op m)
  obtain ⟨b, hb⟩ := inv_mul_mem_range_of_isLocalEquation
    (hw.res (inf_le_right : W ⊓ U ≤ U)) (hv.res inf_le_left)
  refine ⟨a * b, ?_⟩
  have h₁ : resK (inf_le_left.trans hW : W ⊓ U ≤ V) (appK j V m) =
      toK _ a * resK inf_le_right (appK j U l) := by
    rw [← appK_map, ha, appK_smul, appK_map]
  have h₂ : resK (inf_le_right : W ⊓ U ≤ U) (appK j U l) =
      (((Units.map (resK (inf_le_right : W ⊓ U ≤ U)).toMonoidHom w)⁻¹ : 𝒦(X, W ⊓ U)ˣ) :
        𝒦(X, W ⊓ U)) :=
    Units.eq_inv_of_mul_eq_one_left (map_mul_eq_one (resK inf_le_right) ((mul_comm _ _).trans hl))
  have h₃ : resK (inf_le_left : W ⊓ U ≤ W) (resK hW (appK j V m) * v) =
      resK (inf_le_left.trans hW) (appK j V m) *
        ((Units.map (resK (inf_le_left : W ⊓ U ≤ W)).toMonoidHom v : 𝒦(X, W ⊓ U)ˣ) :
          𝒦(X, W ⊓ U)) :=
    (map_mul (resK inf_le_left) _ _).trans (congrArg (· * _) (resK_resK hW inf_le_left _))
  rw [h₃, h₁, h₂, mul_assoc, ← Units.val_mul, map_mul, hb]

/-- The image of an embedding with divisor `D` is `𝒪_X(D)`. -/
theorem range (hj : IsDivisorEmbedding j D) (V : X.Opens) (t : 𝒦(X, V)) :
    t ∈ D.submodule.obj (op V) ↔ ∃ m : Γ(M, V), appK j V m = t := by
  refine ⟨fun ht ↦ hj.exists_appK_eq_of_locally t fun x hx ↦ hj.exists_appK_eq_resK ht hx, ?_⟩
  rintro ⟨m, rfl⟩
  exact hj.appK_mem_submodule m

/-- **A module that embeds in `𝒦_X` with divisor `D` is isomorphic to `𝒪_X(D)`.** -/
theorem nonempty_iso (hj : IsDivisorEmbedding j D) : Nonempty (M ≅ D.sheaf) := by
  let φ : M ⟶ D.sheaf :=
    ⟨PresheafOfModules.homMk
      { app V := AddCommGrpCat.ofHom
          ((j.val.app V).hom.toAddMonoidHom.codRestrict (D.submodule.obj V).toAddSubmonoid
            fun m ↦ (hj.range V.unop _).2 ⟨m, rfl⟩)
        naturality V V' i := by
          ext m
          exact Subtype.ext (PresheafOfModules.naturality_apply j.val i m) }
      fun V a m ↦ Subtype.ext ((j.val.app V).hom.map_smul a m)⟩
  have hφ (V : X.Opens) : Function.Bijective (Scheme.Modules.Hom.app φ V) := by
    refine ⟨fun a b h ↦ hj.injective V (congrArg Subtype.val h), fun t ↦ ?_⟩
    obtain ⟨m, hm⟩ := (hj.range V t.1).1 t.2
    exact ⟨m, Subtype.ext hm⟩
  have : IsIso φ := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    exact fun V ↦ (ConcreteCategory.isIso_iff_bijective _).2 (hφ V)
  exact ⟨asIso φ⟩

end IsDivisorEmbedding

/-! ### `𝒪_X(D)` is invertible -/

variable (D) in
/-- The inclusion of `𝒪_X(D)` in `𝒦_X`. -/
def Scheme.CartierDivisor.ι : D.sheaf ⟶ (totalQuotientSheafAsModule X : X.Modules) := D.submodule.ι

/-- The inclusion of `𝒪_X(D)` in `𝒦_X` is an embedding with divisor `D`. -/
theorem isDivisorEmbedding_ι (D : X.CartierDivisor) : IsDivisorEmbedding D.ι D := by
  refine ⟨fun V a b h ↦ Subtype.ext h, fun x ↦ ?_⟩
  obtain ⟨V, v, hx, hv⟩ := Scheme.CartierDivisor.exists_isLocalEquation D x
  have hid : resK (le_refl V) (v : 𝒦(X, V)) = v :=
    ConcreteCategory.congr_hom (X.totalQuotientSheaf.obj.map_id (op V)) _
  have hl : ((v⁻¹ : 𝒦(X, V)ˣ) : 𝒦(X, V)) ∈ D.submodule.obj (op V) := by
    refine (Scheme.CartierDivisor.mem_submodule_iff le_rfl hv _).2 ⟨1, ?_⟩
    rw [map_one]
    exact ((congrArg (_ * ·) hid).trans v.inv_mul).symm
  refine ⟨V, hx, ⟨_, hl⟩, v, hv, v.inv_mul, fun W h m ↦ ?_⟩
  obtain ⟨a, ha⟩ := (Scheme.CartierDivisor.mem_submodule_iff h hv m.1).1 m.2
  refine ⟨a, Subtype.ext ?_⟩
  change (m.1 : 𝒦(X, W)) = toK W a * resK h ((v⁻¹ : 𝒦(X, V)ˣ) : 𝒦(X, V))
  have h₁ : resK h (v : 𝒦(X, V)) * resK h ((v⁻¹ : 𝒦(X, V)ˣ) : 𝒦(X, V)) = 1 :=
    map_mul_eq_one (resK h) v.mul_inv
  have h₂ (t : 𝒦(X, W)) : t = t * resK h (v : 𝒦(X, V)) * resK h ((v⁻¹ : 𝒦(X, V)ˣ) : 𝒦(X, V)) := by
    rw [mul_assoc, h₁, mul_one]
  exact (h₂ m.1).trans (congrArg (· * _) ha.symm)

/-- **A module that embeds in `𝒦_X` with divisor `D` is invertible**; in particular `𝒪_X(D)` is. -/
theorem IsDivisorEmbedding.isInvertible {M : X.Modules}
    {j : M ⟶ (totalQuotientSheafAsModule X : X.Modules)} (hj : IsDivisorEmbedding j D) :
    Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M := by
  choose V hx l v hv hl hgen using hj.exists_generator
  refine Stacks.SheafOfModules.isInvertible_of_coversTop_nonempty_iso_unit X.presheaf
    X.ringCatSheaf.2 M (X := V) ((Opens.coversTop_iff _ _).2
      (IsOpenCover.mk (top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hx x⟩))) fun x ↦
    ⟨Stacks.SheafOfModules.overIsoUnitOfBijectiveSmul M (V x) (l x)
      fun W i ↦ ⟨fun a b hab ↦ ?_, fun m ↦ ?_⟩⟩
  · have hu : IsUnit (appK j W (M.presheaf.map (homOfLE i.le).op (l x))) := by
      rw [appK_map j i.le]
      exact (IsUnit.of_mul_eq_one _ (hl x)).map (resK i.le)
    exact toK_injective W (hu.mul_right_cancel ((appK_smul j W a _).symm.trans
      ((congrArg (appK j W) hab).trans (appK_smul j W b _))))
  · obtain ⟨a, ha⟩ := hgen x W i.le m
    exact ⟨a, ha.symm⟩

/-- Embeddings with divisor `D` are carried along isomorphisms. -/
theorem IsDivisorEmbedding.of_iso {M N : X.Modules} (e : M ≅ N)
    {j : N ⟶ (totalQuotientSheafAsModule X : X.Modules)} (hj : IsDivisorEmbedding j D) :
    IsDivisorEmbedding (e.hom ≫ j) D := by
  have h₁ (V : X.Opens) (m : Γ(M, V)) :
      Scheme.Modules.Hom.app e.inv V (Scheme.Modules.Hom.app e.hom V m) = m :=
    congrArg (fun k ↦ Scheme.Modules.Hom.app k V m) e.hom_inv_id
  have h₂ (V : X.Opens) (m : Γ(N, V)) :
      Scheme.Modules.Hom.app e.hom V (Scheme.Modules.Hom.app e.inv V m) = m :=
    congrArg (fun k ↦ Scheme.Modules.Hom.app k V m) e.inv_hom_id
  refine ⟨fun V a b h ↦ (Function.LeftInverse.injective (h₁ V)) (hj.injective V h), fun x ↦ ?_⟩
  obtain ⟨V, hx, l, v, hv, hl, hgen⟩ := hj.exists_generator x
  refine ⟨V, hx, Scheme.Modules.Hom.app e.inv V l, v, hv,
    (congrArg (fun z ↦ appK j V z * (v : 𝒦(X, V))) (h₂ V l)).trans hl, fun W h m ↦ ?_⟩
  obtain ⟨a, ha⟩ := hgen W h (Scheme.Modules.Hom.app e.hom W m)
  refine ⟨a, (h₁ W m).symm.trans ((congrArg (Scheme.Modules.Hom.app e.inv W) ha).trans ?_)⟩
  rw [Scheme.Modules.Hom.app_smul]
  exact congrArg (a • ·) (PresheafOfModules.naturality_apply e.inv.val (homOfLE h).op l)

end AlgebraicGeometry
