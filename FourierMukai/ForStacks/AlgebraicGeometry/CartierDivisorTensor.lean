/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.CartierDivisorSheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.DenominatorsInclusion
public import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.StalkBasisGenericPoint
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
public import StacksFrontier.AlgebraicGeometry.Meromorphic.DenominatorQuasicoherent
public import StacksFrontier.AlgebraicGeometry.Meromorphic.RegularSectionExistence
public import StacksFrontier.AlgebraicGeometry.Modules.StalkBasisSections
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators

/-!
# Cartier divisors and invertible modules on an integral scheme

On an integral scheme `X` every invertible module is isomorphic to `𝒪_X(D)` for a Cartier divisor
`D` ([GW20, Proposition 11.27]), and `𝒪_X(D₁ + D₂) ≅ 𝒪_X(D₁) ⊗ 𝒪_X(D₂)` ([GW20, (11.12.4)]), so that
`𝒪_X(mD) ≅ 𝒪_X(D)^{⊗ m}`. The statements are proved for embeddings in `𝒦_X`
(`AlgebraicGeometry.IsDivisorEmbedding`).

## Main definitions

* `AlgebraicGeometry.sectionTmul`: the section `m ⊗ n` of a tensor product of modules.

## Main results

* `AlgebraicGeometry.Scheme.CartierDivisor.exists_iso_sheaf`: [GW20, Proposition 11.27] for an
  integral scheme.
* `AlgebraicGeometry.IsDivisorEmbedding.exists_tensor`: embeddings with divisors `D₁` and `D₂` give
  one of the tensor product with divisor `D₁ + D₂`.
* `AlgebraicGeometry.IsDivisorEmbedding.exists_tensorPower`: the same for powers.

## References

* [GW20] U. Görtz, T. Wedhorn, *Algebraic geometry I*, (11.12), Proposition 11.27.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {D : X.CartierDivisor}

/-! ### Existence -/

/-- Units `v i` of `𝒦_X` over the members of an open covering, whose quotients on the overlaps are
units of `𝒪_X`, are the local equations of a Cartier divisor ([GW20, (11.11)]). -/
private theorem Scheme.CartierDivisor.exists_of_local {ι : Type u} (V : ι → X.Opens)
    (hV : ∀ x, ∃ i, x ∈ V i) (v : ∀ i, 𝒦(X, V i)ˣ)
    (h : ∀ i j, ∃ a : (Γ(X, V i ⊓ V j))ˣ, Units.map (resK inf_le_left).toMonoidHom (v i) *
      Units.map (toK _).toMonoidHom a = Units.map (resK inf_le_right).toMonoidHom (v j)) :
    ∃ D : X.CartierDivisor, ∀ i, D.IsLocalEquation (V i) (v i) := by
  let q := rawUnitGroupQuotientMap X.toTotalQuotientSheaf
  let Q := unitGroupQuotientSheaf X.toTotalQuotientSheaf
  have hq (W : X.Opens) (a : (Γ(X, W))ˣ) :
      q.app (op W) (Additive.ofMul (Units.map (toK W).toMonoidHom a)) = 0 := by
    have h₀ : unitGroupMap X.toTotalQuotientSheaf ≫ q = 0 := by
      exact (cokernel.condition_assoc (unitGroupMap X.toTotalQuotientSheaf) _).trans zero_comp
    exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.app (op W)) h₀) (Additive.ofMul a)
  obtain ⟨D, hD, -⟩ := TopCat.Sheaf.existsUnique_gluing' Q V ⊤ (fun i ↦ homOfLE le_top)
    (fun x _ ↦ Opens.mem_iSup.2 (hV x)) (fun i ↦ q.app (op (V i)) (Additive.ofMul (v i)))
    (fun i j ↦ by
      obtain ⟨a, ha⟩ := h i j
      have h₁ := ConcreteCategory.congr_hom (q.naturality
        (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op) (Additive.ofMul (v i))
      have h₂ := ConcreteCategory.congr_hom (q.naturality
        (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op) (Additive.ofMul (v j))
      refine h₁.symm.trans (Eq.trans ?_ h₂)
      let b : (unitGroupPresheaf X.totalQuotientSheaf).obj (op (V i ⊓ V j)) :=
        Additive.ofMul (Units.map (resK inf_le_left).toMonoidHom (v i))
      let c : (unitGroupPresheaf X.totalQuotientSheaf).obj (op (V i ⊓ V j)) :=
        Additive.ofMul (Units.map (toK _).toMonoidHom a)
      have h₃ : q.app (op (V i ⊓ V j)) (b + c) = q.app (op (V i ⊓ V j)) b := by
        rw [map_add]
        exact (congrArg (_ + ·) (hq _ a)).trans (add_zero _)
      exact h₃.symm.trans (congrArg (fun z : 𝒦(X, V i ⊓ V j)ˣ ↦
        q.app (op (V i ⊓ V j)) (Additive.ofMul z)) ha))
  exact ⟨D, fun i ↦ Scheme.CartierDivisor.isLocalEquation_iff.2 (hD i).symm⟩

/-- An injective morphism `j : L ⟶ 𝒦_X` such that `L` has, near every point, a basis `g` with
`j(g)` a unit of `𝒦_X` has a Cartier divisor. Its local equations are the inverses of the
sections `j(g)`, whose quotients are units of `𝒪_X`. -/
private theorem exists_isDivisorEmbedding_of_generators {L : X.Modules}
    {j : L ⟶ (totalQuotientSheafAsModule X : X.Modules)}
    (hinj : ∀ V : X.Opens, Function.Injective (appK j V))
    (hloc : ∀ x : X, ∃ (V : X.Opens) (_ : x ∈ V) (g : Γ(L, V)) (v : 𝒦(X, V)ˣ),
      appK j V g * v = 1 ∧ ∀ (W : X.Opens) (h : W ≤ V), Function.Bijective
        fun c : Γ(X, W) ↦ c • L.presheaf.map (homOfLE h).op g) :
    ∃ D : X.CartierDivisor, IsDivisorEmbedding j D := by
  choose V hx g v hgv hbij using hloc
  obtain ⟨D, hD⟩ := Scheme.CartierDivisor.exists_of_local V (fun x ↦ ⟨x, hx x⟩) v fun x y ↦ by
    obtain ⟨a, ha⟩ := (hbij y (V x ⊓ V y) inf_le_right).2
      (L.presheaf.map (homOfLE inf_le_left).op (g x))
    obtain ⟨b, hb⟩ := (hbij x (V x ⊓ V y) inf_le_left).2
      (L.presheaf.map (homOfLE inf_le_right).op (g y))
    let p := Units.map (resK (inf_le_left : V x ⊓ V y ≤ V x)).toMonoidHom (v x)
    let q := Units.map (resK (inf_le_right : V x ⊓ V y ≤ V y)).toMonoidHom (v y)
    have hp : resK inf_le_left (appK j (V x) (g x)) = (p⁻¹).val :=
      Units.eq_inv_of_mul_eq_one_left (map_mul_eq_one _ ((mul_comm _ _).trans (hgv x)))
    have hq : resK inf_le_right (appK j (V y) (g y)) = (q⁻¹).val :=
      Units.eq_inv_of_mul_eq_one_left (map_mul_eq_one _ ((mul_comm _ _).trans (hgv y)))
    have h₁ : toK _ a * (q⁻¹).val = (p⁻¹).val := by
      rw [← hp, ← hq, ← appK_map, ← appK_map, ← appK_smul]
      exact congrArg _ ha
    have h₂ : toK _ b * (p⁻¹).val = (q⁻¹).val := by
      rw [← hp, ← hq, ← appK_map, ← appK_map, ← appK_smul]
      exact congrArg _ hb
    have hab : a * b = 1 := toK_injective _ (by
      have h₃ : toK _ (a * b) * (p⁻¹).val = (p⁻¹).val := by rw [map_mul, mul_assoc, h₂, h₁]
      rw [map_one]
      exact p⁻¹.isUnit.mul_right_cancel (h₃.trans (one_mul _).symm))
    refine ⟨Units.mkOfMulEqOne a b hab, ?_⟩
    have h₄ : Units.map (toK (V x ⊓ V y)).toMonoidHom (Units.mkOfMulEqOne a b hab) * q⁻¹ = p⁻¹ :=
      Units.ext h₁
    change p * _ = q
    rw [mul_inv_eq_iff_eq_mul.1 h₄, mul_inv_cancel_left]
  exact ⟨D, hinj, fun x ↦ ⟨V x, hx x, g x, v x, hD x, hgv x, fun W h m ↦
    let ⟨c, hc⟩ := (hbij x W h).2 m; ⟨c, hc.symm⟩⟩⟩

/-- An isomorphism `e : 𝒦_X ≅ 𝒦_X(L)` with the sheaf of meromorphic sections of `L` carries
`L ⟶ 𝒦_X(L)` to a morphism `j : L ⟶ 𝒦_X`. -/
private theorem exists_hom_app_appK_eq (L : X.Modules)
    (e : SheafOfModules.unit (Stacks.Sheaves.Differentials.ringSheaf
        (J := Opens.grothendieckTopology X) X.totalQuotientSheaf) ≅
      meromorphicSectionSheaf X.sheaf L) :
    ∃ j : L ⟶ (totalQuotientSheafAsModule X : X.Modules), ∀ (V : X.Opens) (m : Γ(L, V)),
      e.hom.val.app (op V) (appK j V m) =
        (toMeromorphicSectionSheafAsModule X L).val.app (op V) m :=
  ⟨toMeromorphicSectionSheafAsModule X L ≫
      (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).map e.inv, fun V m ↦
    congrArg (fun k ↦ k.val.app (op V) ((toMeromorphicSectionSheafAsModule X L).val.app (op V) m))
      e.inv_hom_id⟩

/-- **[GW20, Proposition 11.27], for an integral scheme**: an invertible module `L` embeds in
`𝒦_X`, and the embedding has a Cartier divisor. The embedding is `L ⟶ 𝒦_X(L) ≅ 𝒦_X`, with
AxiomMath's `nonempty_unit_iso_meromorphicSectionSheaf`; the inverses of the images of local
generators of `L` are the local equations of the divisor. -/
theorem exists_isDivisorEmbedding [IsIntegral X] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    ∃ (D : X.CartierDivisor) (j : L ⟶ (totalQuotientSheafAsModule X : X.Modules)),
      IsDivisorEmbedding j D := by
  have hL : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›
  obtain ⟨e⟩ := nonempty_unit_iso_meromorphicSectionSheaf X L
    (weaklyAssociatedPointsOfScheme_eq_genericPoints X).subset
    (fun V _ ↦ finite_irreducibleComponents_of_irreducibleSpace X V)
  let s : MeromorphicSection X.sheaf L := (meromorphicSectionSheaf X.sheaf L).unitHomEquiv e.hom
  have hs : (meromorphicSectionSheaf X.sheaf L).unitHomEquiv.symm s = e.hom :=
    Equiv.symm_apply_apply _ _
  obtain ⟨j, hj⟩ := exists_hom_app_appK_eq L e
  have hinj (V : X.Opens) : Function.Injective (appK j V) := fun a b h ↦
    SheafOfModules.app_injective_of_mono (mono_toMeromorphicSectionSheafAsModule X L hL) (op V)
      ((hj V a).symm.trans ((congrArg _ h).trans (hj V b)))
  have hloc (x : X) : ∃ (V : X.Opens) (_ : x ∈ V) (g : Γ(L, V)) (v : 𝒦(X, V)ˣ),
      appK j V g * v = 1 ∧ ∀ (W : X.Opens) (h : W ≤ V), Function.Bijective
        fun c : Γ(X, W) ↦ c • L.presheaf.map (homOfLE h).op g := by
    obtain ⟨V, hx, -, g, hg, b, hb, a, hab⟩ :=
      exists_isAffineOpen_nhds_denominator_numerator_isUnit X L s hL x
    have h₁ : e.hom.val.app (op V) (appK j V (a • g)) = e.hom.val.app (op V) (toK V b) := by
      refine (hj V _).trans (hab.symm.trans
        ((meromorphicSectionMul_val_app X L s (op V) b).trans ?_))
      rw [hs]
      rfl
    have h₂ : appK j V (a • g) = toK V b :=
      (Function.LeftInverse.injective (g := e.inv.val.app (op V)) fun x ↦
        congrArg (fun k ↦ k.val.app (op V) x) e.hom_inv_id) h₁
    have h₃ : IsUnit (appK j V g) := isUnit_of_mul_isUnit_right
      (((appK_smul j V a g).symm.trans h₂).symm ▸ hb : IsUnit (toK V a * appK j V g))
    exact ⟨V, hx, g, h₃.unit⁻¹, h₃.mul_val_inv, hg⟩
  obtain ⟨D, hD⟩ := exists_isDivisorEmbedding_of_generators hinj hloc
  exact ⟨D, j, hD⟩

/-! ### Sums -/

/-- The product of local equations of `D₁` and `D₂` is a local equation of `D₁ + D₂`. -/
theorem Scheme.CartierDivisor.IsLocalEquation.add {D₁ D₂ : X.CartierDivisor} {V : X.Opens}
    {v w : 𝒦(X, V)ˣ} (hv : D₁.IsLocalEquation V v) (hw : D₂.IsLocalEquation V w) :
    (D₁ + D₂).IsLocalEquation V (v * w) := by
  let q := ((rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op V)).hom
  let v' : (unitGroupPresheaf X.totalQuotientSheaf).obj (op V) := Additive.ofMul v
  let w' : (unitGroupPresheaf X.totalQuotientSheaf).obj (op V) := Additive.ofMul w
  have h : q (v' + w') = q v' + q w' := map_add q v' w'
  refine isLocalEquation_iff.2 (h.trans ?_)
  exact (congrArg₂ (· + ·) (isLocalEquation_iff.1 hv) (isLocalEquation_iff.1 hw)).trans
    (map_add ((unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map
      (homOfLE le_top).op).hom D₁ D₂).symm

/-- Multiplication by a global section of `𝒦_X`, as an endomorphism of the `𝒪_X`-module `𝒦_X`. -/
def mulK (c : 𝒦(X, ⊤)) : (totalQuotientSheafAsModule X : X.Modules) ⟶
    (totalQuotientSheafAsModule X : X.Modules) :=
  ⟨PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (AddMonoidHom.mulLeft
        (resK (le_top : V.unop ≤ ⊤) c : 𝒦(X, V.unop)))
      naturality V V' i := by
        ext t
        refine Eq.trans ?_ (map_mul (resK i.unop.le) (resK le_top c) t).symm
        exact congrArg (· * _) (resK_resK le_top i.unop.le c).symm }
    fun V r t ↦ mul_left_comm (resK (le_top : V.unop ≤ ⊤) c : 𝒦(X, V.unop)) (toK V.unop r)
      (show 𝒦(X, V.unop) from t)⟩

/-- The value of `mulK` on a section. -/
theorem mulK_app (c : 𝒦(X, ⊤)) (V : X.Opens) (t : 𝒦(X, V)) :
    appK (mulK c) V t = resK le_top c * t := rfl

section Tensor

variable (L N : X.Modules)

/-- The section `m ⊗ n` of `L ⊗ N` given by sections `m` of `L` and `n` of `N`: the value of
AxiomMath's `Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection`. -/
def sectionTmul (V : X.Opens) (m : Γ(L, V)) (n : Γ(N, V)) :
    Γ(Scheme.Modules.tensorObj L N, V) :=
  Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X.toRingedSpace L N (op V)
    (m ⊗ₜ[X.presheaf.obj (op V)] n)

/-- The germ of `m ⊗ n` is the tensor product of the germs. -/
theorem germ_sectionTmul {V : X.Opens} (x : X) (hx : x ∈ V) (m : Γ(L, V)) (n : Γ(N, V)) :
    (Scheme.Modules.tensorObj L N).presheaf.germ V x hx (sectionTmul L N V m n) =
      tensorStalkTmul L N x (L.presheaf.germ V x hx m) (N.presheaf.germ V x hx n) :=
  (tensorStalkTmul_germ L N x V hx m n).symm

/-- `m ⊗ n` is compatible with restriction. -/
theorem map_sectionTmul {V W : X.Opens} (h : W ≤ V) (m : Γ(L, V)) (n : Γ(N, V)) :
    (Scheme.Modules.tensorObj L N).presheaf.map (homOfLE h).op (sectionTmul L N V m n) =
      sectionTmul L N W (L.presheaf.map (homOfLE h).op m) (N.presheaf.map (homOfLE h).op n) := by
  refine TopCat.Presheaf.section_ext ⟨(Scheme.Modules.tensorObj L N).presheaf,
    (Scheme.Modules.tensorObj L N).isSheaf⟩ W _ _ fun x hx ↦ ?_
  refine ((Scheme.Modules.tensorObj L N).presheaf.germ_res_apply (homOfLE h) x hx _).trans ?_
  refine (germ_sectionTmul L N x (h hx) m n).trans (Eq.trans ?_
    (germ_sectionTmul L N x hx _ _).symm)
  rw [L.presheaf.germ_res_apply, N.presheaf.germ_res_apply]

/-- `(a m) ⊗ (b n) = a b (m ⊗ n)`. -/
private theorem sectionTmul_smul_smul (V : X.Opens) (a b : Γ(X, V)) (m : Γ(L, V)) (n : Γ(N, V)) :
    sectionTmul L N V (a • m) (b • n) = (a * b) • sectionTmul L N V m n := by
  refine TopCat.Presheaf.section_ext ⟨(Scheme.Modules.tensorObj L N).presheaf,
    (Scheme.Modules.tensorObj L N).isSheaf⟩ V _ _ fun x hx ↦ ?_
  refine (germ_sectionTmul L N x hx _ _).trans (Eq.trans ?_
    (Scheme.Modules.germ_smul (Scheme.Modules.tensorObj L N) hx _ _).symm)
  rw [Scheme.Modules.germ_smul L hx, Scheme.Modules.germ_smul N hx,
    tensorStalkTmul_smul_smul, map_mul]
  exact congrArg _ (germ_sectionTmul L N x hx m n).symm

variable {L N}

open Stacks.Divisors

omit N in
/-- The germs of a local generator of an invertible module are bases of the stalks. -/
theorem isStalkBasis_germ [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {V : X.Opens} {l : Γ(L, V)} (h : ∀ (W : X.Opens) (h : W ≤ V) (m : Γ(L, W)),
      ∃ a : Γ(X, W), m = a • L.presheaf.map (homOfLE h).op l) {x : X} (hx : x ∈ V) :
    IsStalkBasis L x (L.presheaf.germ V x hx l) := by
  obtain ⟨U, hU, m, hm⟩ := exists_isStalkBasis_germ_of_isInvertible L ‹_› x
  refine IsStalkBasis.of_surjective_smul hm fun t ↦ ?_
  obtain ⟨W, hW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
  obtain ⟨a, ha⟩ := h (W ⊓ V) inf_le_right (L.presheaf.map (homOfLE inf_le_left).op t)
  have hxW : x ∈ W ⊓ V := ⟨hW, hx⟩
  refine ⟨X.presheaf.germ _ x hxW a, ?_⟩
  have h₁ := congrArg (L.presheaf.germ (W ⊓ V) x hxW) ha
  rw [Scheme.Modules.germ_smul L hxW, L.presheaf.germ_res_apply, L.presheaf.germ_res_apply] at h₁
  exact h₁.symm

omit N in
/-- The restriction of a local generator is a local generator. -/
theorem exists_smul_res {V U : X.Opens} (hU : U ≤ V) {l : Γ(L, V)}
    (h : ∀ (W : X.Opens) (h : W ≤ V) (m : Γ(L, W)),
      ∃ a : Γ(X, W), m = a • L.presheaf.map (homOfLE h).op l) (W : X.Opens) (hW : W ≤ U)
    (m : Γ(L, W)) :
    ∃ a : Γ(X, W), m = a • L.presheaf.map (homOfLE hW).op (L.presheaf.map (homOfLE hU).op l) := by
  obtain ⟨a, ha⟩ := h W (hW.trans hU) m
  refine ⟨a, ha.trans (congrArg (a • ·) ?_)⟩
  exact ConcreteCategory.congr_hom (L.presheaf.map_comp (homOfLE hU).op (homOfLE hW).op) l

omit N in
/-- Let `l` and `l'` be sections of `L` whose images under `j` are the inverses of `v` and `v'`. If
`l' = a l` on the overlap, then `v = a v'` there. -/
theorem res_eq_mul_res_of_smul {j : L ⟶ (totalQuotientSheafAsModule X : X.Modules)}
    {V V' : X.Opens} {l : Γ(L, V)} {l' : Γ(L, V')} {v : 𝒦(X, V)ˣ} {v' : 𝒦(X, V')ˣ}
    (hl : appK j V l * v = 1) (hl' : appK j V' l' * v' = 1) (a : Γ(X, V ⊓ V'))
    (ha : L.presheaf.map (homOfLE inf_le_right).op l' =
      a • L.presheaf.map (homOfLE inf_le_left).op l) :
    resK inf_le_left (v : 𝒦(X, V)) = toK (V ⊓ V') a * resK inf_le_right (v' : 𝒦(X, V')) := by
  have h₁ : resK (inf_le_left : V ⊓ V' ≤ V) (appK j V l) * resK inf_le_left (v : 𝒦(X, V)) = 1 :=
    map_mul_eq_one _ hl
  have h₂ : resK (inf_le_right : V ⊓ V' ≤ V') (appK j V' l') * resK inf_le_right (v' : 𝒦(X, V')) =
      1 := map_mul_eq_one _ hl'
  have h₃ : resK (inf_le_right : V ⊓ V' ≤ V') (appK j V' l') =
      toK _ a * resK inf_le_left (appK j V l) := by
    rw [← appK_map, ← appK_map, ← appK_smul]
    exact congrArg _ ha
  rw [h₃] at h₂
  calc _ = resK inf_le_left (v : 𝒦(X, V)) * (toK _ a * resK inf_le_left (appK j V l) *
        resK inf_le_right (v' : 𝒦(X, V'))) := by rw [h₂, mul_one]
    _ = (resK inf_le_left (appK j V l) * resK inf_le_left (v : 𝒦(X, V))) *
        (toK _ a * resK inf_le_right (v' : 𝒦(X, V'))) := by ring
    _ = _ := by rw [h₁, one_mul]

/-- If `l` and `n` are generators of the invertible modules `L` and `N` over `V`, then `l ⊗ n` is a
generator of `L ⊗ N`. -/
private theorem exists_eq_smul_sectionTmul
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N] {V : X.Opens} {l : Γ(L, V)}
    {n : Γ(N, V)}
    (hl : ∀ (W : X.Opens) (h : W ≤ V) (m : Γ(L, W)),
      ∃ a : Γ(X, W), m = a • L.presheaf.map (homOfLE h).op l)
    (hn : ∀ (W : X.Opens) (h : W ≤ V) (m : Γ(N, W)),
      ∃ a : Γ(X, W), m = a • N.presheaf.map (homOfLE h).op n)
    (W : X.Opens) (h : W ≤ V) (m : Γ(Scheme.Modules.tensorObj L N, W)) :
    ∃ a : Γ(X, W), m = a • (Scheme.Modules.tensorObj L N).presheaf.map (homOfLE h).op
      (sectionTmul L N V l n) := by
  obtain ⟨a, ha⟩ := (bijective_smul_of_isStalkBasis (L := Scheme.Modules.tensorObj L N)
    (sectionTmul L N V l n) (fun y hy ↦ (germ_sectionTmul L N y hy l n).symm ▸
      isStalkBasis_tensorStalkTmul L N y (isStalkBasis_germ hl hy) (isStalkBasis_germ hn hy))
    h).2 m
  exact ⟨a, ha.symm⟩

/-- If a multiple of a section `s` of `T` over `V` is the restriction of a section whose image under
`j : T ⟶ 𝒦_X` is a unit, then the image of `s` is a unit. -/
private theorem isUnit_appK_of_res_eq_smul {T : X.Modules}
    {j : T ⟶ (totalQuotientSheafAsModule X : X.Modules)} {V V' : X.Opens} (i : V ≤ V')
    {t : Γ(T, V')} (ht : IsUnit (appK j V' t)) {s : Γ(T, V)}
    (hs : ∃ a : Γ(X, V), T.presheaf.map (homOfLE i).op t =
      a • T.presheaf.map (homOfLE (le_refl V)).op s) :
    IsUnit (appK j V s) := by
  obtain ⟨a, ha⟩ := hs
  have hid : T.presheaf.map (homOfLE (le_refl V)).op s = s :=
    ConcreteCategory.congr_hom (T.presheaf.map_id (op V)) _
  have h : IsUnit (appK j V (T.presheaf.map (homOfLE i).op t)) := by
    rw [appK_map j i]
    exact ht.map (resK i)
  rw [ha, hid, appK_smul] at h
  exact isUnit_of_mul_isUnit_right h

/-- Near every point of `X` there are generators `l` of `L` and `n` of `N`, with images the inverses
of local equations of `D₁` and `D₂`, such that `l ⊗ n` is a generator of `L ⊗ N` whose image under a
given embedding `j'` of `L ⊗ N` is a unit of `𝒦_X`. -/
private theorem IsDivisorEmbedding.exists_generator_sectionTmul
    {j₁ : L ⟶ (totalQuotientSheafAsModule X : X.Modules)}
    {j₂ : N ⟶ (totalQuotientSheafAsModule X : X.Modules)}
    {j' : Scheme.Modules.tensorObj L N ⟶ (totalQuotientSheafAsModule X : X.Modules)}
    {D₁ D₂ D' : X.CartierDivisor} (h₁ : IsDivisorEmbedding j₁ D₁) (h₂ : IsDivisorEmbedding j₂ D₂)
    (hj' : IsDivisorEmbedding j' D') (x : X) :
    ∃ (V : X.Opens) (_ : x ∈ V) (l : Γ(L, V)) (n : Γ(N, V))
      (v w u : 𝒦(X, V)ˣ), D₁.IsLocalEquation V v ∧ D₂.IsLocalEquation V w ∧
        appK j₁ V l * v = 1 ∧ appK j₂ V n * w = 1 ∧ appK j' V (sectionTmul L N V l n) = u ∧
        (∀ (W : X.Opens) (h : W ≤ V) (m : Γ(L, W)),
          ∃ a : Γ(X, W), m = a • L.presheaf.map (homOfLE h).op l) ∧
        (∀ (W : X.Opens) (h : W ≤ V) (m : Γ(N, W)),
          ∃ a : Γ(X, W), m = a • N.presheaf.map (homOfLE h).op n) ∧
        ∀ (W : X.Opens) (h : W ≤ V) (m : Γ(Scheme.Modules.tensorObj L N, W)),
          ∃ a : Γ(X, W), m = a • (Scheme.Modules.tensorObj L N).presheaf.map (homOfLE h).op
            (sectionTmul L N V l n) := by
  let T := Scheme.Modules.tensorObj L N
  have : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L :=
    h₁.isInvertible.toAlgebraicGeometry
  have : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 N :=
    h₂.isInvertible.toAlgebraicGeometry
  obtain ⟨V₁, hx₁, l, v, hv, hl, hgl⟩ := h₁.exists_generator x
  obtain ⟨V₂, hx₂, n, w, hw, hn, hgn⟩ := h₂.exists_generator x
  obtain ⟨V₃, hx₃, t, r, -, ht, -⟩ := hj'.exists_generator x
  let V := V₁ ⊓ V₂ ⊓ V₃
  have i₁ : V ≤ V₁ := inf_le_left.trans inf_le_left
  have i₂ : V ≤ V₂ := inf_le_left.trans inf_le_right
  have i₃ : V ≤ V₃ := inf_le_right
  let l' := L.presheaf.map (homOfLE i₁).op l
  let n' := N.presheaf.map (homOfLE i₂).op n
  have hl' : ∀ (W : X.Opens) (h : W ≤ V) (m : Γ(L, W)),
      ∃ a : Γ(X, W), m = a • L.presheaf.map (homOfLE h).op l' := exists_smul_res i₁ hgl
  have hn' : ∀ (W : X.Opens) (h : W ≤ V) (m : Γ(N, W)),
      ∃ a : Γ(X, W), m = a • N.presheaf.map (homOfLE h).op n' := exists_smul_res i₂ hgn
  have hT : ∀ (W : X.Opens) (h : W ≤ V) (m : Γ(T, W)), ∃ a : Γ(X, W),
      m = a • T.presheaf.map (homOfLE h).op (sectionTmul L N V l' n') :=
    exists_eq_smul_sectionTmul hl' hn'
  have hu : IsUnit (appK j' V (sectionTmul L N V l' n')) :=
    isUnit_appK_of_res_eq_smul i₃ (IsUnit.of_mul_eq_one _ ht) (hT V le_rfl _)
  refine ⟨V, ⟨⟨hx₁, hx₂⟩, hx₃⟩, l', n', Units.map (resK i₁).toMonoidHom v,
    Units.map (resK i₂).toMonoidHom w, hu.unit, hv.res i₁, hw.res i₂, ?_, ?_, rfl, hl', hn', hT⟩
  · exact (congrArg (· * _) (appK_map j₁ i₁ l)).trans (map_mul_eq_one (resK i₁) hl)
  · exact (congrArg (· * _) (appK_map j₂ i₂ n)).trans (map_mul_eq_one (resK i₂) hn)

/-- Let `l`, `n` over `V` and `l'`, `n'` over `V'` be sections of `L` and `N` with `l' = a l` and
`n' = b n` on the overlap. If the images of `l`, `n` in `𝒦_X` are the inverses of `v`, `w`, the
image of `l ⊗ n` is `c`, and similarly for `l'`, `n'`, then `v w c = v' w' c'` on the overlap. -/
private theorem resK_localEquation_mul_eq {j₁ : L ⟶ (totalQuotientSheafAsModule X : X.Modules)}
    {j₂ : N ⟶ (totalQuotientSheafAsModule X : X.Modules)}
    {j' : Scheme.Modules.tensorObj L N ⟶ (totalQuotientSheafAsModule X : X.Modules)}
    {V V' : X.Opens} {l : Γ(L, V)} {l' : Γ(L, V')} {n : Γ(N, V)} {n' : Γ(N, V')}
    {v w c : 𝒦(X, V)ˣ} {v' w' c' : 𝒦(X, V')ˣ} (hl : appK j₁ V l * v = 1)
    (hl' : appK j₁ V' l' * v' = 1) (hn : appK j₂ V n * w = 1) (hn' : appK j₂ V' n' * w' = 1)
    (hc : appK j' V (sectionTmul L N V l n) = c) (hc' : appK j' V' (sectionTmul L N V' l' n') = c')
    {a b : Γ(X, V ⊓ V')} (ha : L.presheaf.map (homOfLE inf_le_right).op l' =
      a • L.presheaf.map (homOfLE inf_le_left).op l)
    (hb : N.presheaf.map (homOfLE inf_le_right).op n' =
      b • N.presheaf.map (homOfLE inf_le_left).op n) :
    Units.map (resK (inf_le_left : V ⊓ V' ≤ V)).toMonoidHom (v * w * c) =
      Units.map (resK (inf_le_right : V ⊓ V' ≤ V')).toMonoidHom (v' * w' * c') := by
  have e₁ := res_eq_mul_res_of_smul hl hl' a ha
  have e₂ := res_eq_mul_res_of_smul hn hn' b hb
  have e₃ : resK (inf_le_right : V ⊓ V' ≤ V') (c' : 𝒦(X, V')) =
      toK _ (a * b) * resK inf_le_left (c : 𝒦(X, V)) := by
    rw [← hc, ← hc', ← appK_map, ← appK_map, ← appK_smul]
    refine congrArg _ ((map_sectionTmul L N inf_le_right _ _).trans ?_)
    rw [ha, hb, sectionTmul_smul_smul, map_sectionTmul]
  refine Units.ext ?_
  change resK inf_le_left ((v : 𝒦(X, V)) * (w : 𝒦(X, V)) * (c : 𝒦(X, V))) =
    resK inf_le_right ((v' : 𝒦(X, V')) * (w' : 𝒦(X, V')) * (c' : 𝒦(X, V')))
  rw [map_mul, map_mul, map_mul, map_mul, e₁, e₂, e₃, map_mul]
  ring

/-- **[GW20, (11.12.4)]**: on an integral scheme, embeddings of modules `L` and `N` in
`𝒦_X` with divisors `D₁` and `D₂` give an embedding of `L ⊗ N` with divisor `D₁ + D₂`; so
`𝒪_X(D₁) ⊗ 𝒪_X(D₂) ≅ 𝒪_X(D₁ + D₂)`. -/
theorem IsDivisorEmbedding.exists_tensor [IsIntegral X]
    {j₁ : L ⟶ (totalQuotientSheafAsModule X : X.Modules)}
    {j₂ : N ⟶ (totalQuotientSheafAsModule X : X.Modules)} {D₁ D₂ : X.CartierDivisor}
    (h₁ : IsDivisorEmbedding j₁ D₁) (h₂ : IsDivisorEmbedding j₂ D₂) :
    ∃ j : Scheme.Modules.tensorObj L N ⟶ (totalQuotientSheafAsModule X : X.Modules),
      IsDivisorEmbedding j (D₁ + D₂) := by
  let T := Scheme.Modules.tensorObj L N
  have := h₁.isInvertible
  have := h₂.isInvertible
  have : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 T :=
    (Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatSheaf.2 L
      N).toAlgebraicGeometry
  obtain ⟨D', j', hj'⟩ := exists_isDivisorEmbedding T
  have hloc := h₁.exists_generator_sectionTmul h₂ hj'
  choose V hx l n v w c hv hw hl hn hc hgl hgn hgT using hloc
  -- the ratios glue
  obtain ⟨d, hd, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.totalQuotientSheaf V ⊤
    (fun i ↦ homOfLE le_top) (fun x _ ↦ Opens.mem_iSup.2 ⟨x, hx x⟩)
    (fun x ↦ (((v x * w x * c x)⁻¹ : 𝒦(X, V x)ˣ) : 𝒦(X, V x))) (fun x y ↦ by
      obtain ⟨a, ha⟩ := hgl x (V x ⊓ V y) inf_le_left
        (L.presheaf.map (homOfLE inf_le_right).op (l y))
      obtain ⟨b, hb⟩ := hgn x (V x ⊓ V y) inf_le_left
        (N.presheaf.map (homOfLE inf_le_right).op (n y))
      exact congrArg (fun z : 𝒦(X, V x ⊓ V y)ˣ ↦ ((z⁻¹ : 𝒦(X, V x ⊓ V y)ˣ) : 𝒦(X, V x ⊓ V y)))
        (resK_localEquation_mul_eq (hl x) (hl y) (hn x) (hn y) (hc x) (hc y) ha hb))
  have hd' (x : X) : resK le_top d = (((v x * w x * c x)⁻¹ : 𝒦(X, V x)ˣ) : 𝒦(X, V x)) := hd x
  have hjapp (W : X.Opens) (t : Γ(T, W)) :
      appK (j' ≫ mulK d) W t = resK le_top d * appK j' W t := mulK_app d W _
  refine ⟨j' ≫ mulK d, fun W a b hab ↦ hj'.injective W (sectionK_ext fun x hxW ↦
    ⟨W ⊓ V x, inf_le_left, ⟨hxW, hx x⟩, ?_⟩), fun x ↦ ⟨V x, hx x, sectionTmul L N (V x) (l x) (n x),
      v x * w x, (hv x).add (hw x), ?_, hgT x⟩⟩
  · rw [hjapp, hjapp] at hab
    have h := congrArg (resK (inf_le_left : W ⊓ V x ≤ W)) hab
    rw [map_mul, map_mul, resK_resK] at h
    refine IsUnit.mul_left_cancel ?_ h
    rw [← resK_resK (le_top : V x ≤ ⊤) (inf_le_right : W ⊓ V x ≤ V x), hd' x]
    exact ((v x * w x * c x)⁻¹).isUnit.map (resK inf_le_right)
  · rw [hjapp, hd' x, hc x, ← Units.val_mul, ← Units.val_mul]
    refine congrArg Units.val (?_ : _ = (1 : 𝒦(X, V x)ˣ))
    rw [mul_inv_rev, mul_comm (c x)⁻¹, mul_assoc, mul_assoc, mul_comm (c x) (v x * w x),
      mul_comm (c x)⁻¹, mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel]

end Tensor

/-- `𝒪_X ⟶ 𝒦_X` is an embedding with divisor `0`. -/
private theorem exists_isDivisorEmbedding_unit :
    ∃ j : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (totalQuotientSheafAsModule X : X.Modules), IsDivisorEmbedding j 0 := by
  let j : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (totalQuotientSheafAsModule X : X.Modules) :=
    ⟨PresheafOfModules.homMk
      { app V := AddCommGrpCat.ofHom (toK V.unop).toAddMonoidHom
        naturality V V' i := by
          ext a
          exact (resK_toK i.unop.le a).symm }
      fun V r a ↦ map_mul (toK V.unop) r a⟩
  refine ⟨j, fun V ↦ toK_injective V, fun x ↦ ⟨⊤, trivial, (1 : Γ(X, ⊤)), 1, ?_, ?_, fun W h m ↦
    ⟨m, ?_⟩⟩⟩
  · exact Scheme.CartierDivisor.isLocalEquation_iff.2
      ((map_zero ((rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op ⊤)).hom).trans
        (map_zero ((unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map
          (homOfLE le_top).op).hom).symm)
  · exact (congrArg (· * _) (map_one (toK (⊤ : X.Opens)))).trans (one_mul _)
  · exact ((congrArg (fun z : Γ(X, W) ↦ (show Γ(X, W) from m) * z)
      (map_one (X.presheaf.map (homOfLE h).op).hom)).trans (mul_one _)).symm

/-- An embedding of an invertible module `L` with divisor `D` gives an embedding of `L^{⊗ m}` with
divisor `mD`; so `𝒪_X(D)^{⊗ m} ≅ 𝒪_X(mD)`. -/
theorem IsDivisorEmbedding.exists_tensorPower [IsIntegral X] {L : X.Modules}
    [hL : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    {j : L ⟶ (totalQuotientSheafAsModule X : X.Modules)} (hj : IsDivisorEmbedding j D) (m : ℕ) :
    ∃ j' : (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (m : ℤ) :
      X.Modules) ⟶ (totalQuotientSheafAsModule X : X.Modules), IsDivisorEmbedding j' (m • D) := by
  induction m with
  | zero =>
    obtain ⟨j₀, h₀⟩ := exists_isDivisorEmbedding_unit (X := X)
    rw [zero_smul]
    exact ⟨j₀, h₀⟩
  | succ m ih =>
    obtain ⟨j', h'⟩ := ih
    let P : X.Modules := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L
      (m : ℤ)
    obtain ⟨j'', h''⟩ := IsDivisorEmbedding.exists_tensor (L := P) (N := L) h' hj
    rw [succ_nsmul]
    exact ⟨_, IsDivisorEmbedding.of_iso (Stacks.SheafOfModules.Invertible.tensorPowerSuccIso
      X.presheaf X.ringCatSheaf.2 L (m : ℤ)).symm h''⟩

/-- `𝒪_X(D)^{⊗ m} ≅ 𝒪_X(mD)`. -/
theorem Scheme.CartierDivisor.nonempty_tensorPower_iso [IsIntegral X] (D : X.CartierDivisor)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 D.sheaf] (m : ℕ) :
    Nonempty ((Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 D.sheaf
      (m : ℤ) : X.Modules) ≅ (m • D).sheaf) :=
  let ⟨_, h⟩ := (isDivisorEmbedding_ι D).exists_tensorPower m
  h.nonempty_iso

/-- **[GW20, Proposition 11.27], for an integral scheme**: every invertible module is isomorphic to
`𝒪_X(D)` for a Cartier divisor `D`. -/
theorem Scheme.CartierDivisor.exists_iso_sheaf [IsIntegral X] (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    ∃ D : X.CartierDivisor, Nonempty (L ≅ D.sheaf) :=
  let ⟨D, _, h⟩ := exists_isDivisorEmbedding L
  ⟨D, h.nonempty_iso⟩

end AlgebraicGeometry
