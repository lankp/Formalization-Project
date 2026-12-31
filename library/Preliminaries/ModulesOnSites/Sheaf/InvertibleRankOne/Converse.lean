/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOne/Converse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover

/-!
# Invertible sheaves of modules on a locally ringed space are locally trivial

Let `X` be a ringed space whose stalks are local rings and `L` an invertible sheaf of modules on
`X`.

## Main results

* `DCAG.SheafOfModules.Invertible.isLocallyTrivial_of_isInvertible`: `L` is locally isomorphic to
  the structure sheaf.
* `DCAG.SheafOfModules.Invertible.isFiniteLocallyFreeOfRank_one_of_isInvertible`: `L` is finite
  locally free of rank one.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 0AFW](https://stacks.math.columbia.edu/tag/0AFW)
-/

@[expose] public section

open CategoryTheory TensorProduct Opposite TopologicalSpace AlgebraicGeometry
  DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

/-! ### The algebra of a pairing over a local ring -/

section LocalAlgebra

variable {A : Type u} [CommRing A] {M P : Type u} [AddCommGroup M] [Module A M]
  [AddCommGroup P] [Module A P]

/-- A pairing over a local ring is trivialized by a single pure tensor. -/
theorem exists_tmul_eq_one_of_isLocalRing [IsLocalRing A] (Θ : M ⊗[A] P ≃ₗ[A] A) :
    ∃ (m : M) (n : P), Θ (m ⊗ₜ n) = 1 := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (Θ.symm 1)
  have hsum : ∑ p ∈ S, Θ (p.1 ⊗ₜ[A] p.2) = 1 := by
    rw [← map_sum, ← hS, Θ.apply_symm_apply]
  have hex : ∃ p ∈ S, IsUnit (Θ (p.1 ⊗ₜ[A] p.2)) := by
    by_contra h
    have hmem : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [← hsum]
      refine Ideal.sum_mem _ fun p hp => ?_
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu => h ⟨p, hp, hu⟩
    exact (Ideal.ne_top_iff_one _).mp (IsLocalRing.maximalIdeal.isMaximal A).ne_top hmem
  obtain ⟨p, -, v, hv⟩ := hex
  refine ⟨p.1, ((v⁻¹ : Aˣ) : A) • p.2, ?_⟩
  rw [TensorProduct.tmul_smul, map_smul, ← hv, smul_eq_mul]
  exact v.inv_mul

/-- A pure tensor pairing to `1` trivializes an invertible module. -/
theorem bijective_smul_of_tmul_eq_one [Module.Invertible A M] (Θ : M ⊗[A] P ≃ₗ[A] A)
    (m₀ : M) (n₀ : P) (h : Θ (m₀ ⊗ₜ n₀) = 1) :
    Function.Bijective (fun a : A => a • m₀) := by
  set c : M →ₗ[A] A := Θ.toLinearMap ∘ₗ (TensorProduct.mk A M P).flip n₀ with hc
  set μ : A →ₗ[A] M := LinearMap.toSpanSingleton A M m₀ with hμ
  have hleft : Function.LeftInverse c μ := by
    intro a
    simp only [hc, hμ, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe]
    rw [← TensorProduct.smul_tmul', map_smul, h, smul_eq_mul, mul_one]
  have hright : Function.RightInverse c μ := Module.Invertible.rightInverse_of_leftInverse hleft
  exact ⟨hleft.injective, fun m => ⟨c m, hright m⟩⟩

end LocalAlgebra

/-! ### Trivializing sections on a neighbourhood -/

section Trivialization

variable {X : RingedSpace.{u, u}} {L N : SheafOfModules.{u} (structureSheafRing X)}

/-- The germ of the restriction of a section is the germ of the section. -/
private theorem grpGerm_res (M : SheafOfModules.{u} (structureSheafRing X)) {U V : Opens X.carrier}
    (f : V ⟶ U) {x : X.carrier} (hx : x ∈ V) (m : ToType (M.val.obj (op U))) :
    grpGerm X M.val x V hx (res M f m) = grpGerm X M.val x U (f.le hx) m :=
  germ_res (M := M) x f hx m

/-- The stalk of `L` at `x` is an invertible `𝒪_{X, x}`-module: the pairing with the stalk of
`N` identifies its tensor product with `𝒪_{X, x}`. -/
theorem module_invertible_grpGerm
    (ψ : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (L)).obj
      (N)) ≅ SheafOfModules.unit (structureSheafRing X)) (x : X.carrier) :
    Module.Invertible (ringStalk X x) (grpStalk X L.val x) :=
  .left (stalkPairing ψ x)

/-- Let `ψ : L ⊗ N ≅ 𝒪_X` be an isomorphism and let the stalk at `x` be a local ring. Then there are
sections of `L` and `N` on a neighbourhood of `x` whose pairing is `1`. -/
theorem exists_tensorPairing_eq_one_nhds
    (ψ : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (L)).obj
      (N)) ≅ SheafOfModules.unit (structureSheafRing X))
    (x : X.carrier) [IsLocalRing (ringStalk X x)] :
    ∃ (U : Opens X.carrier) (_ : x ∈ U) (s : ToType (L.val.obj (op U)))
      (b : ToType (N.val.obj (op U))), tensorPairing ψ U s b = unitSection X U := by
  obtain ⟨m₀, n₀, hmn⟩ := exists_tmul_eq_one_of_isLocalRing (stalkPairing ψ x)
  obtain ⟨U₁, hxU₁, s₁, hs₁⟩ := exists_grpGerm_eq X L.val x m₀
  obtain ⟨U₂, hxU₂, b₂, hb₂⟩ := exists_grpGerm_eq X N.val x n₀
  have hxU₃ : x ∈ U₁ ⊓ U₂ := ⟨hxU₁, hxU₂⟩
  set s₃ := res L (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) s₁ with hs₃
  set b₃ := res N (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) b₂ with hb₃
  have hgs : grpGerm X L.val x (U₁ ⊓ U₂) hxU₃ s₃ = m₀ := (grpGerm_res L _ hxU₃ s₁).trans hs₁
  have hgb : grpGerm X N.val x (U₁ ⊓ U₂) hxU₃ b₃ = n₀ := (grpGerm_res N _ hxU₃ b₂).trans hb₂
  have hgerm : ringGerm X x (U₁ ⊓ U₂) hxU₃ (tensorPairing ψ (U₁ ⊓ U₂) s₃ b₃)
      = ringGerm X x (U₁ ⊓ U₂) hxU₃ (unitSection X (U₁ ⊓ U₂)) := by
    rw [← stalkPairing_germ ψ x (U₁ ⊓ U₂) hxU₃, hgs, hgb, hmn]
    exact (map_one (ringGerm X x (U₁ ⊓ U₂) hxU₃)).symm
  obtain ⟨W, hxW, j₁, j₂, hW⟩ := TopCat.Presheaf.germ_eq X.presheaf x hxU₃ hxU₃ _ _ hgerm
  refine ⟨W, hxW, res L j₁ s₃, res N j₁ b₃, ?_⟩
  refine (tensorPairing_res ψ j₁ s₃ b₃).symm.trans ?_
  refine Eq.trans ?_ (map_one (X.presheaf.map j₁.op).hom)
  rw [Subsingleton.elim j₂ j₁] at hW
  exact hW

/-- At every point of the trivializing neighbourhood, multiplication by the germ of `s` is a
bijection onto the stalk of `L`. -/
theorem bijective_smul_grpGerm_of_tensorPairing_eq_one
    {ψ : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (L)).obj
      (N)) ≅ SheafOfModules.unit (structureSheafRing X)}
    {U : Opens X.carrier} {s : ToType (L.val.obj (op U))} {b : ToType (N.val.obj (op U))}
    (hsb : tensorPairing ψ U s b = unitSection X U) (y : X.carrier) (hyU : y ∈ U)
    [IsLocalRing (ringStalk X y)] :
    Function.Bijective (fun a : ringStalk X y => a • grpGerm X L.val y U hyU s) := by
  have := module_invertible_grpGerm ψ y
  refine bijective_smul_of_tmul_eq_one (stalkPairing ψ y) _ (grpGerm X N.val y U hyU b) ?_
  rw [stalkPairing_germ ψ y U hyU, hsb]
  exact map_one (ringGerm X y U hyU)

/-- Multiplication of a section of `𝒪_X` over `V ≤ U` by the restriction of `s`, read on the
germ at a point of `V`. -/
theorem grpGerm_smul_res
    {U V : Opens X.carrier} (f : V ⟶ U) (s : ToType (L.val.obj (op U))) (y : X.carrier)
    (hyV : y ∈ V) (d : ToType ((structureSheafRing X).obj.obj (op V))) :
    ringGerm X y V hyV d • grpGerm X L.val y U (f.le hyV) s
      = grpGerm X L.val y V hyV (d • res L f s) := by
  rw [stalkModule_germ_smul X L.val y V hyV d (res L f s), grpGerm_res L f hyV s]

/-- If the germ of `s` is a basis of every stalk of `L` over `U`, then multiplication by the
restriction of `s` is injective. -/
private theorem injective_smul_res {U V : Opens X.carrier} (f : V ⟶ U)
    (s : ToType (L.val.obj (op U)))
    (h : ∀ (y : X.carrier) (hyU : y ∈ U), Function.Bijective
      (fun a : ringStalk X y => a • grpGerm X L.val y U hyU s)) :
    Function.Injective (fun c : ToType ((structureSheafRing X).obj.obj (op V)) =>
      c • res L f s) := by
  intro c c' hc
  refine TopCat.Presheaf.section_ext X.sheaf V c c' fun y hyV => (h y (f.le hyV)).injective ?_
  exact (grpGerm_smul_res f s y hyV c).trans ((congrArg (grpGerm X L.val y V hyV) hc).trans
    (grpGerm_smul_res f s y hyV c').symm)

/-- If the germ of `s` is a basis of every stalk of `L` over `U`, then every section of `L` over
`V ≤ U` is locally a multiple of `s`. -/
private theorem exists_res_eq_smul_res {U V : Opens X.carrier} (f : V ⟶ U)
    (s : ToType (L.val.obj (op U)))
    (h : ∀ (y : X.carrier) (hyU : y ∈ U), Function.Bijective
      (fun a : ringStalk X y => a • grpGerm X L.val y U hyU s))
    (t : ToType (L.val.obj (op V))) (y : X.carrier) (hyV : y ∈ V) :
    ∃ (W : Opens X.carrier) (k : W ⟶ V), y ∈ W ∧
      ∃ c : ToType ((structureSheafRing X).obj.obj (op W)), res L k t = c • res L (k ≫ f) s := by
  obtain ⟨a, ha⟩ := (h y (f.le hyV)).surjective (grpGerm X L.val y V hyV t)
  obtain ⟨W₁, hyW₁, c₁, rfl⟩ := X.presheaf.exists_germ_eq a
  have hyW : y ∈ V ⊓ W₁ := ⟨hyV, hyW₁⟩
  let g : V ⊓ W₁ ⟶ V := homOfLE inf_le_left
  let c : ToType ((structureSheafRing X).obj.obj (op (V ⊓ W₁))) :=
    resR _ (homOfLE inf_le_right : V ⊓ W₁ ⟶ W₁) c₁
  have hge : grpGerm X L.val y (V ⊓ W₁) hyW (res L g t) =
      grpGerm X L.val y (V ⊓ W₁) hyW (c • res L (g ≫ f) s) := by
    refine (grpGerm_res L g hyW t).trans (ha.symm.trans (Eq.trans ?_
      (grpGerm_smul_res (g ≫ f) s y hyW c)))
    exact congrArg (· • grpGerm X L.val y U (f.le hyV) s)
      (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE inf_le_right) y hyW c₁).symm
  obtain ⟨W₂, k, hyW₂, hres⟩ := exists_res_eq (M := L) y hyW _ _ hge
  refine ⟨W₂, k ≫ g, hyW₂, resR _ k c, ?_⟩
  rw [← res_res, hres, res_smul, res_res, Category.assoc]

/-- The trivializing section trivializes `L` on the whole neighbourhood. -/
theorem nonempty_over_iso_unit_of_tensorPairing_eq_one
    {ψ : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (L)).obj
      (N)) ≅ SheafOfModules.unit (structureSheafRing X)}
    {U : Opens X.carrier} {s : ToType (L.val.obj (op U))} {b : ToType (N.val.obj (op U))}
    (hsb : tensorPairing ψ U s b = unitSection X U)
    [∀ y : X.carrier, IsLocalRing (ringStalk X y)] :
    Nonempty (L.over U ≅ SheafOfModules.unit ((structureSheafRing X).over U)) := by
  have key (y : X.carrier) (hyU : y ∈ U) := bijective_smul_grpGerm_of_tensorPairing_eq_one hsb y hyU
  obtain ⟨e⟩ := nonempty_over_iso_free_of_inj_of_surj (ι := PUnit.{u + 1}) L (fun _ => s)
    (fun V f c c' h => funext fun _ => injective_smul_res f s key (by simpa using h))
    (fun V f t y hyV => by
      obtain ⟨W, k, hyW, c, hc⟩ := exists_res_eq_smul_res f s key t y hyV
      exact ⟨W, k, hyW, fun _ => c, by simpa using hc⟩)
  exact ⟨e ≪≫ Invertible.freeUniqueIso PUnit.{u + 1}⟩

end Trivialization

/-! ### Locally free sheaves of rank one are invertible -/

section Main

namespace Invertible

variable {X : RingedSpace.{u, u}} (L : SheafOfModules.{u} (structureSheafRing X))
  [∀ y : X.carrier, IsLocalRing (ringStalk X y)]

/-- An invertible sheaf of modules on a ringed space all of whose stalks are local rings is
locally trivial: the trivializing neighbourhoods of `exists_tensorPairing_eq_one_nhds` cover the
space. -/
theorem isLocallyTrivial_of_isInvertible
    [IsInvertible X.presheaf (structureSheafRing X).property L] :
    Invertible.IsLocallyTrivial L := by
  classical
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing X).property) L).mp ‹_›
  have key : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      Nonempty (L.over U ≅ SheafOfModules.unit ((structureSheafRing X).over U)) := by
    intro x
    obtain ⟨U, hxU, s, b, hsb⟩ := exists_tensorPairing_eq_one_nhds ψ x
    exact ⟨U, hxU, nonempty_over_iso_unit_of_tensorPairing_eq_one hsb⟩
  refine ⟨X.carrier, fun x => (key x).choose, ?_, fun x => (key x).choose_spec.2⟩
  rw [Opens.coversTop_iff]
  refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr ?_)
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, (key x).choose_spec.1⟩

/-- On a ringed space whose stalks are local rings, an invertible sheaf of modules is finite locally
free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertible
    [IsInvertible X.presheaf (structureSheafRing X).property L] :
    Invertible.IsFiniteLocallyFreeOfRank (R := structureSheafRing X) L 1 :=
  have := isLocallyTrivial_of_isInvertible L
  Invertible.isFiniteLocallyFreeOfRank_one_of_isLocallyTrivial L

end Invertible

end Main

end DCAG.SheafOfModules

end
