/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/ZeroDimensionalTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import SchemeTheory.CohomologyOfSchemes.GlobalGeneration.ZeroDimensionalSupport
public import SchemeTheory.LimitsOfSchemes.HomGlue
public import SchemeTheory.Varieties.TwistedSheaf.BaseCase
public import SchemeTheory.Varieties.TwistedSheaf.Dimension
import SchemeTheory.Schemes.QuasiCoherent.TildeTensorSections

/-!
# Coherent sheaves with zero-dimensional support and invertible sheaves

Let `ℱ` be a coherent sheaf on a locally Noetherian scheme whose support has dimension at most zero,
and let `ℳ` be an invertible sheaf. Then `ℱ ⊗ ℳ ≅ ℱ`: the support is discrete, and tensoring with a
local generator of `ℳ` near each of its points defines the isomorphism.

## Main definitions

* `AlgebraicGeometry.tensorModules`: the tensor product of two sheaves of modules on a scheme.
* `AlgebraicGeometry.tmulSection`: the map `s ↦ s ⊗ a` on sections, for a section `a` of the second
  factor.
* `AlgebraicGeometry.tensorInvertibleIsoOfNatDimSupp`: the isomorphism `ℱ ⊗ ℳ ≅ ℱ` on a proper
  scheme over a field, if `natDimSupp ℱ = 0`.

## Main results

* `AlgebraicGeometry.notMem_supp_tensorSheaf_of_notMem_supp`: the support of `ℱ ⊗ ℳ` is contained in
  the support of `ℱ`.
* `AlgebraicGeometry.exists_hom_app_eq_tmulSection`: glueing of the maps `s ↦ s ⊗ aᵢ` to a morphism
  `ℱ ⟶ ℱ ⊗ ℳ`.
* `AlgebraicGeometry.exists_germ_basis_of_isInvertible`: an invertible sheaf has a local generator
  at every point.
* `AlgebraicGeometry.nonempty_tensorModulesIso_of_topologicalKrullDim_supp_le_zero`: `ℱ ⊗ ℳ ≅ ℱ`.
* `AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_hstep`: the Euler characteristics of the
  twists of a coherent sheaf are given by a polynomial, if their first differences are differences
  for two sheaves with support of smaller dimension.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace TensorProduct

/-- If `b` is a basis of the `R`-module `B`, then `A ⟶ A ⊗[R] B`, `x ↦ x ⊗ b`, is bijective. -/
theorem bijective_tmul_right {R A B : Type u} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (b : B) (hb : Function.Bijective fun c : R ↦ c • b) :
    Function.Bijective fun x : A ↦ x ⊗ₜ[R] b := by
  let e : A ≃ₗ[R] TensorProduct R A B := (TensorProduct.rid R A).symm.trans
    (LinearEquiv.lTensor A (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R B b) hb))
  convert e.bijective using 2 with x
  exact congrArg (x ⊗ₜ[R] ·) (one_smul R b).symm

end TensorProduct

namespace DCAG.SheafOfModules.TensorStalkRingedSpace

variable {X : RingedSpace.{u, u}}

/-- The tensor product of two sheaves of modules on `X`. -/
local macro:70 M:term:70 " ⊗ₛ " N:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj $M).obj $N)

/-! ### Sections of the tensor product -/

/-- Restricting a section along `V ⊆ W` and then along `U ⊆ V` is restricting it along `U ⊆ W`. -/
theorem secRestr_secRestr (F : PresheafOfModules.{u} (O X)) {U V W : Opens X.carrier}
    (h₁ : V ≤ W) (h₂ : U ≤ V) (a : F.obj (op W)) :
    F.restrictₛₗ (homOfLE (h₂.trans h₁)).op a =
      F.restrictₛₗ (homOfLE h₂).op (F.restrictₛₗ (homOfLE h₁).op a) :=
  (F.congr_map_apply (Subsingleton.elim _ _) a).trans
    (PresheafOfModules.map_comp_apply F (homOfLE h₁).op (homOfLE h₂).op a)

/-- The canonical map from tensors of sections to sections of the tensor product sheaf commutes with
restriction. -/
theorem toTensorSheafSection_map (F H : SheafOfModules.{u} (structureSheafRing X))
    {U V : (Opens X.carrier)ᵒᵖ} (f : U ⟶ V)
    (t : TensorProduct (X.presheaf.obj U) (F.val.obj U) (H.val.obj U)) :
    toTensorSheafSection X F H V
        ((PresheafOfModules.tensorObj (O := X.presheaf) F.val H.val).restrictₛₗ f t) =
      (F ⊗ₛ H).val.map f (toTensorSheafSection X F H U t) :=
  PresheafOfModules.naturality_apply
    ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction ⟨X.presheaf, X.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) F.val H.val)) f t

/-! ### The stalk of the comparison morphism -/

/-- Restricting a section to a smaller open does not change its germ. -/
private theorem grpGerm_restrictₛₗ (M : SheafOfModules.{u} (structureSheafRing X))
    {V W : Opens X.carrier} (h : V ≤ W) (y : X.carrier) (hy : y ∈ V) (a : M.val.obj (op W)) :
    grpGerm X M.val y V hy (M.val.restrictₛₗ (homOfLE h).op a) = grpGerm X M.val y W (h hy) a :=
  TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) M.val.presheaf (homOfLE h) y hy a

/-- Let `φ : G ⟶ G ⊗ M` be given on sections over every open `V ⊆ W` by `s ↦ s ⊗ a`, for a section
`a` of `M` over `W`. Then the map on stalks at `y ∈ W` induced by `φ` is `g ↦ g ⊗ a_y`. -/
theorem tensorStalkIso_stalkMapL_eq (G M : SheafOfModules.{u} (structureSheafRing X))
    (φ : G ⟶ G ⊗ₛ M)
    (W : Opens X.carrier) (a : M.val.obj (op W))
    (hφ : ∀ (V : Opens X.carrier) (h : V ≤ W) (s : G.val.obj (op V)),
      (φ.val.app (op V)).hom s = toTensorSheafSection X G M (op V)
        (s ⊗ₜ[X.presheaf.obj (op V)] M.val.restrictₛₗ (homOfLE h).op a))
    (y : X.carrier) (hy : y ∈ W) (g : grpStalk X G.val y) :
    tensorStalkIso X y G M (stalkMapL X G.val (G ⊗ₛ M).val φ.val y g) =
      g ⊗ₜ[ringStalk X y] grpGerm X M.val y W hy a := by
  obtain ⟨U, hyU, s, hs⟩ := DCAG.SheafOfModules.exists_grpGerm_eq X G.val y g
  have hyV : y ∈ U ⊓ W := ⟨hyU, hy⟩
  have hgs : grpGerm X G.val y (U ⊓ W) hyV
      (G.val.restrictₛₗ (homOfLE (inf_le_left : U ⊓ W ≤ U)).op s) = g :=
    (grpGerm_restrictₛₗ G inf_le_left y hyV s).trans hs
  rw [← hgs, DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMapL_germ X φ.val y (U ⊓ W) hyV _,
    hφ (U ⊓ W) inf_le_right _, tensorStalkIso_germ X y G M (U ⊓ W) hyV _ _, hgs,
    grpGerm_restrictₛₗ M inf_le_right y hyV a]

/-- Let `φ : G ⟶ G ⊗ M` be given on sections over every open `V ⊆ W` by `s ↦ s ⊗ a`. If the germ of
`a` at `y ∈ W` is a basis of the stalk `M_y`, then `φ` is bijective on stalks at `y`. -/
theorem bijective_stalkMapL_of_germ_basis (G M : SheafOfModules.{u} (structureSheafRing X))
    (φ : G ⟶ G ⊗ₛ M)
    (W : Opens X.carrier) (a : M.val.obj (op W))
    (hφ : ∀ (V : Opens X.carrier) (h : V ≤ W) (s : G.val.obj (op V)),
      (φ.val.app (op V)).hom s = toTensorSheafSection X G M (op V)
        (s ⊗ₜ[X.presheaf.obj (op V)] M.val.restrictₛₗ (homOfLE h).op a))
    (y : X.carrier) (hy : y ∈ W)
    (hbasis : Function.Bijective fun c : ringStalk X y ↦ c • grpGerm X M.val y W hy a) :
    Function.Bijective (stalkMapL X G.val (G ⊗ₛ M).val φ.val y) := by
  refine (Function.Bijective.of_comp_iff' (tensorStalkIso X y G M).bijective _).mp ?_
  rw [show tensorStalkIso X y G M ∘ stalkMapL X G.val (G ⊗ₛ M).val φ.val y = _ from
    funext (tensorStalkIso_stalkMapL_eq G M φ W a hφ y hy)]
  exact TensorProduct.bijective_tmul_right _ hbasis

/-- If the stalk of `G` at `y` is zero, then so is the stalk of `G ⊗ M` at `y`. -/
theorem subsingleton_grpStalk_tensorSheaf (G M : SheafOfModules.{u} (structureSheafRing X))
    (y : X.carrier) (h : Subsingleton (grpStalk X G.val y)) :
    Subsingleton (grpStalk X (G ⊗ₛ M).val y) :=
  (tensorStalkIso X y G M).toEquiv.subsingleton

/-- If the stalk of `G` at `y` is zero, then every morphism `G ⟶ G ⊗ M` is bijective on stalks at
`y`. -/
theorem bijective_stalkMapL_of_subsingleton (G M : SheafOfModules.{u} (structureSheafRing X))
    (φ : G ⟶ G ⊗ₛ M)
    (y : X.carrier) (h : Subsingleton (grpStalk X G.val y)) :
    Function.Bijective (stalkMapL X G.val (G ⊗ₛ M).val φ.val y) :=
  have := subsingleton_grpStalk_tensorSheaf G M y h
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end DCAG.SheafOfModules.TensorStalkRingedSpace

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The sections of a sheaf of modules over an open form a module over the sections of the structure
sheaf. -/
noncomputable local instance instModulePresheafObj (moduleSheaf : X.Modules) (openSet : X.Opens) :
    Module (X.presheaf.obj (op openSet)) (moduleSheaf.val.obj (op openSet)) :=
  (moduleSheaf.val.obj (op openSet)).isModule

/-- The tensor product `G ⊗ M` of two sheaves of modules on a scheme. -/
noncomputable abbrev tensorModules (G M : X.Modules) : X.Modules :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj G).obj M

/-! ### The support of a tensor product -/

/-- The stalk of a sheaf of modules at a point outside its support is zero. -/
theorem SheafOfModules.subsingleton_stalk_of_notMem_supp (G : X.Modules) {y : X}
    (hy : y ∉ SheafOfModules.supp G) : Subsingleton (grpStalk X.toRingedSpace G.val y) :=
  subsingleton_of_forall_eq 0 fun z ↦ by
    by_contra hne
    exact hy ⟨z, hne⟩

/-- The support of `G ⊗ M` is contained in the support of `G`. -/
theorem notMem_supp_tensorSheaf_of_notMem_supp (G M : X.Modules) {y : X}
    (hy : y ∉ SheafOfModules.supp G) :
    y ∉ SheafOfModules.supp (tensorModules G M) := by
  intro ⟨c, hc⟩
  exact hc ((subsingleton_grpStalk_tensorSheaf G M y
    (SheafOfModules.subsingleton_stalk_of_notMem_supp G hy)).elim _ _)

/-! ### Tensoring a section with a fixed section of the second factor -/

/-- For a section `a` of `M` over `W` and an open `V ⊆ W`, the map `s ↦ s ⊗ a` from `Γ(G, V)` to
`Γ(G ⊗ M, V)`. -/
noncomputable def tmulSection (G M : X.Modules) (W : X.Opens) (a : Γ(M, W))
    (V : X.Opens) (hVW : V ≤ W) (s : Γ(G, V)) : Γ(tensorModules G M, V) :=
  toTensorSheafSection X.toRingedSpace G M (op V)
    (s ⊗ₜ[X.presheaf.obj (op V)] M.val.restrictₛₗ (homOfLE hVW).op a)

/-- The map `s ↦ s ⊗ a` is additive. -/
theorem tmulSection_add (G M : X.Modules) (W : X.Opens) (a : Γ(M, W))
    (V : X.Opens) (hVW : V ≤ W) (s s' : Γ(G, V)) :
    tmulSection G M W a V hVW (s + s') =
      tmulSection G M W a V hVW s + tmulSection G M W a V hVW s' :=
  (congrArg (toTensorSheafSection X.toRingedSpace G M (op V))
      (TensorProduct.add_tmul s s' (M.val.restrictₛₗ (homOfLE hVW).op a))).trans
    (toTensorSheafSection_add X.toRingedSpace G M (op V) _ _)

/-- The map `s ↦ s ⊗ a` is linear over the sections of the structure sheaf. -/
theorem tmulSection_smul (G M : X.Modules) (W : X.Opens) (a : Γ(M, W))
    (V : X.Opens) (hVW : V ≤ W) (r : Γ(X, V)) (s : Γ(G, V)) :
    tmulSection G M W a V hVW (r • s) = r • tmulSection G M W a V hVW s :=
  (congrArg (toTensorSheafSection X.toRingedSpace G M (op V))
      (TensorProduct.smul_tmul' (R := X.presheaf.obj (op V)) r s
        (M.val.restrictₛₗ (homOfLE hVW).op a))).trans
    (toTensorSheafSection_smul X.toRingedSpace G M (op V) r
      (s ⊗ₜ[X.presheaf.obj (op V)] M.val.restrictₛₗ (homOfLE hVW).op a))

/-- The map `s ↦ s ⊗ a` commutes with restriction along `V ⊆ V'`. -/
theorem tmulSection_map (G M : X.Modules) (W : X.Opens) (a : Γ(M, W))
    (V V' : X.Opens) (hVV' : V ≤ V') (hV'W : V' ≤ W) (s : Γ(G, V')) :
    tmulSection G M W a V (hVV'.trans hV'W) (G.presheaf.map (homOfLE hVV').op s)
      = (tensorModules G M).presheaf.map (homOfLE hVV').op
          (tmulSection G M W a V' hV'W s) :=
  have key : G.val.restrictₛₗ (homOfLE hVV').op s ⊗ₜ[X.presheaf.obj (op V)]
        M.val.restrictₛₗ (homOfLE (hVV'.trans hV'W)).op a =
      (PresheafOfModules.tensorObj (O := X.toRingedSpace.presheaf) G.val M.val).restrictₛₗ
        (homOfLE hVV').op (s ⊗ₜ[X.presheaf.obj (op V')] M.val.restrictₛₗ (homOfLE hV'W).op a) :=
    (congrArg (G.val.restrictₛₗ (homOfLE hVV').op s ⊗ₜ[X.presheaf.obj (op V)] ·)
      (secRestr_secRestr (X := X.toRingedSpace) M.val hV'W hVV' a)).trans
      (PresheafOfModules.tensorObj_restrictₛₗ_tmul
        (O := X.toRingedSpace.presheaf) (F := G.val) (G := M.val) (homOfLE hVV').op s
        (M.val.restrictₛₗ (homOfLE hV'W).op a)).symm
  (congrArg (toTensorSheafSection X.toRingedSpace G M (op V)) key).trans
    (toTensorSheafSection_map (X := X.toRingedSpace) G M (homOfLE hVV').op _)

/-! ### Glueing -/

/-- Let `(Wᵢ)` be an open cover of `X` such that `Wᵢ ∩ Wⱼ` does not meet the support of `G` for
`i ≠ j`, and let `aᵢ` be a section of `M` over `Wᵢ`. Then there is a morphism `G ⟶ G ⊗ M` that is
`s ↦ s ⊗ aᵢ` on sections over every open `V ⊆ Wᵢ`. -/
theorem exists_hom_app_eq_tmulSection (G M : X.Modules) {ι : Type u} (W : ι → X.Opens)
    (hW : ∀ x : X, ∃ i, x ∈ W i) (a : ∀ i, Γ(M, W i))
    (hdisj : ∀ i j, i ≠ j → ∀ y : X, y ∈ W i → y ∈ W j → y ∉ SheafOfModules.supp G) :
    ∃ φ : G ⟶ tensorModules G M, ∀ (i : ι) (V : X.Opens) (h : V ≤ W i) (s : Γ(G, V)),
      φ.app V s = tmulSection G M (W i) (a i) V h s := by
  refine DCAG.AlgebraicGeometry.ModuleLimits.exists_hom_app_eq_of_cover W hW
    (fun i V h ↦ tmulSection G M (W i) (a i) V h)
    (fun i V h ↦ tmulSection_add G M (W i) (a i) V h)
    (fun i V h ↦ tmulSection_smul G M (W i) (a i) V h)
    (fun i V V' h hV' ↦ tmulSection_map G M (W i) (a i) V V' h hV') ?_
  intro i j V hi hj m
  by_cases hij : i = j
  · subst hij
    rfl
  · have : Subsingleton Γ(tensorModules G M, V) :=
      subsingleton_sections_of_avoiding_support (tensorModules G M) V fun y hy ↦
        notMem_supp_tensorSheaf_of_notMem_supp G M (hdisj i j hij y (hi hy) (hj hy))
    exact Subsingleton.elim _ _

/-- For an invertible sheaf `M` and a point `x` there is a section of `M` near `x` whose germ is a
basis of the stalk `M_x`. -/
theorem exists_germ_basis_of_isInvertible
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (x : X) :
    ∃ (W : X.Opens) (hx : x ∈ W) (a : M.val.obj (op W)),
      Function.Bijective fun c : ringStalk X.toRingedSpace x ↦
        c • grpGerm X.toRingedSpace M.val x W hx a := by
  have hloc : ∀ z : X.toRingedSpace.carrier, IsLocalRing (ringStalk X.toRingedSpace z) :=
    fun z ↦ X.isLocalRing z
  have hM : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M := ‹_›
  obtain ⟨N, ⟨ψ⟩⟩ := (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit
    (O := X.toRingedSpace.presheaf)
    (hO := (structureSheafRing X.toRingedSpace).property) M).mp hM
  obtain ⟨W, hxW, a, b, hab⟩ := DCAG.SheafOfModules.exists_tensorPairing_eq_unitSection ψ x
  exact ⟨W, hxW, a, (DCAG.SheafOfModules.bijective_smul_germ_of_tensorPairing_eq_unitSection
    ψ a b hab x hxW).2⟩

/-! ### The isomorphism -/

/-- Let `s` be a set such that each `x ∈ s` has an open neighbourhood `N x` that meets `s` only in
`x`. If `T x` is an open neighbourhood of `x` for `x ∈ s`, then the opens `N x ⊓ T x` and the
complement of `s` cover `X`, and two different ones do not meet in `s`. -/
private theorem exists_cover_of_discrete {s : Set X} (hs : IsClosed s) {N T : s → X.Opens}
    (hxN : ∀ x, (x : X) ∈ N x) (hN : ∀ x, ∀ y ∈ N x, y ∈ s → y = x) (hxT : ∀ x, (x : X) ∈ T x) :
    ∃ C : X.Opens, Disjoint (C : Set X) s ∧
      (∀ y : X, ∃ i : Option s, y ∈ i.elim C fun x ↦ N x ⊓ T x) ∧
      ∀ i j : Option s, i ≠ j → ∀ y : X, y ∈ i.elim C (fun x ↦ N x ⊓ T x) →
        y ∈ j.elim C (fun x ↦ N x ⊓ T x) → y ∉ s := by
  refine ⟨⟨sᶜ, hs.isOpen_compl⟩, disjoint_compl_left, fun y ↦ ?_, fun i j hij y hi hj hys ↦ ?_⟩
  · by_cases hy : y ∈ s
    · exact ⟨some ⟨y, hy⟩, hxN ⟨y, hy⟩, hxT ⟨y, hy⟩⟩
    · exact ⟨none, hy⟩
  · match i, j with
    | none, _ => exact hi hys
    | _, none => exact hj hys
    | some x, some x' =>
      exact hij (congrArg some (Subtype.ext ((hN x y hi.1 hys).symm.trans (hN x' y hj.1 hys))))

/-- If `G` is a coherent sheaf on a locally Noetherian scheme whose support has dimension at most
zero, then `G ⊗ M ≅ G` for every invertible sheaf `M`. -/
theorem nonempty_tensorModulesIso_of_topologicalKrullDim_supp_le_zero [IsLocallyNoetherian X]
    (G : X.Modules) [G.IsCoherent]
    (hG : topologicalKrullDim (SheafOfModules.supp G) ≤ 0) (M : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] :
    Nonempty (tensorModules G M ≅ G) := by
  classical
  choose N hxN hN using fun x : ↥(SheafOfModules.supp G) ↦
    exists_open_neighborhood_meets_support_singleton G hG x
  choose T hxT a hbasis using fun x : ↥(SheafOfModules.supp G) ↦
    exists_germ_basis_of_isInvertible M (x : X)
  have : G.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  obtain ⟨C, -, hW, hdisj⟩ :=
    exists_cover_of_discrete (SheafOfModules.isClosed_supp G) hxN hN hxT
  obtain ⟨φ, hφ⟩ := exists_hom_app_eq_tmulSection G M _ hW
    (fun i ↦ match i with
      | none => 0
      | some x => M.presheaf.map (homOfLE (inf_le_right : N x ⊓ T x ≤ T x)).op (a x)) hdisj
  have hiso : IsIso φ := by
    refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_stalk φ fun y ↦ ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    by_cases hy : y ∈ SheafOfModules.supp G
    · let x : SheafOfModules.supp G := ⟨y, hy⟩
      refine bijective_stalkMapL_of_germ_basis G M φ (N x ⊓ T x) _
        (fun V h s ↦ hφ (some x) V h s) y ⟨hxN x, hxT x⟩ ?_
      exact (grpGerm_restrictₛₗ M (inf_le_right : N x ⊓ T x ≤ T x) y
        ⟨hxN x, hxT x⟩ (a x)) ▸ hbasis x
    · exact bijective_stalkMapL_of_subsingleton G M φ y
        (SheafOfModules.subsingleton_stalk_of_notMem_supp G hy)
  exact ⟨(asIso φ).symm⟩

/-- An isomorphism `G ⊗ M ≅ G` for a coherent sheaf `G` with `natDimSupp G = 0` on a proper scheme
over a field and an invertible sheaf `M`. -/
noncomputable def tensorInvertibleIsoOfNatDimSupp (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (G : X.Modules)
    (hG : SheafOfModules.IsCoherent G) (hG0 : natDimSupp G = 0) (M : X.Modules)
    (hM : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
      X.presheaf (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj G).obj M : X.Modules) ≅
      G := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hdim : topologicalKrullDim (SheafOfModules.supp G) ≤ 0 := by
    by_cases hsupp : SheafOfModules.supp G = ∅
    · rw [(topologicalKrullDim_supp_eq_bot_iff G).2 hsupp]
      exact bot_le
    · rw [← coe_natDimSupp_eq k f G hsupp, hG0]
      simp
  exact Classical.choice
    (nonempty_tensorModulesIso_of_topologicalKrullDim_supp_le_zero G hdim M)

attribute [local instance] twistedSheaf_isCoherent

/-- Suppose that for every coherent `𝒢` with `natDimSupp 𝒢 ≠ 0` each first difference of the Euler
characteristics of the twists of `𝒢` is the difference of those of two coherent sheaves of smaller
`natDimSupp`. Then the Euler characteristics of the twists of a coherent sheaf `ℱ` are the values of
a rational polynomial which is zero or of total degree at most `dim Supp ℱ`. -/
theorem exists_eulerPolynomial_twistedSheaf_of_hstep (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]
    (hstep : ∀ (G : X.Modules) (_ : SheafOfModules.IsCoherent G), natDimSupp G ≠ 0 →
      ∀ i : Fin r,
      ∃ (G₁ G₂ : X.Modules) (_ : SheafOfModules.IsCoherent G₁)
        (_ : SheafOfModules.IsCoherent G₂),
        natDimSupp G₁ < natDimSupp G ∧ natDimSupp G₂ < natDimSupp G ∧
        ∀ n : Fin r → ℤ,
          (eulerCharacteristic k f (twistedSheaf G L (Function.update n i (n i + 1))) : ℚ) -
              eulerCharacteristic k f (twistedSheaf G L n) =
            eulerCharacteristic k f (twistedSheaf G₁ L n) -
              eulerCharacteristic k f (twistedSheaf G₂ L n))
    (F : X.Modules) (hF : SheafOfModules.IsCoherent F) :
    ∃ P : MvPolynomial (Fin r) ℚ,
      (P = 0 ∨ (P.totalDegree : WithBot ℕ∞) ≤ topologicalKrullDim (SheafOfModules.supp F)) ∧
      ∀ n : Fin r → ℤ, MvPolynomial.eval (fun j ↦ (n j : ℚ)) P =
        eulerCharacteristic k f (twistedSheaf F L n) :=
  exists_eulerPolynomial_twistedSheaf_of_eulerCharacteristic_twist_eq k f L natDimSupp
    (fun G hG hG0 n ↦ eulerCharacteristic_twistedSheaf_eq_of_tensorInvertibleIso L k f G hG
      (fun M hM ↦ tensorInvertibleIsoOfNatDimSupp k f G hG hG0 M hM) n)
    hstep F hF fun hsupp ↦ (coe_natDimSupp_eq k f F hsupp).le

end AlgebraicGeometry

end
