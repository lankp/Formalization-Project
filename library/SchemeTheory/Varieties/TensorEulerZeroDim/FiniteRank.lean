/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorEulerZeroDim/FiniteRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.FreeStalkBasis.LocalRank
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk
public import SchemeTheory.Varieties.TensorEulerZeroDim.Basic

/-!
# The Euler characteristic of a twist in dimension zero

Let `X` be proper over a field `k`, let `ℱ` be a coherent `𝒪_X`-module with `dim Supp ℱ ≤ 0` and let
`ℰ` be finite locally free of rank `n`. Then `χ(X, ℱ ⊗ ℰ) = n · χ(X, ℱ)`, which is
[Stacks, Tag 0AYT] (5). It follows from an isomorphism `ℰ ⊗ ℱ ≅ ℱ^{⊞ n}`, which exists because `ℰ`
is free on a neighborhood of each point of the support of `ℱ` and these points are isolated in the
support.

## Main results

* `TensorProduct.bijective_sum_tmul_right`: if `c ↦ ∑ⱼ cⱼ • bⱼ` is a bijection `(Fin n → R) → B`,
  then `g ↦ ∑ⱼ gⱼ ⊗ bⱼ` is a bijection `(Fin n → A) → A ⊗[R] B`.
* `DCAG.SheafOfModules.TensorStalkRingedSpace.bijective_sum_stalkMapL_of_germ_basis`: the sum of the
  morphisms `𝒢 ⟶ 𝒢 ⊗ ℳ` given by `n` sections of `ℳ` is bijective on the stalk at a point where the
  germs of the sections are a basis of the stalk of `ℳ`.
* `DCAG.SheafOfModules.TensorStalkRingedSpace.bijective_sum_stalkMapL_of_subsingleton`: a sum of
  morphisms `𝒢 ⟶ 𝒢 ⊗ ℳ` is bijective on the stalk at a point where the stalk of `𝒢` vanishes.
* `AlgebraicGeometry.nonempty_tensorSheafIso_biprodPow_of_topologicalKrullDim_supp_le_zero`:
  the isomorphism `ℰ ⊗ ℱ ≅ ℱ^{⊞ n}`.
* `AlgebraicGeometry.exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank`:
  `χ(X, ℰ ⊗ ℱ) = n · χ(X, ℱ)`.
* `AlgebraicGeometry.exists_eulerCharacteristic_tensorSheaf_eq_rank_mul`:
  `χ(X, ℱ ⊗ ℰ) = n · χ(X, ℱ)`, which is [Stacks, Tag 0AYT] (5).

## References

* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

/-- The tensor product of two sheaves of modules on the scheme `X`. -/
local macro:70 E:term:70 " ⊗ₘ[" X:term "] " F:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨(AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.presheaf,
      (AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.IsSheaf⟩).obj $E).obj $F)

namespace TensorProduct

/-- Let `A` and `B` be modules over a commutative ring `R` and let `b₁, …, bₙ` be a basis of `B`, in
the sense that `c ↦ ∑ⱼ cⱼ • bⱼ` is a bijection `(Fin n → R) → B`. Then `g ↦ ∑ⱼ gⱼ ⊗ bⱼ` is a
bijection `(Fin n → A) → A ⊗[R] B`. -/
theorem bijective_sum_tmul_right {R A B : Type u} [CommRing R] [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] {n : ℕ} (b : Fin n → B)
    (hb : Function.Bijective fun c : Fin n → R ↦ ∑ j, c j • b j) :
    Function.Bijective fun g : Fin n → A ↦ ∑ j, g j ⊗ₜ[R] b j := by
  classical
  have hlc : (Fintype.linearCombination R b : (Fin n → R) → B) = fun c ↦ ∑ j, c j • b j :=
    funext (Fintype.linearCombination_apply R b)
  let e : (Fin n → R) ≃ₗ[R] B :=
    LinearEquiv.ofBijective (Fintype.linearCombination R b) (by rwa [hlc])
  let bas : Module.Basis (Fin n) R B := Module.Basis.ofEquivFun e.symm
  have hbas : ∀ j, bas j = b j := fun j ↦ by simp [bas, e]
  let Ψ : (Fin n → A) ≃ₗ[R] TensorProduct R A B :=
    (Finsupp.linearEquivFunOnFinite R A (Fin n)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight bas).symm
  have hΨ : ∀ g : Fin n → A, Ψ g = ∑ j, g j ⊗ₜ[R] b j := by
    intro g
    change (TensorProduct.equivFinsuppOfBasisRight bas).symm
        ((Finsupp.linearEquivFunOnFinite R A (Fin n)).symm g) = _
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply,
      Finsupp.sum_fintype _ _ (fun i ↦ TensorProduct.zero_tmul A (bas i))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hbas j]; rfl
  rw [← funext hΨ]
  exact Ψ.bijective

end TensorProduct

namespace DCAG.SheafOfModules.TensorStalkRingedSpace

variable {X : RingedSpace.{u, u}}

/-- Let `𝒢` and `ℳ` be modules on a ringed space, let `a₁, …, aₙ` be sections of `ℳ` over an open
`W`, and let `ψⱼ : 𝒢 ⟶ 𝒢 ⊗ ℳ` be morphisms given by `s ↦ s ⊗ aⱼ` over every open contained in `W`.
If the germs of the `aⱼ` at `y ∈ W` form a basis of the stalk `ℳ_y`, then the map `(gⱼ) ↦ ∑ⱼ
(ψⱼ)_y(gⱼ)` from `(𝒢_y)ⁿ` to the stalk of `𝒢 ⊗ ℳ` at `y` is bijective. -/
theorem bijective_sum_stalkMapL_of_germ_basis (G M : SheafOfModules.{u} (structureSheafRing X))
    {n : ℕ} (ψ : Fin n → (G ⟶ (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        X.IsSheaf⟩).obj (G)).obj (M)))) (W : Opens X.carrier)
    (a : Fin n → M.val.obj (op W))
    (hψ : ∀ (j : Fin n) (V : Opens X.carrier) (h : V ≤ W) (s : G.val.obj (op V)),
      ((ψ j).val.app (op V)).hom s = toTensorSheafSection X G M (op V)
        (s ⊗ₜ[X.presheaf.obj (op V)] ((M.val).restrictₛₗ ((homOfLE h).op)) (a j)))
    (y : X.carrier) (hy : y ∈ W)
    (hbasis : Function.Bijective fun c : Fin n → ringStalk X y ↦
      ∑ j, c j • grpGerm X M.val y W hy (a j)) :
    Function.Bijective (fun g : Fin n → grpStalk X G.val y ↦
      ∑ j, stalkMapL X G.val ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
            X.IsSheaf⟩).obj (G)).obj (M))).val (ψ j).val y (g j)) := by
  have hcomp : ((tensorStalkIso X y G M) ∘
        (fun g : Fin n → grpStalk X G.val y ↦
          ∑ j, stalkMapL X G.val ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
                X.IsSheaf⟩).obj (G)).obj (M))).val (ψ j).val y (g j)))
      = fun g : Fin n → grpStalk X G.val y ↦
        ∑ j, g j ⊗ₜ[ringStalk X y] grpGerm X M.val y W hy (a j) := by
    funext g
    change (tensorStalkIso X y G M) (∑ j, _) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      tensorStalkIso_stalkMapL_eq G M (ψ j) W (a j) (hψ j) y hy (g j)
  refine (Function.Bijective.of_comp_iff' (tensorStalkIso X y G M).bijective _).mp ?_
  rw [hcomp]
  exact TensorProduct.bijective_sum_tmul_right _ hbasis

/-- Let `𝒢` and `ℳ` be modules on a ringed space and let `ψ₁, …, ψₙ : 𝒢 ⟶ 𝒢 ⊗ ℳ` be morphisms. If
the stalk `𝒢_y` vanishes, then the map `(gⱼ) ↦ ∑ⱼ (ψⱼ)_y(gⱼ)` from `(𝒢_y)ⁿ` to the stalk of `𝒢 ⊗ ℳ`
at `y` is bijective. -/
theorem bijective_sum_stalkMapL_of_subsingleton
    (G M : SheafOfModules.{u} (structureSheafRing X)) {n : ℕ}
    (ψ : Fin n → (G ⟶ (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        X.IsSheaf⟩).obj (G)).obj (M)))) (y : X.carrier)
    (h : Subsingleton (grpStalk X G.val y)) :
    Function.Bijective (fun g : Fin n → grpStalk X G.val y ↦
      ∑ j, stalkMapL X G.val ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
            X.IsSheaf⟩).obj (G)).obj (M))).val (ψ j).val y (g j)) :=
  have _htgt := subsingleton_grpStalk_tensorSheaf G M y h
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- If the germs of sections over `V` form a basis of a stalk, then so do the germs of their
restrictions to a smaller open `U`. -/
private theorem bijective_sum_smul_grpGerm_of_le (E : SheafOfModules.{u} (structureSheafRing X))
    {n : ℕ} {U V : Opens X.carrier} (h : U ≤ V) {y : X.carrier} (hy : y ∈ U)
    (a : Fin n → E.val.obj (op V)) (b : Fin n → E.val.obj (op U))
    (hab : ∀ j, b j = E.val.presheaf.map (homOfLE h).op (a j))
    (hb : Function.Bijective fun c : Fin n → ringStalk X y ↦
      ∑ j, c j • grpGerm X E.val y V (h hy) (a j)) :
    Function.Bijective fun c : Fin n → ringStalk X y ↦
      ∑ j, c j • grpGerm X E.val y U hy (b j) := by
  have hres (j : Fin n) : grpGerm X E.val y U hy (b j) = grpGerm X E.val y V (h hy) (a j) :=
    (congrArg _ (hab j)).trans
      (TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) E.val.presheaf (homOfLE h) y hy
        (a j))
  simpa only [hres] using hb

end DCAG.SheafOfModules.TensorStalkRingedSpace

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- For a coherent `𝒢` with support of dimension at most zero and `ℰ` finite locally free of rank
`n`, there are `n` maps `𝒢 ⟶ 𝒢 ⊗ ℰ` which at each point of the support are multiplication by the
germs of a basis of the stalk of `ℰ`. -/
private theorem exists_hom_germ_basis [IsLocallyNoetherian X] (G : X.Modules) [G.IsCoherent]
    (hG : topologicalKrullDim (_root_.SheafOfModules.supp G) ≤ 0) (E : X.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n] :
    ∃ ψ : Fin n → (G ⟶ tensorModules G E), ∀ y : X,
      Function.Bijective (fun g : Fin n → grpStalk X.toRingedSpace G.val y ↦
        ∑ j, stalkMapL X.toRingedSpace G.val (tensorModules G E).val (ψ j).val y (g j)) := by
  classical
  choose N hxN hN using fun x : ↥(_root_.SheafOfModules.supp G) ↦
    exists_open_neighborhood_meets_support_singleton G hG x
  choose T hxT a hbasis using fun x : ↥(_root_.SheafOfModules.supp G) ↦
    exists_germ_basis_of_isFiniteLocallyFreeOfRank E n ‹_› (x : X)
  have : G.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  let W : Option ↥(_root_.SheafOfModules.supp G) → X.Opens := fun i ↦ i.elim
    ⟨(_root_.SheafOfModules.supp G)ᶜ, (SheafOfModules.isClosed_supp G).isOpen_compl⟩
    fun x ↦ N x ⊓ T x
  let A : (i : Option ↥(_root_.SheafOfModules.supp G)) → Fin n → Γ(E, W i)
    | none => fun _ ↦ 0
    | some x => fun j ↦ E.presheaf.map (homOfLE (inf_le_right : N x ⊓ T x ≤ T x)).op (a x j)
  have hW (y : X) : ∃ i, y ∈ W i :=
    if hy : y ∈ _root_.SheafOfModules.supp G then ⟨some ⟨y, hy⟩, hxN ⟨y, hy⟩, hxT ⟨y, hy⟩⟩
    else ⟨none, hy⟩
  have hdisj : ∀ i j, i ≠ j → ∀ y : X, y ∈ W i → y ∈ W j → y ∉ _root_.SheafOfModules.supp G
    | none, _, _, _, hi, _, hys => hi hys
    | _, none, _, _, _, hj, hys => hj hys
    | some x, some x', hij, y, hi, hj, hys =>
      hij (congrArg some (Subtype.ext ((hN x y hi.1 hys).symm.trans (hN x' y hj.1 hys))))
  choose ψ hψ using fun j : Fin n ↦ exists_hom_app_eq_tmulSection G E W hW (fun i ↦ A i j) hdisj
  refine ⟨ψ, fun y ↦ ?_⟩
  by_cases hy : y ∈ _root_.SheafOfModules.supp G
  · refine DCAG.SheafOfModules.TensorStalkRingedSpace.bijective_sum_stalkMapL_of_germ_basis G E ψ
      (W (some ⟨y, hy⟩)) (A (some ⟨y, hy⟩)) (fun j V h s ↦ hψ j (some ⟨y, hy⟩) V h s) y
      ⟨hxN ⟨y, hy⟩, hxT ⟨y, hy⟩⟩ ?_
    exact DCAG.SheafOfModules.TensorStalkRingedSpace.bijective_sum_smul_grpGerm_of_le E
      inf_le_right _ (a ⟨y, hy⟩) _ (fun _ ↦ rfl) (hbasis ⟨y, hy⟩)
  · exact DCAG.SheafOfModules.TensorStalkRingedSpace.bijective_sum_stalkMapL_of_subsingleton G E ψ y
      (SheafOfModules.subsingleton_stalk_of_notMem_supp G hy)

/-- Let `X` be a locally Noetherian scheme, `𝒢` a coherent module with support of dimension at most
zero and `ℰ` a finite locally free module of rank `n`. Then `ℰ ⊗ 𝒢 ≅ 𝒢^{⊞ n}`. -/
theorem nonempty_tensorSheafIso_biprodPow_of_topologicalKrullDim_supp_le_zero
    [IsLocallyNoetherian X] (G : X.Modules) [G.IsCoherent]
    (hG : topologicalKrullDim (_root_.SheafOfModules.supp G) ≤ 0) (E : X.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n] :
    Nonempty (((E ⊗ₘ[X] G) :
      X.Modules) ≅
      Scheme.Modules.biprodPow G n) := by
  obtain ⟨ψ, hψ⟩ := exists_hom_germ_basis G hG E n
  have := isIso_biprodPowDesc_of_bijective_sum_stalkMap G _ n ψ hψ
  exact ⟨(DCAG.SheafOfModules.TensorPresentations.tensorSheafSwap X.toRingedSpace E G).trans
    (asIso (Scheme.Modules.biprodPowDesc G (tensorModules G E) n ψ)).symm⟩

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k))

/-- Let `X` be proper over a field, `𝒢` a coherent module with support of dimension at most zero and
`ℰ` a finite locally free module of rank `n`. Then `ℰ ⊗ 𝒢` is coherent and `χ(X, ℰ ⊗ 𝒢) = n · χ(X,
𝒢)`. This is [Stacks, Tag 0AYT] (5) with the factors exchanged. -/
theorem exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank [IsProper f]
    (E G : X.Modules) (n : ℕ) [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n]
    [SheafOfModules.IsCoherent G]
    (hdim : topologicalKrullDim (_root_.SheafOfModules.supp G) ≤ 0) :
    ∃ hT : (E ⊗ₘ[X] G).IsCoherent,
      @eulerCharacteristic k _ X f _ (E ⊗ₘ[X] G) hT =
        (n : ℤ) * eulerCharacteristic k f G :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  (nonempty_tensorSheafIso_biprodPow_of_topologicalKrullDim_supp_le_zero G hdim E n).elim
    fun e ↦ exists_eulerCharacteristic_tensorSheaf_eq_mul_of_iso_biprodPow k f E G n e

/-- **[Stacks, Tag 0AYT] (5)** Let `X` be a proper scheme over a field `k`, let `ℱ` be a coherent
module with `dim Supp ℱ ≤ 0` and let `ℰ` be a finite locally free module of rank `n`. Then `ℱ ⊗ ℰ`
is coherent and `χ(X, ℱ ⊗ ℰ) = n · χ(X, ℱ)`. -/
@[stacks 0AYT "tensor_rank"]
theorem exists_eulerCharacteristic_tensorSheaf_eq_rank_mul [IsProper f] (F : X.Modules)
    [SheafOfModules.IsCoherent F]
    (hdim : topologicalKrullDim (_root_.SheafOfModules.supp F) ≤ 0) (E : X.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n] :
    ∃ h : (F ⊗ₘ[X] E).IsCoherent,
      @eulerCharacteristic k _ X f _ (F ⊗ₘ[X] E) h =
        (n : ℤ) * eulerCharacteristic k f F := by
  obtain ⟨hT, hχ⟩ :=
    exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank k f E F n hdim
  have e : ((F ⊗ₘ[X] E) :
    X.Modules) ≅
      ((E ⊗ₘ[X] F) : X.Modules) :=
    DCAG.SheafOfModules.TensorPresentations.tensorSheafSwap X.toRingedSpace F E
  have hF : (F ⊗ₘ[X] E).IsCoherent := by
    let P : ObjectProperty X.Modules := fun M ↦ M.IsCoherent
    have : P.IsWeakSerreClass := _root_.DCAG.SheafOfModules.coherentModules_isWeakSerreClass
    exact P.prop_of_iso e.symm hT
  exact ⟨hF, (@eulerCharacteristic_eq_of_iso k _ X f _ _ _ hF hT e).trans hχ⟩

end AlgebraicGeometry
