/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleSummandNoSliceSheafify.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover

/-!
# Invertible sheaves of modules are locally direct summands of free ones

## Main definitions

* `DCAG.Sites.homEquivOfIsLocallyBijective`: a locally bijective morphism of presheaves induces a
  bijection between the morphisms to a sheaf.

## Main results

* `DCAG.SheafOfModules.exists_cover_isDirectSummand_finiteFree`: every object has a covering on
  whose members a given invertible sheaf of modules is a direct summand of a finite free one.
  Sheafification on the slices is not assumed.

## References

* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory
open DCAG (ringPresheaf)

open scoped TensorProduct

universe v u w

namespace DCAG.Sites

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Bijective

variable {X Y N : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (f : X ⟶ Y)
  (hN : Presheaf.IsSheaf J N)

include hN in
/-- Two morphisms into a separated presheaf which agree after a locally surjective morphism
agree. -/
theorem injective_comp [Presheaf.IsLocallySurjective J f] :
    Function.Injective (fun g : Y ⟶ N => f ≫ g) := by
  intro g₁ g₂ h
  have h' : f ≫ g₁ = f ≫ g₂ := h
  ext Z s
  refine hN.isSeparated _ _ (Presheaf.imageSieve_mem J f s) _ _ ?_
  rintro W p ⟨t, ht⟩
  have e₁ := NatTrans.naturality_apply g₁ p.op s
  have e₂ := NatTrans.naturality_apply g₂ p.op s
  have hcomp : ∀ g : Y ⟶ N, g.app (op W) (f.app (op W) t) = (f ≫ g).app (op W) t :=
    fun _ => rfl
  have key : g₁.app (op W) (Y.map p.op s) = g₂.app (op W) (Y.map p.op s) := by
    rw [← ht, hcomp g₁, hcomp g₂, h']
  rw [e₁, e₂] at key
  exact key

variable [Presheaf.IsLocallyInjective J f] (ψ : X ⟶ N)

include hN in
/-- Sections of `X` with the same image under a locally injective `f` have the same image under
any morphism into a sheaf. -/
theorem app_congr_of_app_eq {Z : Cᵒᵖ} (a b : ToType (X.obj Z))
    (h : f.app Z a = f.app Z b) : ψ.app Z a = ψ.app Z b := by
  refine hN.isSeparated _ _ (Presheaf.equalizerSieve_mem J f a b h) _ _ ?_
  intro W p hp
  rw [← NatTrans.naturality_apply ψ p.op a, ← NatTrans.naturality_apply ψ p.op b]
  exact congrArg (fun z => ψ.app (op W) z) hp

include hN in
/-- The underlying presheaf of sets of a sheaf of abelian groups is a sheaf. -/
theorem isSheaf_comp_forget : Presieve.IsSheaf J (N ⋙ forget AddCommGrpCat.{w}) :=
  (isSheaf_iff_isSheaf_of_type J _).1
    ((sheafCompose J (forget AddCommGrpCat.{w})).obj ⟨N, hN⟩).2

include hN in
/-- The local values `ψ (local preimage of s)` form a compatible family on the image sieve of
`s`: two local preimages have the same image under `f`, hence under `ψ`. -/
theorem localValues_compatible {U : C} (s : ToType (Y.obj (op U))) :
    Presieve.FamilyOfElements.Compatible
      (P := N ⋙ forget AddCommGrpCat.{w})
      (fun W p hp => ψ.app (op W) (Presheaf.localPreimage f s p hp)) := by
  intro W₁ W₂ T g₁ g₂ p₁ p₂ h₁ h₂ hcomm
  change N.map g₁.op (ψ.app (op W₁) (Presheaf.localPreimage f s p₁ h₁))
      = N.map g₂.op (ψ.app (op W₂) (Presheaf.localPreimage f s p₂ h₂))
  rw [← NatTrans.naturality_apply ψ g₁.op, ← NatTrans.naturality_apply ψ g₂.op]
  refine app_congr_of_app_eq f hN ψ _ _ ?_
  rw [NatTrans.naturality_apply f g₁.op, NatTrans.naturality_apply f g₂.op,
    Presheaf.app_localPreimage f s p₁ h₁, Presheaf.app_localPreimage f s p₂ h₂,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hcomm]

include hN in
/-- The glued extension of `ψ` along `f`, characterised by its local values: it is the unique
family of sections of `N` whose restriction along any arrow `p` with `f t = s|ₚ` is `ψ t`. -/
theorem exists_glue [Presheaf.IsLocallySurjective J f] :
    ∃ val : ∀ Z : Cᵒᵖ, ToType (Y.obj Z) → ToType (N.obj Z),
      ∀ (Z : Cᵒᵖ) (s : ToType (Y.obj Z)) (W : C) (p : W ⟶ Z.unop)
        (t : ToType (X.obj (op W))), f.app (op W) t = Y.map p.op s →
          N.map p.op (val Z s) = ψ.app (op W) t := by
  classical
  have hNt := isSheaf_comp_forget (J := J) (N := N) hN
  refine ⟨fun Z s => (hNt (Presheaf.imageSieve f s) (Presheaf.imageSieve_mem J f s)).amalgamate
      _ (localValues_compatible f hN ψ s), ?_⟩
  intro Z s W p t ht
  have hp : (Presheaf.imageSieve f s).arrows p := ⟨t, ht⟩
  refine ((hNt (Presheaf.imageSieve f s) (Presheaf.imageSieve_mem J f s)).valid_glue
    (localValues_compatible f hN ψ s) p hp).trans (app_congr_of_app_eq f hN ψ _ _ ?_)
  rw [Presheaf.app_localPreimage f s p hp, ht]

include hN in
/-- Every morphism into a sheaf extends along a locally bijective morphism. -/
theorem exists_comp_eq [Presheaf.IsLocallySurjective J f] : ∃ g : Y ⟶ N, f ≫ g = ψ := by
  classical
  obtain ⟨val, hval⟩ := exists_glue f hN ψ
  have hadd : ∀ (Z : Cᵒᵖ) (s₁ s₂ : ToType (Y.obj Z)),
      val Z (s₁ + s₂) = val Z s₁ + val Z s₂ := by
    intro Z s₁ s₂
    refine hN.isSeparated _ _ (J.intersection_covering
      (Presheaf.imageSieve_mem J f s₁) (Presheaf.imageSieve_mem J f s₂)) _ _ ?_
    rintro W p ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    have hsum : f.app (op W) (t₁ + t₂) = Y.map p.op (s₁ + s₂) := by
      rw [map_add, ht₁, ht₂, map_add]
    rw [hval Z (s₁ + s₂) W p (t₁ + t₂) hsum, map_add, map_add, hval Z s₁ W p t₁ ht₁,
      hval Z s₂ W p t₂ ht₂]
  let happ : ∀ Z : Cᵒᵖ, Y.obj Z ⟶ N.obj Z := fun Z =>
    ConcreteCategory.ofHom (C := AddCommGrpCat.{w}) (AddMonoidHom.mk' (val Z) (hadd Z))
  refine ⟨{ app := happ, naturality := ?_ }, ?_⟩
  · intro Z Z' g
    ext s
    refine hN.isSeparated _ _ (J.pullback_stable g.unop (Presheaf.imageSieve_mem J f s)) _ _ ?_
    rintro W p ⟨t, ht⟩
    have hLHS : N.map p.op (val Z' (Y.map g s)) = ψ.app (op W) t := by
      refine hval Z' (Y.map g s) W p t ?_
      rw [ht, ← Functor.map_comp_apply, show (p ≫ g.unop).op = g ≫ p.op by simp]
    have hRHS : N.map p.op (N.map g (val Z s)) = ψ.app (op W) t := by
      rw [← Functor.map_comp_apply]
      exact hval Z s W (p ≫ g.unop) t ht
    change N.map p.op (val Z' (Y.map g s)) = N.map p.op (N.map g (val Z s))
    rw [hLHS, hRHS]
  · ext Z t
    have h := hval Z (f.app Z (t : ToType (X.obj Z))) Z.unop (𝟙 Z.unop) t (by simp)
    exact (show val Z (f.app Z t) = ψ.app Z t by simpa using h)

include hN in
/-- Composition with a locally bijective morphism is a bijection on morphisms into a sheaf. -/
theorem bijective_comp [Presheaf.IsLocallySurjective J f] :
    Function.Bijective (fun g : Y ⟶ N => f ≫ g) :=
  ⟨injective_comp f hN, fun ψ => exists_comp_eq f hN ψ⟩

end Bijective

/-- A locally bijective morphism of presheaves of abelian groups is in `J.W`, with no sheafification
hypothesis. -/
theorem W_of_isLocallyBijective {X Y : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (f : X ⟶ Y)
    [Presheaf.IsLocallyInjective J f] [Presheaf.IsLocallySurjective J f] : J.W f :=
  fun _ hN => bijective_comp f hN

/-- A morphism of abelian presheaves to a sheaf that is linear after composition with a locally
surjective linear morphism is linear. -/
private lemma map_smul_of_comp_eq {R : Cᵒᵖ ⥤ RingCat.{w}} {M₁ M₂ N : PresheafOfModules.{w} R}
    (f : M₁ ⟶ M₂) (hN : Presheaf.IsSheaf J N.presheaf) [PresheafOfModules.IsLocallySurjective J f]
    (ψ : M₁ ⟶ N) (φ : M₂.presheaf ⟶ N.presheaf)
    (hφ : ∀ (Z : Cᵒᵖ) (x : M₁.obj Z), φ.app Z (f.app Z x) = ψ.app Z x)
    (Z : Cᵒᵖ) (r : R.obj Z) (y : M₂.obj Z) :
    (φ.app Z (r • y) : N.obj Z) = r • (φ.app Z y : N.obj Z) := by
  apply hN.isSeparated _ _
    (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf R).map f) y)
  rintro W p ⟨x : M₁.obj _, hx : f.app _ x = M₂.map p.op y⟩
  have hφ' : ∀ z : M₂.obj Z, φ.app _ (M₂.map p.op z) = N.map p.op (φ.app _ z) :=
    CategoryTheory.congr_fun (φ.naturality p.op)
  change N.map p.op (φ.app Z (r • y)) = N.map p.op (r • φ.app Z y)
  have hR : N.map p.op (r • φ.app Z y) = (R.map p.op r) • φ.app (op W) (M₂.map p.op y) :=
    (N.map_smul p.op r (φ.app Z y)).trans
      (congrArg (fun z => (R.map p.op r) • z) (hφ' y).symm)
  have e : M₂.map p.op (r • y) = f.app (op W) ((R.map p.op r) • x) :=
    (M₂.map_smul p.op r y).trans ((congrArg (fun z => (R.map p.op r) • z) hx.symm).trans
      ((f.app (op W)).hom.map_smul _ _).symm)
  refine (hφ' (r • y)).symm.trans (Eq.trans ?_ hR.symm)
  refine (congrArg (fun z => φ.app (op W) z) e).trans ((hφ (op W) _).trans ?_)
  refine ((ψ.app (op W)).hom.map_smul (R.map p.op r) x).trans ?_
  exact congrArg (fun z => (R.map p.op r) • z)
    ((hφ (op W) x).symm.trans (congrArg (fun z => φ.app (op W) z) hx))

/-- `PresheafOfModules.homEquivOfIsLocallyBijective` with no sheafification hypothesis: a locally
bijective morphism of presheaves of modules induces a bijection on morphisms into a sheaf of
modules. -/
noncomputable def homEquivOfIsLocallyBijective {R : Cᵒᵖ ⥤ RingCat.{w}}
    {M₁ M₂ N : PresheafOfModules.{w} R} (f : M₁ ⟶ M₂)
    (hN : Presheaf.IsSheaf J N.presheaf)
    [PresheafOfModules.IsLocallySurjective J f] [PresheafOfModules.IsLocallyInjective J f] :
    (M₂ ⟶ N) ≃ (M₁ ⟶ N) where
  toFun φ := f ≫ φ
  invFun ψ := PresheafOfModules.homMk (((W_of_isLocallyBijective
      ((PresheafOfModules.toPresheaf R).map f)).homEquiv _ hN).symm
      ((PresheafOfModules.toPresheaf R).map ψ)) (by
        obtain ⟨φ, hφ⟩ := ((W_of_isLocallyBijective
          ((PresheafOfModules.toPresheaf R).map f)).homEquiv _ hN).surjective
          ((PresheafOfModules.toPresheaf R).map ψ)
        simp only [← hφ, Equiv.symm_apply_apply]
        exact map_smul_of_comp_eq f hN ψ φ
          fun Z x ↦ CategoryTheory.congr_fun (congr_app hφ Z) x)
  left_inv φ := (PresheafOfModules.toPresheaf _).map_injective
    (((W_of_isLocallyBijective
      ((PresheafOfModules.toPresheaf R).map f)).homEquiv _ hN).left_inv
      ((PresheafOfModules.toPresheaf R).map φ))
  right_inv ψ := (PresheafOfModules.toPresheaf _).map_injective
    (((W_of_isLocallyBijective
      ((PresheafOfModules.toPresheaf R).map f)).homEquiv _ hN).right_inv
      ((PresheafOfModules.toPresheaf R).map ψ))

end DCAG.Sites

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {hO : Presheaf.IsSheaf J (ringPresheaf O)}

/-- The morphism from `L` to a finite power of the structure sheaf of finitely many sections of `L`
and its inverse is a split monomorphism if the sum of their pairings is `1`. -/
theorem isSplitMono_of_dualBasis'
    {Lp Np : PresheafOfModules.{w} (ringPresheaf
      O)}
    (hLp : Presheaf.IsSheaf J Lp.presheaf)
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    [PresheafOfModules.IsLocallySurjective J ψ] [PresheafOfModules.IsLocallyInjective J ψ]
    {n : ℕ} (x : Fin n → Lp.sections) (y : Fin n → Np.sections)
    (c : ∀ W : Cᵒᵖ, Fin n → O.obj W)
    (hc : ∀ (W : Cᵒᵖ) (j : Fin n), ψ.app W ((x j).eval W ⊗ₜ (y j).eval W) = c W j)
    (hsum : ∀ W : Cᵒᵖ, ∑ j, c W j = 1) :
    ∃ s : (⟨Lp, hLp⟩ : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      O hO)) ⟶
        ∏ᶜ fun _ : Fin n ↦ SheafOfModules.unit
          (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO),
      IsSplitMono s := by
  classical
  set L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
    ⟨Lp, hLp⟩ with hL
  set E := DCAG.Sites.homEquivOfIsLocallyBijective ψ hLp with hE
  let α : Fin n → (L ⟶ SheafOfModules.unit
    (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :=
    fun j ↦ ⟨coev Lp Np (y j) ≫ ψ⟩
  let ρ : Fin n → (SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O
    hO) ⟶ L) :=
    fun j ↦ ⟨E.symm (proj Lp Np ψ (x j))⟩
  have hρ : ∀ j, ψ ≫ (ρ j).val = proj Lp Np ψ (x j) := fun j ↦ E.apply_symm_apply _
  have key : ∑ j, α j ≫ ρ j = 𝟙 L := by
    refine SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun W ↦
      ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_))
    have hj : ∀ j : Fin n, (α j ≫ ρ j).val.app W v = c W j • v := fun j ↦ by
      have e1 : (α j ≫ ρ j).val = coev Lp Np (y j) ≫ proj Lp Np ψ (x j) := by
        change (coev Lp Np (y j) ≫ ψ) ≫ (ρ j).val = _
        rw [Category.assoc, hρ]
      rw [e1]
      exact coev_proj_app Lp Np ψ (x j) (y j) W v (c W j) (hc W j)
    rw [app_sum Finset.univ (fun j ↦ α j ≫ ρ j) W v, Finset.sum_congr rfl (fun j _ ↦ hj j),
      ← Finset.sum_smul, hsum W]
    exact (one_smul ..)
  refine ⟨Pi.lift α, ⟨⟨∑ j, Pi.π _ j ≫ ρ j, ?_⟩⟩⟩
  simpa only [Preadditive.comp_sum, ← Category.assoc, Pi.lift_comp_π] using key

/-- Let the sum of the pairings of finitely many sections of `L` and its inverse over `V` be `1`.
Then the restriction of `L` to `V` is a direct summand of a finite free sheaf of modules. -/
theorem exists_isSplitMono_over' (V : C)
    (hO : Presheaf.IsSheaf J (ringPresheaf O))
    {Lp Np : PresheafOfModules.{w} (ringPresheaf
      O)}
    (hLp : Presheaf.IsSheaf J Lp.presheaf)
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    [PresheafOfModules.IsLocallySurjective J ψ] [PresheafOfModules.IsLocallyInjective J ψ]
    {n : ℕ} (x : Fin n → Lp.obj (op V)) (y : Fin n → Np.obj (op V))
    (hxy : ∑ j, ψ.app (op V) (x j ⊗ₜ y j) = (1 : O.obj (op V))) :
    ∃ s : (⟨Lp, hLp⟩ : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
      O hO)).over V ⟶
        ∏ᶜ fun _ : Fin n ↦ SheafOfModules.unit
          ((DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO).over V),
      IsSplitMono s := by
  classical
  refine isSplitMono_of_dualBasis' (J := J.over V)
    (Lp := (sliceFunctor (O := O) V).obj Lp) (Np := (sliceFunctor (O := O) V).obj Np)
    (hO := (Over.forget V).op_comp_isSheaf_of_isSheaf (J.over V) J _ hO)
    (hLp := (Over.forget V).op_comp_isSheaf_of_isSheaf (J.over V) J _ hLp)
    (slicePairing V ψ) (fun j => sliceSection V (x j)) (fun j => sliceSection V (y j))
    (fun W j => (𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O))).map
      (W.unop.hom).op (ψ.app (op V) (x j ⊗ₜ y j)))
    (fun W j => ?_) (fun W => ?_)
  · exact PresheafOfModules.naturality_apply ψ (W.unop.hom).op (x j ⊗ₜ y j)
  · have hs : ∑ j, (𝟙_ (PresheafOfModules.{w}
    (ringPresheaf O))).map
          (W.unop.hom).op (ψ.app (op V) (x j ⊗ₜ y j))
        = (𝟙_ (PresheafOfModules.{w}
          (ringPresheaf O))).map
          (W.unop.hom).op (∑ j, ψ.app (op V) (x j ⊗ₜ y j)) :=
      (map_sum _ _ _).symm
    refine hs.trans ((congrArg (fun z =>
      (𝟙_ (PresheafOfModules.{w} (ringPresheaf
        O))).map
        (W.unop.hom).op z) hxy).trans ?_)
    exact PresheafOfModules.unit_map_one _ _

variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Every object has a covering on whose members a given invertible sheaf of modules is a direct
summand of a finite free one. -/
@[stacks 0B8N "(b), invertible_local_summand"]
theorem exists_cover_isDirectSummand_finiteFree
    (hO : Presheaf.IsSheaf J (ringPresheaf O))
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      [IsInvertible O hO L] (U : C) :
    ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ U),
      Sieve.generate (Presieve.ofArrows V f) ∈ J U ∧
        ∀ i : I, ∃ n : ℕ,
          ∃ s : L.over (V i) ⟶
              ∏ᶜ (fun _ : Fin n ↦
                SheafOfModules.unit ((DCAG.SheafOfModules.TensorSheafification.structureSheaf O
                  hO).over (V i))),
            IsSplitMono s := by
  classical
  obtain ⟨Lp, hLp, rfl⟩ : ∃ (Lp : PresheafOfModules.{w}
    (ringPresheaf O))
      (hLp : Presheaf.IsSheaf J Lp.presheaf),
      L = (⟨Lp, hLp⟩ : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
        O hO)) :=
    ⟨L.val, L.isSheaf, rfl⟩
  obtain ⟨Np, ψ, hsurj, hinj⟩ := exists_locallyBijective_pairing (hO := hO) hLp inferInstance
  obtain ⟨S, hSdef⟩ : ∃ S : Sieve U,
      S = imgSieve (A := SheafOfModules.unit
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) ψ
        (1 : O.obj (op U)) := ⟨_, rfl⟩
  have hS : S ∈ J U := by
    rw [hSdef]
    exact Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map ψ) _
  refine ⟨Σ W : C, {g : W ⟶ U // S.arrows g}, fun i => i.1, fun i => i.2.1, ?_, ?_⟩
  · refine J.superset_covering ?_ hS
    intro W g hg
    exact ⟨W, 𝟙 W, g,
      Presieve.ofArrows.mk (⟨W, g, hg⟩ : Σ W : C, {g : W ⟶ U // S.arrows g}),
      Category.id_comp g⟩
  · rintro ⟨W, g, hg⟩
    rw [hSdef] at hg
    obtain ⟨t, ht⟩ := hg
    obtain ⟨n, x, y, hxy⟩ := exists_fin_tmul_eq t
    refine ⟨n, exists_isSplitMono_over' W hO hLp ψ x y ?_⟩
    have h1 : ∑ j, ψ.app (op W) (x j ⊗ₜ y j) = ψ.app (op W) (∑ j, x j ⊗ₜ y j) :=
      (map_sum _ _ _).symm
    exact h1.trans ((congrArg (fun z => ψ.app (op W) z) hxy).trans
      (ht.trans (PresheafOfModules.unit_map_one _ _)))

end DCAG.SheafOfModules

end
