/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorPresentationExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPresentationExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorBifunctorStalk

/-!
# The exact sequence of exterior powers of a presentation

## Main definitions

* `SheafOfModules.ExtPresentation.extDesc`: the homomorphism of the exterior algebras of a morphism
  `p : M₁ ⟶ M`.
* `SheafOfModules.ExtPresentation.extComplex`: the complex `M₂ ⊗ ⋀^k M₁ ⟶ ⋀^{k+1} M₁ ⟶ ⋀^{k+1} M`.

## Main results

* `SheafOfModules.ExtPresentation.exteriorPowerStalkEquiv_extDesc`: on stalks, `extDesc` is the
  exterior power of `p`.
* `SheafOfModules.ExtPresentation.epi_extDesc_app`: the exterior powers of an epimorphism are
  epimorphisms.
* `SheafOfModules.ExtPresentation.exteriorPresentation_exact`: Let `M₂ ⟶ M₁ ⟶ M ⟶ 0` be exact. Then
  `M₂ ⊗ ⋀^k M₁ ⟶ ⋀^{k+1} M₁ ⟶ ⋀^{k+1} M ⟶ 0` is exact.

## References

* [Stacks Project, Tag 00DO](https://stacks.math.columbia.edu/tag/00DO)
* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace CategoryTheory.Sheaf
open SheafOfModules.SymPresentation
open scoped TensorProduct

universe u

namespace ExteriorAlgebra

/-- The product of `n + 1` vectors is the first times that of the others. -/
theorem ιMulti_succ_head {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (n : ℕ) (v : Fin (n + 1) → M) :
    ιMulti R (n + 1) v = ι R (v 0) * ιMulti R n fun i ↦ v i.succ :=
  ιMulti_succ_apply v

end ExteriorAlgebra

namespace SheafOfModules.ExtPresentation

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {M₂ M₁ M : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  {A' B' : GradedAlgebra.{u, u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}
  (ι : M₁ ⟶ A'.piece 1) (κ : M ⟶ B'.piece 1)
  (hA' : GradedAlgebra.IsExteriorAlgebra A' ι) (hB' : GradedAlgebra.IsExteriorAlgebra B' κ)
  (p : M₁ ⟶ M)

/-! ### The second map of the presentation sequence -/

/-- The homomorphism of the exterior algebras of a morphism `p : M₁ ⟶ M`. -/
noncomputable abbrev extDesc : GradedAlgebra.UnitalHom A' B' :=
  hA'.isUniversal.descComp p κ (GradedAlgebra.squareZero_comp p hB'.1)

/-- The homomorphism `extDesc` in degree one is `p`. -/
theorem extDesc_app_one (U : (Opens ↥X)ᵒᵖ) (y : M₁.val.obj U) :
    ((extDesc ι κ hA' hB' p).app 1).val.app U (ι.val.app U y) =
      κ.val.app U (p.val.app U y) :=
  hom_congr_app_apply
    (hA'.isUniversal.descComp_extends p κ (GradedAlgebra.squareZero_comp p hB'.1)) U y

/-- The inverse of `exteriorPowerStalkEquiv` sends the product of `n` germs to the germ of the
product. -/
theorem exteriorPowerStalkEquiv_symm_ιMulti (n : ℕ) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (s : Fin n → M₁.val.obj (op U)) :
    (exteriorPowerStalkEquiv A' ι hA' n x).symm
        (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n
          fun i ↦ TopCat.Presheaf.germ M₁.val.presheaf U x hx (s i)) =
      TopCat.Presheaf.germ (A'.piece (n : ℤ)).val.presheaf U x hx
        (A'.toPresheafGradedAlgebra.homogeneousProd (op U) n
          fun i ↦ ι.val.app (op U) (s i)) :=
  ((exteriorPowerStalkEquiv A' ι hA' n x).symm_apply_eq).2
    (exteriorPowerStalkEquiv_germ_homogeneousProd A' ι hA' n x U hx s).symm

/-- On stalks, `extDesc` is the exterior power of `p` on a product of germs of sections over one
open set. -/
private theorem exteriorPowerStalkEquiv_extDesc_ιMulti_germ (n : ℕ) (x : ↥X)
    (U : Opens ↥X) (hx : x ∈ U) (s : Fin n → M₁.val.obj (op U)) :
    exteriorPowerStalkEquiv B' κ hB' n x
        (PresheafOfModules.stalkMapL x (valHom ((extDesc ι κ hA' hB' p).app (n : ℤ)))
          ((exteriorPowerStalkEquiv A' ι hA' n x).symm
            (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n
              fun i ↦ TopCat.Presheaf.germ M₁.val.presheaf U x hx (s i)))) =
      exteriorPower.map n (PresheafOfModules.stalkMapL x (valHom p))
        (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n
          fun i ↦ TopCat.Presheaf.germ M₁.val.presheaf U x hx (s i)) := by
  have step1 : PresheafOfModules.stalkMapL x (valHom ((extDesc ι κ hA' hB' p).app (n : ℤ)))
        ((exteriorPowerStalkEquiv A' ι hA' n x).symm
          (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n
            fun i ↦ TopCat.Presheaf.germ M₁.val.presheaf U x hx (s i))) =
      TopCat.Presheaf.germ (B'.piece (n : ℤ)).val.presheaf U x hx
        (B'.toPresheafGradedAlgebra.homogeneousProd (op U) n
          fun i ↦ κ.val.app (op U) (p.val.app (op U) (s i))) := by
    refine Eq.trans (congrArg (PresheafOfModules.stalkMapL x
        (valHom ((extDesc ι κ hA' hB' p).app (n : ℤ))))
      (exteriorPowerStalkEquiv_symm_ιMulti ι hA' n x U hx s)) ?_
    refine Eq.trans (PresheafOfModules.stalkMapL_germ x _ U hx _) ?_
    refine congrArg (TopCat.Presheaf.germ (B'.piece (n : ℤ)).val.presheaf U x hx) ?_
    refine Eq.trans (GradedAlgebra.UnitalHom.app_homogeneousProd
      (extDesc ι κ hA' hB' p) (op U) n fun i ↦ ι.val.app (op U) (s i)) ?_
    exact congrArg (B'.toPresheafGradedAlgebra.homogeneousProd (op U) n)
      (funext fun i ↦ extDesc_app_one ι κ hA' hB' p (op U) (s i))
  refine Eq.trans (congrArg (exteriorPowerStalkEquiv B' κ hB' n x) step1) ?_
  refine Eq.trans (exteriorPowerStalkEquiv_germ_homogeneousProd B' κ hB' n x U hx
    fun i ↦ p.val.app (op U) (s i)) (Eq.symm ?_)
  refine Eq.trans (exteriorPower.map_apply_ιMulti
    (PresheafOfModules.stalkMapL x (valHom p)) _) ?_
  exact congrArg (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n)
    (funext fun i ↦ PresheafOfModules.stalkMapL_germ x (valHom p) U hx (s i))

/-- On stalks, `extDesc` is the exterior power of `p` on a product of elements. -/
theorem exteriorPowerStalkEquiv_extDesc_ιMulti (n : ℕ) (x : ↥X)
    (m : Fin n → ↑(TopCat.Presheaf.stalk M₁.val.presheaf x)) :
    exteriorPowerStalkEquiv B' κ hB' n x
        (PresheafOfModules.stalkMapL x (valHom ((extDesc ι κ hA' hB' p).app (n : ℤ)))
          ((exteriorPowerStalkEquiv A' ι hA' n x).symm
            (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n m))) =
      exteriorPower.map n (PresheafOfModules.stalkMapL x (valHom p))
        (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n m) := by
  refine (SymPresentation.exists_common_germ M₁.val.presheaf x n m).elim fun U hU ↦
    hU.elim fun hx hU' ↦ hU'.elim fun s hs ↦ ?_
  have hm : m = fun i ↦ TopCat.Presheaf.germ M₁.val.presheaf U x hx (s i) := (funext hs).symm
  subst hm
  exact exteriorPowerStalkEquiv_extDesc_ιMulti_germ ι κ hA' hB' p n x U hx s

/-- If `e₂ ∘ f ∘ e₁⁻¹ = g`, then `e₂ (f t) = g (e₁ t)`. -/
private theorem equiv_comp_apply_eq {R M N P Q : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q] [Module R M] [Module R N] [Module R P]
    [Module R Q] (e₁ : M ≃ₗ[R] N) (e₂ : P ≃ₗ[R] Q) (f : M →ₗ[R] P) (g : N →ₗ[R] Q)
    (h : e₂.toLinearMap.comp (f.comp e₁.symm.toLinearMap) = g) (t : M) : e₂ (f t) = g (e₁ t) :=
  (congrArg (fun z ↦ e₂ (f z)) (e₁.symm_apply_apply t).symm).trans (DFunLike.congr_fun h _)

/-- The value of `e₂ ∘ f ∘ e₁⁻¹` at `e₁ m` is `e₂ (f m)`. -/
private theorem equiv_comp_symm_apply_of_eq {R M N P Q : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q] [Module R M] [Module R N] [Module R P]
    [Module R Q] (e₁ : M ≃ₗ[R] N) (e₂ : P ≃ₗ[R] Q) (f : M →ₗ[R] P) {m : M} {t : N} {y : Q}
    (hm : e₁ m = t) (h : e₂ (f m) = y) :
    e₂.toLinearMap.comp (f.comp e₁.symm.toLinearMap) t = y := by
  subst hm
  exact (congrArg (fun z ↦ e₂ (f z)) (e₁.symm_apply_apply m)).trans h

/-- Two linear maps out of `M ⊗ ⋀^k N` are equal if they agree on `m ⊗ (n₁ ∧ ⋯ ∧ n_k)`. -/
private theorem tensorProduct_exteriorPower_ext {R M N Q : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q] {k : ℕ}
    {F G : M ⊗[R] ⋀[R]^k N →ₗ[R] Q}
    (h : ∀ (m : M) (s : Fin k → N), F (m ⊗ₜ exteriorPower.ιMulti R k s) =
      G (m ⊗ₜ exteriorPower.ιMulti R k s)) :
    F = G :=
  TensorProduct.ext' fun m y ↦ DFunLike.congr_fun
    (ExteriorAlgebra.powExtₛₗ (f := F ∘ₗ TensorProduct.mk R M _ m)
      (g := G ∘ₗ TensorProduct.mk R M _ m) (h m)) y

/-- On stalks, `extDesc` is the exterior power of `p`. -/
theorem exteriorPowerStalkEquiv_extDesc (n : ℕ) (x : ↥X)
    (t : ↑(TopCat.Presheaf.stalk (A'.piece (n : ℤ)).val.presheaf x)) :
    exteriorPowerStalkEquiv B' κ hB' n x
        (PresheafOfModules.stalkMapL x (valHom ((extDesc ι κ hA' hB' p).app (n : ℤ))) t) =
      exteriorPower.map n (PresheafOfModules.stalkMapL x (valHom p))
        (exteriorPowerStalkEquiv A' ι hA' n x t) := by
  have key : (exteriorPowerStalkEquiv B' κ hB' n x).toLinearMap.comp
        ((PresheafOfModules.stalkMapL x (valHom ((extDesc ι κ hA' hB' p).app (n : ℤ)))).comp
          (exteriorPowerStalkEquiv A' ι hA' n x).symm.toLinearMap) =
      exteriorPower.map n (PresheafOfModules.stalkMapL x (valHom p)) :=
    ExteriorAlgebra.powExtₛₗ fun m ↦
      exteriorPowerStalkEquiv_extDesc_ιMulti ι κ hA' hB' p n x m
  exact equiv_comp_apply_eq _ _ _ _ key t

/-- The exterior powers of an epimorphism are epimorphisms. -/
@[stacks 01CJ "exterior algebra, surjectivity"]
theorem epi_extDesc_app [Epi p] (n : ℕ) : Epi ((extDesc ι κ hA' hB' p).app (n : ℤ)) := by
  refine (SymPresentation.epi_iff_surjective_stalkMapL
    ((extDesc ι κ hA' hB' p).app (n : ℤ))).2 fun x w ↦ ?_
  have hp : Function.Surjective (PresheafOfModules.stalkMapL x (valHom p)) :=
    (SymPresentation.epi_iff_surjective_stalkMapL p).1 inferInstance x
  obtain ⟨v, hv⟩ := exteriorPower.map_surjective (n := n) hp
    (exteriorPowerStalkEquiv B' κ hB' n x w)
  refine ⟨(exteriorPowerStalkEquiv A' ι hA' n x).symm v,
    (exteriorPowerStalkEquiv B' κ hB' n x).injective ?_⟩
  refine Eq.trans (exteriorPowerStalkEquiv_extDesc ι κ hA' hB' p n x _) ?_
  exact Eq.trans (congrArg (exteriorPower.map n (PresheafOfModules.stalkMapL x (valHom p)))
    ((exteriorPowerStalkEquiv A' ι hA' n x).apply_symm_apply v)) hv

/-! ### Stacks 00DO transported across the stalk -/

variable (q : M₂ ⟶ M₁)

/-- The sequence `M₂ ⊗ ⋀^k M₁ → ⋀^{k+1} M₁ → ⋀^{k+1} M` is exact for stalks. -/
theorem range_beta_eq_ker_extMap [Epi p] (k : ℕ) (x : ↥X)
    (hq : LinearMap.range (PresheafOfModules.stalkMapL x (valHom q)) =
      LinearMap.ker (PresheafOfModules.stalkMapL x (valHom p))) :
    LinearMap.range (ExtPow.beta k (PresheafOfModules.stalkMapL x (valHom q))) =
      LinearMap.ker (exteriorPower.map (k + 1)
        (PresheafOfModules.stalkMapL x (valHom p))) :=
  (exterior_power_presentation (PresheafOfModules.stalkMapL x (valHom q))
    (PresheafOfModules.stalkMapL x (valHom p))
    ((SymPresentation.epi_iff_surjective_stalkMapL p).1 inferInstance x) hq k).2

/-- The kernel of `⋀^{k+1} M₁ → ⋀^{k+1} M` on stalks. -/
theorem stalkMapL_extDesc_eq_zero_iff [Epi p] (k : ℕ) (x : ↥X)
    (hq : LinearMap.range (PresheafOfModules.stalkMapL x (valHom q)) =
      LinearMap.ker (PresheafOfModules.stalkMapL x (valHom p)))
    (t : ↑(TopCat.Presheaf.stalk (A'.piece ((k + 1 : ℕ) : ℤ)).val.presheaf x)) :
    PresheafOfModules.stalkMapL x
          (valHom ((extDesc ι κ hA' hB' p).app ((k + 1 : ℕ) : ℤ))) t = 0 ↔
      exteriorPowerStalkEquiv A' ι hA' (k + 1) x t ∈
        LinearMap.range (ExtPow.beta k (PresheafOfModules.stalkMapL x (valHom q))) := by
  have hker := range_beta_eq_ker_extMap p q k x hq
  have hcomp := exteriorPowerStalkEquiv_extDesc ι κ hA' hB' p (k + 1) x t
  have hmem_iff := SetLike.ext_iff.mp hker (exteriorPowerStalkEquiv A' ι hA' (k + 1) x t)
  refine ⟨fun h0 ↦ hmem_iff.mpr (LinearMap.mem_ker.2 (hcomp.symm.trans
    ((congrArg (exteriorPowerStalkEquiv B' κ hB' (k + 1) x) h0).trans (map_zero _)))),
    fun hmem ↦ ?_⟩
  exact (exteriorPowerStalkEquiv B' κ hB' (k + 1) x).injective
    (hcomp.trans ((LinearMap.mem_ker.1 (hmem_iff.mp hmem)).trans (map_zero _).symm))

/-! ### The presentation of an exterior power, in degree `k + 1` -/

variable (hqp : q ≫ p = 0)

/-- The complex `M₂ ⊗ ⋀^k M₁ ⟶ ⋀^{k+1} M₁ ⟶ ⋀^{k+1} M`. -/
noncomputable abbrev extComplex (k : ℕ) :
    ShortComplex (SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)) :=
  GradedAlgebra.exteriorPresentationShortComplex
    (Osharp := Osharp) (M₂ := M₂) (M₁ := M₁) (M := M) (A := A') (B := B') (ι := ι) (κ := κ)
    hA' hB'.1 q p hqp (k : ℤ) ((k + 1 : ℕ) : ℤ) (by lia)

/-- The isomorphism `(M₂ ⊗ ⋀^k M₁)_x ≅ M₂ₓ ⊗ ⋀^k M₁ₓ`. -/
noncomputable def extTensorStalkEquiv (k : ℕ) (x : ↥X) :
    ↑(TopCat.Presheaf.stalk
        (PresheafOfModules.tensorSheafVal Osharp M₂ (A'.piece (k : ℤ))).presheaf x)
      ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
    ↑(TopCat.Presheaf.stalk M₂.val.presheaf x) ⊗[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^k
        ↑(TopCat.Presheaf.stalk M₁.val.presheaf x) :=
  (PresheafOfModules.tensorSheafStalkEquiv Osharp M₂ (A'.piece (k : ℤ)) x).trans
    (TensorProduct.congr (LinearEquiv.refl _ _) (exteriorPowerStalkEquiv A' ι hA' k x))

/-- The isomorphism `extTensorStalkEquiv` on the germ of `m ⊗ (s₀ ∧ ⋯ ∧ sₖ₋₁)`. -/
theorem extTensorStalkEquiv_germ (k : ℕ) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (m : M₂.val.obj (op U)) (s : Fin k → M₁.val.obj (op U)) :
    extTensorStalkEquiv ι hA' k x
        (PresheafOfModules.tensorSheafGerm Osharp M₂ (A'.piece (k : ℤ)) x U hx m
          (A'.toPresheafGradedAlgebra.homogeneousProd (op U) k
            fun i ↦ ι.val.app (op U) (s i))) =
      TopCat.Presheaf.germ M₂.val.presheaf U x hx m ⊗ₜ
        exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) k
          fun i ↦ TopCat.Presheaf.germ M₁.val.presheaf U x hx (s i) := by
  refine Eq.trans (congrArg
    (TensorProduct.congr (LinearEquiv.refl ↑(TopCat.Presheaf.stalk Osharp.obj x)
        ↑(TopCat.Presheaf.stalk M₂.val.presheaf x)) (exteriorPowerStalkEquiv A' ι hA' k x))
    (PresheafOfModules.tensorSheafStalkEquiv_tensorSheafGerm Osharp M₂ (A'.piece (k : ℤ)) x
      U hx m _)) ?_
  refine Eq.trans (TensorProduct.congr_tmul _ _ _ _) ?_
  exact congrArg (fun y ↦ TopCat.Presheaf.germ M₂.val.presheaf U x hx m ⊗ₜ y)
    (exteriorPowerStalkEquiv_germ_homogeneousProd A' ι hA' k x U hx s)

/-! ### The first map of the complex, on the germ of a pure tensor -/

/-- The first map of `extComplex` on a germ. -/
theorem stalkMapL_extComplex_f_germ (k : ℕ) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (m : M₂.val.obj (op U)) (s : Fin k → M₁.val.obj (op U))
    (s' : Fin (k + 1) → M₁.val.obj (op U)) (hs0 : s' 0 = q.val.app (op U) m)
    (hs : ∀ i : Fin k, s' i.succ = s i) :
    PresheafOfModules.stalkMapL x (valHom (extComplex ι κ hA' hB' p q hqp k).f)
        (PresheafOfModules.tensorSheafGerm Osharp M₂ (A'.piece (k : ℤ)) x U hx m
          (A'.toPresheafGradedAlgebra.homogeneousProd (op U) k
            fun i ↦ ι.val.app (op U) (s i))) =
      TopCat.Presheaf.germ (A'.piece ((k + 1 : ℕ) : ℤ)).val.presheaf U x hx
        (A'.toPresheafGradedAlgebra.homogeneousProd (op U) (k + 1)
          fun i ↦ ι.val.app (op U) (s' i)) := by
  have hk : (1 : ℤ) + (k : ℤ) = ((k + 1 : ℕ) : ℤ) := by lia
  refine Eq.trans (congrArg
    (PresheafOfModules.stalkMapL x (valHom (extComplex ι κ hA' hB' p q hqp k).f))
    (PresheafOfModules.tensorSheafGerm_eq Osharp M₂ (A'.piece (k : ℤ)) x U hx m _)) ?_
  refine Eq.trans (PresheafOfModules.stalkMapL_germ x _ U hx _) ?_
  refine congrArg (TopCat.Presheaf.germ (A'.piece ((k + 1 : ℕ) : ℤ)).val.presheaf U x hx) ?_
  refine Eq.trans (GradedAlgebra.presentationShortComplex_f_unit hA'.isUniversal q p
    (GradedAlgebra.squareZero_comp p hB'.1) hqp (k : ℤ) ((k + 1 : ℕ) : ℤ) hk (op U) m _) ?_
  refine Eq.trans (SymPresentation.eqToHom_val_app A'.piece hk (op U) _) ?_
  refine Eq.symm (Eq.trans (A'.toPresheafGradedAlgebra.homogeneousProd_succ (op U) k hk
    (fun i ↦ ι.val.app (op U) (s' i))) ?_)
  exact congrArg₂
    (fun z y ↦ DCAG.degCast
      (F := fun l : ℤ ↦ ((A'.piece l).val.obj (op U) : Type u)) hk
      ((A'.mul 1 (k : ℤ)).app (op U) z y))
    (congrArg (ι.val.app (op U)) hs0)
    (congrArg (A'.toPresheafGradedAlgebra.homogeneousProd (op U) k)
      (funext fun i ↦ congrArg (ι.val.app (op U)) (hs i)))

/-- On stalks, the first map of `extComplex` sends `m ⊗ (s₀ ∧ ⋯ ∧ sₖ₋₁)` to `q(m) ∧ s₀ ∧ ⋯ ∧ sₖ₋₁`.
-/
theorem exteriorPowerStalkEquiv_extComplex_f_germ (k : ℕ) (x : ↥X) (U : Opens ↥X) (hx : x ∈ U)
    (m : M₂.val.obj (op U)) (s : Fin k → M₁.val.obj (op U))
    (s' : Fin (k + 1) → M₁.val.obj (op U)) (hs0 : s' 0 = q.val.app (op U) m)
    (hs : ∀ i : Fin k, s' i.succ = s i) :
    (exteriorPowerStalkEquiv A' ι hA' (k + 1) x
          (PresheafOfModules.stalkMapL x (valHom (extComplex ι κ hA' hB' p q hqp k).f)
            (PresheafOfModules.tensorSheafGerm Osharp M₂ (A'.piece (k : ℤ)) x U hx m
              (A'.toPresheafGradedAlgebra.homogeneousProd (op U) k
                fun i ↦ ι.val.app (op U) (s i)))) :
        ExteriorAlgebra ↑(TopCat.Presheaf.stalk Osharp.obj x)
          ↑(TopCat.Presheaf.stalk M₁.val.presheaf x)) =
      ExteriorAlgebra.ι (M := ↑(TopCat.Presheaf.stalk M₁.val.presheaf x))
            ↑(TopCat.Presheaf.stalk Osharp.obj x)
            (PresheafOfModules.stalkMapL x (valHom q)
              (TopCat.Presheaf.germ M₂.val.presheaf U x hx m)) *
        ExteriorAlgebra.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) k
          fun i ↦ TopCat.Presheaf.germ M₁.val.presheaf U x hx (s i) := by
  refine Eq.trans (congrArg (fun t ↦ ((exteriorPowerStalkEquiv A' ι hA' (k + 1) x t :
      ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^(k + 1)
        ↑(TopCat.Presheaf.stalk M₁.val.presheaf x)) :
      ExteriorAlgebra ↑(TopCat.Presheaf.stalk Osharp.obj x)
        ↑(TopCat.Presheaf.stalk M₁.val.presheaf x)))
    (stalkMapL_extComplex_f_germ ι κ hA' hB' p q hqp k x U hx m s s' hs0 hs)) ?_
  refine Eq.trans (congrArg Subtype.val
    (exteriorPowerStalkEquiv_germ_homogeneousProd A' ι hA' (k + 1) x U hx s')) ?_
  refine Eq.trans (exteriorPower.ιMulti_apply_coe
    ↑(TopCat.Presheaf.stalk Osharp.obj x) (k + 1) _) ?_
  refine Eq.trans (ExteriorAlgebra.ιMulti_succ_head k
    fun i ↦ TopCat.Presheaf.germ M₁.val.presheaf U x hx (s' i)) ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · exact congrArg _ ((congrArg (TopCat.Presheaf.germ M₁.val.presheaf U x hx) hs0).trans
      (PresheafOfModules.stalkMapL_germ x (valHom q) U hx m).symm)
  · exact congrArg (ExteriorAlgebra.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) k)
      (funext fun i ↦ congrArg (TopCat.Presheaf.germ M₁.val.presheaf U x hx) (hs i))

/-! ### The first map of the complex on every stalk element -/

/-- On stalks, the first map of `extComplex` is `ExtPow.beta`, as linear maps. -/
theorem exteriorPowerStalkEquiv_extComplex_f_comp (k : ℕ) (x : ↥X) :
    (exteriorPowerStalkEquiv A' ι hA' (k + 1) x).toLinearMap.comp
        ((PresheafOfModules.stalkMapL x
            (valHom (extComplex ι κ hA' hB' p q hqp k).f)).comp
          (extTensorStalkEquiv ι hA' k x).symm.toLinearMap) =
      ExtPow.beta k (PresheafOfModules.stalkMapL x (valHom q)) := by
  refine tensorProduct_exteriorPower_ext fun mbar sbar ↦ ?_
  refine (SymPresentation.exists_common_germ₂ M₂.val.presheaf M₁.val.presheaf x k
    mbar sbar).elim fun U hU ↦ hU.elim fun hx hU' ↦ hU'.elim fun mm hU'' ↦
      hU''.elim fun ss hss ↦ ?_
  have hm : mbar = TopCat.Presheaf.germ M₂.val.presheaf U x hx mm := hss.1.symm
  have hs : sbar = fun i ↦ TopCat.Presheaf.germ M₁.val.presheaf U x hx (ss i) :=
    (funext hss.2).symm
  subst hm
  subst hs
  refine equiv_comp_symm_apply_of_eq _ _ _ (extTensorStalkEquiv_germ ι hA' k x U hx mm ss)
    (Subtype.ext ((exteriorPowerStalkEquiv_extComplex_f_germ ι κ hA' hB' p q hqp k x U hx
      mm ss (Fin.cons (q.val.app (op U) mm) ss) (Fin.cons_zero _ _)
      fun i ↦ Fin.cons_succ _ _ i).trans ?_))
  exact (ExtPow.beta_tmul k (PresheafOfModules.stalkMapL x (valHom q))
    (TopCat.Presheaf.germ M₂.val.presheaf U x hx mm)
    (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) k
      fun i ↦ TopCat.Presheaf.germ M₁.val.presheaf U x hx (ss i))).symm

/-- On stalks, the first map of `extComplex` is `ExtPow.beta`. -/
theorem exteriorPowerStalkEquiv_extComplex_f (k : ℕ) (x : ↥X)
    (z : ↑(TopCat.Presheaf.stalk
      (PresheafOfModules.tensorSheafVal Osharp M₂ (A'.piece (k : ℤ))).presheaf x)) :
    exteriorPowerStalkEquiv A' ι hA' (k + 1) x
        (PresheafOfModules.stalkMapL x (valHom (extComplex ι κ hA' hB' p q hqp k).f) z) =
      ExtPow.beta k (PresheafOfModules.stalkMapL x (valHom q))
        (extTensorStalkEquiv ι hA' k x z) :=
  equiv_comp_apply_eq _ _ _ _ (exteriorPowerStalkEquiv_extComplex_f_comp ι κ hA' hB' p q hqp k x) z

/-! ### Exactness -/

/-- Let `M₂ ⟶ M₁ ⟶ M ⟶ 0` be exact.  Then `M₂ ⊗ ⋀^k M₁ ⟶ ⋀^{k+1} M₁ ⟶ ⋀^{k+1} M ⟶ 0` is exact. -/
@[stacks 01CJ "exterior algebra"]
theorem exteriorPresentation_exact (hS : (ShortComplex.mk q p hqp).Exact) [Epi p] (k : ℕ) :
    (extComplex ι κ hA' hB' p q hqp k).Exact ∧
      Epi (extComplex ι κ hA' hB' p q hqp k).g := by
  refine ⟨?_, epi_extDesc_app ι κ hA' hB' p (k + 1)⟩
  refine (AlgebraicGeometry.SheafOfModules.exact_iff_stalkFunctor_map_exact _).2 fun x ↦ ?_
  refine (ShortComplex.moduleCat_exact_iff _).2 fun t ht ↦ ?_
  refine ((stalkMapL_extDesc_eq_zero_iff ι κ hA' hB' p q k x
    (SymPresentation.range_stalkMapL_eq_ker_stalkMapL q p hqp hS x) t).1 ht).elim
    fun w hw ↦ ?_
  refine ⟨(extTensorStalkEquiv ι hA' k x).symm w,
    (exteriorPowerStalkEquiv A' ι hA' (k + 1) x).injective ?_⟩
  refine Eq.trans (exteriorPowerStalkEquiv_extComplex_f ι κ hA' hB' p q hqp k x _) ?_
  exact Eq.trans (congrArg (ExtPow.beta k (PresheafOfModules.stalkMapL x (valHom q)))
    ((extTensorStalkEquiv ι hA' k x).apply_symm_apply w)) hw

end SheafOfModules.ExtPresentation

end
