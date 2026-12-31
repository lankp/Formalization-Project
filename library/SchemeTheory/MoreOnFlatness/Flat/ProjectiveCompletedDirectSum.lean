/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ProjectiveCompletedDirectSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Flat
public import Preliminaries.CommutativeAlgebra.MittagLeffler.ShortExact
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion

/-!
# The completion of a free module over a complete Noetherian ring

Let $R$ be a Noetherian ring complete with respect to an ideal $I$. The $I$-adic completion of a
free $R$-module is a flat Mittag-Leffler module.

## Main results

* `AdicCompletion.isMittagLeffler_finsupp`: the $I$-adic completion of `A →₀ R` is Mittag-Leffler

## References

* [Stacks Project, Tag 05DJ](https://stacks.math.columbia.edu/tag/05DJ)
-/

@[expose] public section

open scoped TensorProduct

universe uR uA uP uN w

add_to_stacks 05DJ "flatness" AdicCompletion.flat_directSum

namespace AdicCompletion

/-- Over a Noetherian ring `R`, the module `A → R` is flat for every set `A`
([Stacks, Tag 05D0]). -/
private theorem flat_pi_of_isNoetherianRing (R : Type uR) [CommRing R] [IsNoetherianRing R]
    (A : Type uA) : Module.Flat R (A → R) := by
  classical
  let R' := ULift.{max uR uA} R
  let e : R' ≃+* R := ULift.ringEquiv
  have : IsNoetherianRing R' :=
    isNoetherianRing_of_surjective R R' e.symm.toRingHom e.symm.surjective
  have hchase : IsCoherentRing R' ↔ ∀ B : Type (max uR uA), Module.Flat R' (B → R') :=
    (IsCoherentRing.tfae_flat_pi R').out 1 3
  have hflat : Module.Flat R' (Shrink.{max uR uA} A → R') :=
    hchase.mp (isCoherentRing_of_isNoetherianRing R') _
  let eR : R' ≃ₗ[R'] R :=
    { toFun := ULift.down, invFun := ULift.up, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eA : (Shrink.{max uR uA} A → R') ≃ₗ[R'] (A → R) :=
    (LinearEquiv.piCongrRight fun _ => eR).trans
      (LinearEquiv.funCongrLeft R' R (equivShrink A))
  exact Module.Flat.ulift_left_iff.mp (Module.Flat.of_linearEquiv (R := R') eA.symm)

/-- For `x` in `F ⊗[R] (A → R)`, the span of the coordinates of `x` is the smallest submodule `N` of
`F` such that `x` comes from `N ⊗[R] (A → R)`. -/
private theorem isLeast_span_range_piScalarRightHom {R : Type uR} [CommRing R]
    [IsNoetherianRing R] [Small.{max uR uA} R] (A : Type (max uR uA))
    (F : Type (max uR uA)) [AddCommGroup F] [Module R F] [Module.Finite R F]
    (x : F ⊗[R] (A → R)) :
    IsLeast {N : Submodule R F | x ∈ LinearMap.range (N.subtype.rTensor (A → R))}
      (Submodule.span R (Set.range (TensorProduct.piScalarRightHom R R F A x))) := by
  have hbij : ∀ (G : Type (max uR uA)) [AddCommGroup G] [Module R G] [Module.Finite R G],
      Function.Bijective (TensorProduct.piScalarRightHom R R G A) := fun G _ _ _ => by
    have hfp : Module.FinitePresentation R G := Module.finitePresentation_of_finite R G
    have h : Module.FinitePresentation R G ↔
        ∀ B : Type (max uR uA), Function.Bijective (TensorProduct.piScalarRightHom R R G B) :=
      (Module.FinitePresentation.tfae_piRightHom_bijective R G).out 1 4
    exact h.mp hfp A
  set F' := Submodule.span R (Set.range (TensorProduct.piScalarRightHom R R F A x)) with hF'
  have hmem : ∀ a, TensorProduct.piScalarRightHom R R F A x a ∈ F' :=
    fun a => Submodule.subset_span ⟨a, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy⟩ := (hbij F').surjective fun a => (⟨_, hmem a⟩ : F')
    refine ⟨y, (hbij F).injective (funext fun a => ?_)⟩
    exact (TensorProduct.piScalarRightHom_rTensor_apply ..).trans
      (congrArg (fun z ↦ (z a : F)) hy)
  · rintro N ⟨y, hy⟩
    rw [hF', Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [← hy, TensorProduct.piScalarRightHom_rTensor_apply]
    exact (TensorProduct.piScalarRightHom R R (↥N) A y a).2

/-- Over a Noetherian ring `R`, the module `A → R` is Mittag-Leffler for every set `A` [Stacks
05D0]. -/
private theorem isMittagLeffler_pi_of_isNoetherianRing {R : Type uR} [CommRing R]
    [IsNoetherianRing R] [Small.{max uR uA} R] (A : Type (max uR uA)) :
    IsMittagLeffler.{uR, max uR uA, max uR uA, max uR uA, max uR uA} R (A → R) := by
  have : Module.Flat R (A → R) := flat_pi_of_isNoetherianRing R A
  rw [isMittagLeffler_def_iff]
  exact (Module.mittagLeffler_iff_exists_isLeast_mem_range_rTensor_subtype R (A → R)).2
    fun F _ _ _ _ x => ⟨_, isLeast_span_range_piScalarRightHom A F x⟩

/-- A linear equivalence `M ≃ N` maps `I M` onto `I N`. -/
private theorem map_smul_top_of_linearEquiv {R : Type uR} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (I : Ideal R) :
    (I • (⊤ : Submodule R M)).map e.toLinearMap = I • (⊤ : Submodule R N) := by
  rw [Submodule.map_smul'', Submodule.map_top, e.range]

/-- The injectivity of a map of quotients is preserved by linear equivalences of the source and the
target. -/
private theorem injective_mapQ_congr {R : Type uR} [CommRing R] {M N M' N' : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {p : Submodule R M} {q : Submodule R N} {p' : Submodule R M'}
    {q' : Submodule R N'} (f : M →ₗ[R] N) (eM : M' ≃ₗ[R] M) (eN : N ≃ₗ[R] N')
    (hp : p'.map eM.toLinearMap = p) (hq : q.map eN.toLinearMap = q') (h₀ : p ≤ q.comap f)
    (hf : Function.Injective (p.mapQ q f h₀)) :
    Function.Injective (p'.mapQ q' (eN.toLinearMap ∘ₗ f ∘ₗ eM.toLinearMap)
      (fun x hx => by
        have hxp : eM x ∈ p := hp ▸ ⟨x, hx, rfl⟩
        exact hq ▸ ⟨f (eM x), h₀ hxp, rfl⟩)) := by
  refine (DCAG.UniversalInjectivity.FGIdealTest.injective_mapQ_iff _ _).2 fun x hx => ?_
  have hx' : f (eM x) ∈ q := by
    obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp (show eN (f (eM x)) ∈ q.map eN.toLinearMap by
      simpa [hq] using hx)
    exact eN.injective heq ▸ hy
  obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp
    (hp ▸ (DCAG.UniversalInjectivity.FGIdealTest.injective_mapQ_iff f h₀).mp hf hx' :
    eM x ∈ p'.map eM.toLinearMap)
  exact eM.injective heq ▸ hy

/-- An inclusion of the kernels of two linear maps is preserved by additive equivalences compatible
with the maps. -/
private theorem ker_le_ker_of_comm {R X Y Z X' Y' Z' : Type*} [Semiring R] [AddCommMonoid X]
    [Module R X] [AddCommMonoid Y] [Module R Y] [AddCommMonoid Z] [Module R Z] [AddCommMonoid X']
    [Module R X'] [AddCommMonoid Y'] [Module R Y'] [AddCommMonoid Z'] [Module R Z']
    {f : X →ₗ[R] Y} {g : X →ₗ[R] Z} {f' : X' →ₗ[R] Y'} {g' : X' →ₗ[R] Z'} (eX : X ≃+ X')
    (eY : Y ≃+ Y') (eZ : Z ≃+ Z') (hf : ∀ x, f' (eX x) = eY (f x))
    (hg : ∀ x, g' (eX x) = eZ (g x)) (h : LinearMap.ker f ≤ LinearMap.ker g) :
    LinearMap.ker f' ≤ LinearMap.ker g' := by
  intro x hx
  obtain ⟨y, rfl⟩ := eX.surjective x
  simp only [LinearMap.mem_ker, hf, hg, AddEquivClass.map_eq_zero_iff] at hx ⊢
  exact h hx

/-- If `v ∘ eA = eB ∘ u`, then `(v ⊗ id) ∘ (eA ⊗ eT) = (eB ⊗ eT) ∘ (u ⊗ id)`. -/
private theorem map_id_rTensor_lTensor_comm {R : Type uR} [CommRing R] {A A' B B' T T' : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [AddCommGroup B] [Module R B]
    [AddCommGroup B'] [Module R B'] [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
    (eA : A' ≃ₗ[R] A) (eB : B' ≃ₗ[R] B) (eT : T' ≃ₗ[R] T) (u : A' →ₗ[R] B') (v : A →ₗ[R] B)
    (h : ∀ x, v (eA x) = eB (u x)) (x : A' ⊗[R] T') :
    TensorProduct.map v (LinearMap.id : T →ₗ[R] T)
        (((LinearEquiv.rTensor T' eA).trans (LinearEquiv.lTensor A eT)) x) =
      ((LinearEquiv.rTensor T' eB).trans (LinearEquiv.lTensor B eT))
        (TensorProduct.map u (LinearMap.id : T' →ₗ[R] T') x) := by
  refine TensorProduct.inductionOn x (fun p t => by simp [h]) ?_
  intro x y hx hy
  simp only [map_add, hx, hy]

/-- If a module lifted to a larger universe is Mittag-Leffler, then so is the module. -/
private theorem isMittagLeffler_of_ulift {R : Type uR} [CommRing R] [Small.{max uR uP} R]
    {M : Type w}
    [AddCommGroup M] [Module R M]
    (h : IsMittagLeffler.{uR, max w uP uN, max w uP uN, max w uP uN, max w uP uN} R
      (ULift.{max w uP uN} M)) :
    IsMittagLeffler.{uR, uP, w, max uR uP, uN} R M := by
  let eM : ULift.{max w uP uN} M ≃ₗ[R] M := ULift.moduleEquiv
  intro P _ _ hP g
  let P' : Type (max w uP uN) := ULift.{max w uP uN} P
  let eP : P' ≃ₗ[R] P := ULift.moduleEquiv
  have : Module.FinitePresentation R P' := (LinearEquiv.finitePresentation_iff eP).mpr hP
  obtain ⟨Q, hQadd, hQmod, hQfp, k, hdom⟩ := h P' (eM.symm.toLinearMap ∘ₗ g ∘ₗ eP.toLinearMap)
  have : Module.FinitePresentation R Q := hQfp
  have : Small.{max uR uP} Q := Module.Finite.small R Q
  let eQ : Shrink.{max uR uP} Q ≃ₗ[R] Q := Shrink.linearEquiv R Q
  have : Module.FinitePresentation R (Shrink.{max uR uP} Q) :=
    (LinearEquiv.finitePresentation_iff eQ).mpr hQfp
  refine ⟨Shrink.{max uR uP} Q, inferInstance, inferInstance, inferInstance,
    eQ.symm.toLinearMap ∘ₗ k ∘ₗ eP.symm.toLinearMap, fun T _ _ ↦ ?_⟩
  let T' : Type (max w uP uN) := ULift.{max w uP uN} T
  let eT : T' ≃ₗ[R] T := ULift.moduleEquiv
  let dX : (P' ⊗[R] T') ≃ₗ[R] (P ⊗[R] T) :=
    (LinearEquiv.rTensor T' eP).trans (LinearEquiv.lTensor P eT)
  let dY : (ULift.{max w uP uN} M ⊗[R] T') ≃ₗ[R] (M ⊗[R] T) :=
    (LinearEquiv.rTensor T' eM).trans (LinearEquiv.lTensor M eT)
  let dZ : (Q ⊗[R] T') ≃ₗ[R] (Shrink.{max uR uP} Q ⊗[R] T) :=
    (LinearEquiv.rTensor T' eQ.symm).trans (LinearEquiv.lTensor (Shrink.{max uR uP} Q) eT)
  have hf := map_id_rTensor_lTensor_comm eP eM eT (eM.symm.toLinearMap ∘ₗ g ∘ₗ eP.toLinearMap) g
    fun x => by simp
  have hg := map_id_rTensor_lTensor_comm eP eQ.symm eT k
    (eQ.symm.toLinearMap ∘ₗ k ∘ₗ eP.symm.toLinearMap) fun x => by simp
  exact le_antisymm
    (ker_le_ker_of_comm dX.toAddEquiv dY.toAddEquiv dZ.toAddEquiv hf hg (hdom T').le)
    (ker_le_ker_of_comm dX.toAddEquiv dZ.toAddEquiv dY.toAddEquiv hg hf (hdom T').ge)

/-- For a Noetherian ring `R` complete with respect to `I`, there is a universally injective map
from the `I`-adic completion of `A →₀ R` to `A → R`, also after both are lifted to a larger
universe. -/
private theorem exists_universallyInjective_ulift_adicCompletion_finsupp {R : Type uR} [CommRing R]
    (I : Ideal R) [IsNoetherianRing R] [IsAdicComplete I R] (A : Type uA) :
    ∃ f : ULift.{w} (AdicCompletion I (A →₀ R)) →ₗ[R] (ULift.{w} A → R),
      UniversallyInjective f := by
  classical
  let eN : (A → R) ≃ₗ[R] (ULift.{w} A → R) := LinearEquiv.funCongrLeft R R Equiv.ulift
  let eC : AdicCompletion I (A →₀ R) ≃ₗ[R] AdicCompletion I (DirectSum A fun _ : A ↦ R) :=
    (AdicCompletion.congr I (finsuppLEquivDirectSum R R A)).restrictScalars R
  let f₀ : AdicCompletion I (A →₀ R) →ₗ[R] (A → R) := directSumToPi R I A ∘ₗ eC.toLinearMap
  let eM : ULift.{w} (AdicCompletion I (A →₀ R)) ≃ₗ[R] AdicCompletion I (A →₀ R) :=
    ULift.moduleEquiv
  have hUI : UniversallyInjective f₀ := fun T _ _ ↦ by
    rw [LinearMap.rTensor_comp]
    exact (universallyInjective_directSumToPi R I A T).comp (eC.rTensor T).injective
  have : Module.Flat R (A → R) := flat_pi_of_isNoetherianRing R A
  have : Module.Flat R (ULift.{w} A → R) := flat_pi_of_isNoetherianRing R _
  refine ⟨eN.toLinearMap ∘ₗ f₀ ∘ₗ eM.toLinearMap,
    (Module.Flat.rTensor_injective_iff_injective_mapQ_smul_top _).mpr fun J hJ ↦ ?_⟩
  exact injective_mapQ_congr f₀ eM eN (map_smul_top_of_linearEquiv eM J)
    (map_smul_top_of_linearEquiv eN J) (Submodule.smul_top_le_comap_smul_top J f₀)
    ((Module.Flat.rTensor_injective_iff_injective_mapQ_smul_top f₀).mp hUI hJ)

/-- If `R` is Noetherian and complete with respect to `I`, then the `I`-adic completion of the free
module `A →₀ R` is a Mittag-Leffler module. -/
@[stacks 05DJ "the Mittag-Leffler property"]
theorem isMittagLeffler_finsupp {R : Type uR} [CommRing R] (I : Ideal R) [IsNoetherianRing R]
    [IsAdicComplete I R] (A : Type uA) :
    IsMittagLeffler.{uR, uP, max uR uA, max uR uP, uN} R (AdicCompletion I (A →₀ R)) := by
  obtain ⟨f, hf⟩ :=
    exists_universallyInjective_ulift_adicCompletion_finsupp.{uR, uA, max uR uA uP uN} I A
  refine isMittagLeffler_of_ulift ((isMittagLeffler_def_iff _ _).mpr ?_)
  exact (Function.Exact.mittagLeffler_M₁_and_mittagLeffler_M₂_of_forall_rTensor_injective
    (LinearMap.exact_map_mkQ_range f) (Submodule.mkQ_surjective _) hf).1
    ((isMittagLeffler_def_iff R _).mp (isMittagLeffler_pi_of_isNoetherianRing _))

end AdicCompletion

end
