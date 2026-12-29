/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Properness.PreservesPerfect
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Transport
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.IsoTransport
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Locality

/-!
# Iterated base change of an integral transform

Used in GL26 §12 (`sec:loci`), over algebraic spaces: "pseudofunctoriality of derived pullback
identifies the resulting fibre kernel with the corresponding fibre of `E`" (proofs of Lemma 12.2,
`lem:independence_for_rep_with_ff_or_eq`, Corollary 12.4, `cor:deform`, and Theorem 12.9,
`thm:fm_locus_weak_approx`).

In Setup 2.20 (`f_i : Y_i ⟶ S'`, `t : T ⟶ S'`) let `s : U ⟶ T`.  Base changing first along `t`
and then along `s` gives the cube over `U` of `Y_i ×_{S'} T ⟶ T` and the kernel
`L(s')^*L(t')^*K`; base changing along `s ≫ t` gives the cube over `U` of `Y_i ⟶ S'` and the
kernel `L((s ≫ t)')^*K`.

## Main definitions

* `cubeIso`, `cubeMap_comp`, `baseChangeKernelCompIso`: the two cubes are identified by
  `(Y_i ×_{S'} T) ×_T U ≅ Y_i ×_{S'} U` (Mathlib's `pullbackLeftPullbackSndIso`) and the induced
  isomorphism `ψ` of the top vertices, and `L(s')^*L(t')^*K ≅ Lψ^*L((s ≫ t)')^*K`.
* `baseChangeKernelSymmIso`, `fibreTransformSymmIso`: base change commutes with the symmetry
  `Y₂ ×_{S'} Y₁ ≅ Y₁ ×_{S'} Y₂`, on kernels and on integral transforms.

## Main results

* `fFOrEquivOn_fibreTransform_comp_iff`: `Φ_{L(s')^*L(t')^*K}` restricts to a fully faithful
  functor (resp. an equivalence) on a family of subcategories stable under isomorphisms and under
  pullback along isomorphisms iff `Φ_{L((s ≫ t)')^*K}` does;
  `fFOrEquivOn_dqc_fibreTransform_comp_iff`, `fFOrEquivOn_dbCoh_fibreTransform_comp_iff`: for
  `D_qc` and for `D^b_coh`.
* `isRelativelyPerfect_pull_of_isoSquare`: relative perfectness is invariant under isomorphisms
  of morphisms; `isRelPerfOverFst_baseChangeKernel_comp_iff`,
  `isRelPerfOverSnd_baseChangeKernel_comp_iff`: `L(s')^*L(t')^*K` is relatively perfect over a
  factor of the iterated cube iff `L((s ≫ t)')^*K` is so over the corresponding factor of the cube
  of the composite.

## References

* [GL26] Proposition 4.6.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F4, 08H4, 0D6D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Openness

open DCAG.AlgebraicSpace

open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
  DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ T U : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S') (s : U ⟶ T)

/-- The top vertices of the iterated cube and of the cube of the composite are isomorphic:
`((Y₁ ×_{S'} T) ×_T U) ×_U ((Y₂ ×_{S'} T) ×_T U) ≅ (Y₁ ×_{S'} U) ×_U (Y₂ ×_{S'} U)`. -/
def cubeIso :
    pullback (pullback.snd (pullback.snd f₁ t) s) (pullback.snd (pullback.snd f₂ t) s) ≅
      pullback (pullback.snd f₁ (s ≫ t)) (pullback.snd f₂ (s ≫ t)) :=
  asIso (pullback.map _ _ _ _ (pullbackLeftPullbackSndIso f₁ t s).hom
    (pullbackLeftPullbackSndIso f₂ t s).hom (𝟙 U) (by simp) (by simp))

/-- The isomorphism `((Y₁ ×_{S'} T) ×_T U) ×_U ((Y₂ ×_{S'} T) ×_T U) ≅ (Y₁ ×_{S'} U) ×_U (Y₂ ×_{S'}
U)` of the top vertices of the two cubes is compatible with the first projections and
`(Y₁ ×_{S'} T) ×_T U ≅ Y₁ ×_{S'} U`. -/
@[reassoc (attr := simp)]
theorem cubeIso_hom_fst :
    (cubeIso f₁ f₂ t s).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (pullbackLeftPullbackSndIso f₁ t s).hom := by
  simp [cubeIso]

/-- The isomorphism of the top vertices of the two cubes is compatible with the second projections
and `(Y₂ ×_{S'} T) ×_T U ≅ Y₂ ×_{S'} U`. -/
@[reassoc (attr := simp)]
theorem cubeIso_hom_snd :
    (cubeIso f₁ f₂ t s).hom ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (pullbackLeftPullbackSndIso f₂ t s).hom := by
  simp [cubeIso]

/-- The cube maps of an iterated base change compose to the cube map of the composite. -/
theorem cubeMap_comp :
    cubeMap (pullback.snd f₁ t) (pullback.snd f₂ t) s ≫ cubeMap f₁ f₂ t =
      (cubeIso f₁ f₂ t s).hom ≫ cubeMap f₁ f₂ (s ≫ t) := by
  apply pullback.hom_ext <;> simp [cubeMap]

/-- `L(s')^*L(t')^*K ≅ Lψ^*L((s ≫ t)')^*K`, `ψ = cubeIso` (Stacks 0D6D). -/
def baseChangeKernelCompIso (K : D B S hS (pullback f₁ f₂)) :
    IntegralTransform.baseChangeKernel (pullback.snd f₁ t) (pullback.snd f₂ t) s
      (IntegralTransform.baseChangeKernel f₁ f₂ t K) ≅
      (pull (cubeIso f₁ f₂ t s).hom).obj (IntegralTransform.baseChangeKernel f₁ f₂ (s ≫ t) K) :=
  ((BaseChange.pullComp B S hS _ _).app K).symm ≪≫
    eqToIso (by rw [cubeMap_comp]) ≪≫ (BaseChange.pullComp B S hS _ _).app K

/-- **Iterated base change of an integral transform**: for a family `P` of full subcategories of
the `D(𝒪_X)` stable under isomorphisms and under `Le^*` for isomorphisms `e`, the fibre transform
`Φ_{L(s')^*L(t')^*K}` of the base change along `t` and then `s` restricts to a fully faithful
functor (resp. an equivalence) on `P` iff the fibre transform `Φ_{L((s ≫ t)')^*K}` does. -/
theorem fFOrEquivOn_fibreTransform_comp_iff (equiv : Bool)
    (P : ∀ X : AlgebraicSpaces B S hS, ObjectProperty (D B S hS X))
    (hPiso : ∀ X, (P X).IsClosedUnderIsomorphisms)
    (hP : ∀ {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y) (E : D B S hS Y), P Y E →
      P X ((pull e.hom).obj E))
    (K : D B S hS (pullback f₁ f₂)) :
    FFOrEquivOn equiv (P _) (P _)
        (IntegralTransform.fibreTransform (pullback.snd f₁ t) (pullback.snd f₂ t) s
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ↔
      FFOrEquivOn equiv (P _) (P _) (IntegralTransform.fibreTransform f₁ f₂ (s ≫ t) K) :=
  fFOrEquivOn_spanTransform_iff equiv P hPiso hP _ _ _ _ _ _
    (pullbackLeftPullbackSndIso f₁ t s) (pullbackLeftPullbackSndIso f₂ t s) (cubeIso f₁ f₂ t s)
    (cubeIso_hom_fst f₁ f₂ t s).symm (cubeIso_hom_snd f₁ f₂ t s).symm
    (baseChangeKernelCompIso f₁ f₂ t s K)

/-- **Iterated base change, on `D_qc`** (`fFOrEquivOn_fibreTransform_comp_iff`; Stacks 08F4). -/
theorem fFOrEquivOn_dqc_fibreTransform_comp_iff (equiv : Bool)
    (K : D B S hS (pullback f₁ f₂)) :
    FFOrEquivOn equiv (Dqc _) (Dqc _)
        (IntegralTransform.fibreTransform (pullback.snd f₁ t) (pullback.snd f₂ t) s
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ↔
      FFOrEquivOn equiv (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ (s ≫ t) K) :=
  fFOrEquivOn_fibreTransform_comp_iff f₁ f₂ t s equiv (fun X ↦ Dqc X)
    (fun X ↦ AlgebraicSpace.isClosedUnderIsomorphisms_dqc X)
    (fun e E hE ↦ AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S
      hS e.hom E hE) K

/-- **Iterated base change, on `D^b_coh`** (`fFOrEquivOn_fibreTransform_comp_iff`; an
isomorphism is flat, Stacks 08H4). -/
theorem fFOrEquivOn_dbCoh_fibreTransform_comp_iff
    (equiv : Bool)
    (K : D B S hS (pullback f₁ f₂)) :
    FFOrEquivOn equiv (DbCoh _) (DbCoh _)
        (IntegralTransform.fibreTransform (pullback.snd f₁ t) (pullback.snd f₂ t) s
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ↔
      FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ (s ≫ t) K) :=
  fFOrEquivOn_fibreTransform_comp_iff f₁ f₂ t s equiv (fun X ↦ DbCoh X)
    (fun _ ↦ ⟨fun e h ↦
      ⟨Perfectness.dbqc_of_iso e h.1, isPseudoCoherent_of_iso e h.2⟩⟩)
    (fun e _ hE ↦ dbCoh_pull_iso e hE) K

/-- The fibre transform only depends on the morphism `t` through its value. -/
theorem fFOrEquivOn_fibreTransform_congr {t t' : T ⟶ S'} (h : t = t') (equiv : Bool)
    (P : ∀ X : AlgebraicSpaces B S hS, ObjectProperty (D B S hS X))
    (K : D B S hS (pullback f₁ f₂)) :
    FFOrEquivOn equiv (P _) (P _) (IntegralTransform.fibreTransform f₁ f₂ t K) ↔
      FFOrEquivOn equiv (P _) (P _) (IntegralTransform.fibreTransform f₁ f₂ t' K) := by
  subst h
  rfl

/-! ### Relative perfectness -/

/-- Relative perfectness of the base change of a kernel only depends on the morphism `t`
through its value. -/
theorem isRelPerfOver_baseChangeKernel_congr {t t' : T ⟶ S'} (h : t = t')
    (K : D B S hS (pullback f₁ f₂)) :
    (IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
      (IntegralTransform.baseChangeKernel f₁ f₂ t K) ↔
        IsRelPerfOverFst (pullback.snd f₁ t') (pullback.snd f₂ t')
          (IntegralTransform.baseChangeKernel f₁ f₂ t' K)) ∧
      (IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t K) ↔
        IsRelPerfOverSnd (pullback.snd f₁ t') (pullback.snd f₂ t')
          (IntegralTransform.baseChangeKernel f₁ f₂ t' K)) := by
  subst h
  exact ⟨Iff.rfl, Iff.rfl⟩

section RelativelyPerfect

/-- **Relative perfectness is invariant under isomorphisms of morphisms**: for isomorphisms
`ψ : Y' ≅ Y`, `φ : X' ≅ X` with `f' ≫ φ = ψ ≫ f`, if `E` is `f`-perfect then `Lψ^*E` is
`f'`-perfect (GL26 Proposition 4.6, `prop:relative_perfect_smooth_locality_descent`, for the
square of `ψ⁻¹` and `φ⁻¹`). -/
theorem isRelativelyPerfect_pull_of_isoSquare {Y X Y' X' : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (f' : Y' ⟶ X') (ψ : Y' ≅ Y) (φ : X' ≅ X) (w : f' ≫ φ.hom = ψ.hom ≫ f) {E : D B S hS Y}
    (h : RelativelyPerfect.IsRelativelyPerfect f E) : RelativelyPerfect.IsRelativelyPerfect f'
      ((pull ψ.hom).obj E) := by
  refine RelativelyPerfect.isRelativelyPerfect_of_pull f' φ.inv ψ.inv f ?_
    (isFlatHom_of_iso φ.symm) (isFlatHom_of_iso ψ.symm) (isSurjective_of_iso ψ.symm)
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS ψ.hom E
      h.1) (RelativelyPerfect.isRelativelyPerfect_of_iso (pullInvPullIso ψ E).symm h)
  rw [Iso.inv_comp_eq, ← Category.assoc, ← w, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Iterated base change and relative perfectness over `Y₁`**: `L(s')^*L(t')^*K` is relatively
perfect over `(Y₁ ×_{S'} T) ×_T U` iff `L((s ≫ t)')^*K` is relatively perfect over
`Y₁ ×_{S'} U`. -/
theorem isRelPerfOverFst_baseChangeKernel_comp_iff {K : D B S hS (pullback f₁ f₂)} :
    IsRelPerfOverFst (pullback.snd (pullback.snd f₁ t) s) (pullback.snd (pullback.snd f₂ t) s)
        (IntegralTransform.baseChangeKernel (pullback.snd f₁ t) (pullback.snd f₂ t) s
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ↔
      IsRelPerfOverFst (pullback.snd f₁ (s ≫ t)) (pullback.snd f₂ (s ≫ t))
        (IntegralTransform.baseChangeKernel f₁ f₂ (s ≫ t) K) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact RelativelyPerfect.isRelativelyPerfect_of_iso
      ((pull (cubeIso f₁ f₂ t s).inv).mapIso (baseChangeKernelCompIso f₁ f₂ t s K) ≪≫
        pullInvPullIso (cubeIso f₁ f₂ t s) _)
      (isRelativelyPerfect_pull_of_isoSquare _ _ (cubeIso f₁ f₂ t s).symm
        (pullbackLeftPullbackSndIso f₁ t s).symm
        ((Iso.eq_inv_comp _).2 (by
          rw [Iso.symm_hom, cubeIso_hom_fst_assoc, Iso.hom_inv_id, Category.comp_id])) h)
  · exact RelativelyPerfect.isRelativelyPerfect_of_iso (baseChangeKernelCompIso f₁ f₂ t s K).symm
      (isRelativelyPerfect_pull_of_isoSquare _ _ (cubeIso f₁ f₂ t s)
        (pullbackLeftPullbackSndIso f₁ t s) (cubeIso_hom_fst f₁ f₂ t s).symm h)

/-- **Iterated base change and relative perfectness over `Y₂`**: `L(s')^*L(t')^*K` is relatively
perfect over `(Y₂ ×_{S'} T) ×_T U` iff `L((s ≫ t)')^*K` is relatively perfect over
`Y₂ ×_{S'} U`. -/
theorem isRelPerfOverSnd_baseChangeKernel_comp_iff {K : D B S hS (pullback f₁ f₂)} :
    IsRelPerfOverSnd (pullback.snd (pullback.snd f₁ t) s) (pullback.snd (pullback.snd f₂ t) s)
        (IntegralTransform.baseChangeKernel (pullback.snd f₁ t) (pullback.snd f₂ t) s
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ↔
      IsRelPerfOverSnd (pullback.snd f₁ (s ≫ t)) (pullback.snd f₂ (s ≫ t))
        (IntegralTransform.baseChangeKernel f₁ f₂ (s ≫ t) K) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact RelativelyPerfect.isRelativelyPerfect_of_iso
      ((pull (cubeIso f₁ f₂ t s).inv).mapIso (baseChangeKernelCompIso f₁ f₂ t s K) ≪≫
        pullInvPullIso (cubeIso f₁ f₂ t s) _)
      (isRelativelyPerfect_pull_of_isoSquare _ _ (cubeIso f₁ f₂ t s).symm
        (pullbackLeftPullbackSndIso f₂ t s).symm
        ((Iso.eq_inv_comp _).2 (by
          rw [Iso.symm_hom, cubeIso_hom_snd_assoc, Iso.hom_inv_id, Category.comp_id])) h)
  · exact RelativelyPerfect.isRelativelyPerfect_of_iso (baseChangeKernelCompIso f₁ f₂ t s K).symm
      (isRelativelyPerfect_pull_of_isoSquare _ _ (cubeIso f₁ f₂ t s)
        (pullbackLeftPullbackSndIso f₂ t s) (cubeIso_hom_snd f₁ f₂ t s).symm h)

end RelativelyPerfect

/-! ### The symmetry of the fibre product -/

/-- The cube maps of `(f₁, f₂)` and of `(f₂, f₁)` commute with the symmetries of the fibre
products. -/
theorem cubeMap_comp_pullbackSymmetry_hom :
    cubeMap f₂ f₁ t ≫ (pullbackSymmetry f₂ f₁).hom =
      (pullbackSymmetry (pullback.snd f₂ t) (pullback.snd f₁ t)).hom ≫ cubeMap f₁ f₂ t := by
  apply pullback.hom_ext <;> simp [cubeMap]

/-- `L(t')^*σ^*K ≅ σ_T^*L(t')^*K` for the symmetries `σ : Y₂ ×_{S'} Y₁ ≅ Y₁ ×_{S'} Y₂` and
`σ_T : (Y₂ ×_{S'} T) ×_T (Y₁ ×_{S'} T) ≅ (Y₁ ×_{S'} T) ×_T (Y₂ ×_{S'} T)` (Stacks 0D6D). -/
def baseChangeKernelSymmIso (K : D B S hS (pullback f₁ f₂)) :
    IntegralTransform.baseChangeKernel f₂ f₁ t ((pull (pullbackSymmetry f₂ f₁).hom).obj K) ≅
      (pull (pullbackSymmetry (pullback.snd f₂ t) (pullback.snd f₁ t)).hom).obj
        (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
  ((BaseChange.pullComp B S hS _ _).app K).symm ≪≫
    eqToIso (by rw [cubeMap_comp_pullbackSymmetry_hom]) ≪≫ (BaseChange.pullComp B S hS _ _).app K

/-- **The base change of the symmetric transform**: the fibre transform from `Y₂` to `Y₁` with
kernel `σ^*K` is `Rq₁_*(Lq₂^*(-) ⊗^L L(t')^*K)`, with `q_i` the projections of
`(Y₁ ×_{S'} T) ×_T (Y₂ ×_{S'} T)` (`spanTransformIsoTransformOverSymm`). -/
def fibreTransformSymmIso (K : D B S hS (pullback f₁ f₂)) :
    IntegralTransform.fibreTransform f₂ f₁ t ((pull (pullbackSymmetry f₂ f₁).hom).obj K) ≅
      spanTransform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
  Functor.isoWhiskerLeft (pull _) (Functor.isoWhiskerRight
      ((tensor _).flip.mapIso (baseChangeKernelSymmIso f₁ f₂ t K)) (push _)) ≪≫
    spanTransformIsoTransformOverSymm (pullback.snd f₁ t) (pullback.snd f₂ t)
      (IntegralTransform.baseChangeKernel f₁ f₂ t K)

end DCAG.Openness
