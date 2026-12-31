/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/ChartHypothesisBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartBaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.GradeZeroBaseChange
public import SchemeTheory.Schemes.RelativeProjSituation.RebaseBaseChange

/-!
# Base change of the homogeneous localizations of a graded algebra

Let `𝒜` and `𝒜'` be quasi-coherent graded algebras on `S` and `S'`, and let `Φ : g^* 𝒜 ⟶ 𝒜'` be a
homomorphism for a morphism `g : S' ⟶ S` which is an isomorphism in each degree `n ≥ 0`. For affine
opens `W` and `W' ≤ g⁻¹ W` and `a ∈ 𝒜(W)` homogeneous of positive degree,
`𝒜'(W')_{(a)} = 𝒜(W)_{(a)} ⊗_{𝒜₀(W)} 𝒜'₀(W')`. So `Proj 𝒜'(W')` is the base change of `Proj 𝒜(W)`
([Stacks, Tag 01N2]).

## Main definitions

* `gradePieceLinearEquiv`: the degree-`n` part of the graded ring of sections is the module of
  sections of `𝒜ₙ`, over `Γ(S, W)`.

## Main results

* `isScalarTower_restrictScalars`: if the actions of `R` and `C` on a `D`-module `N` are the
  restrictions of scalars along `R ⟶ D` and `C ⟶ D` in a tower `R ⟶ C ⟶ D`, then `R ⟶ C ⟶ N` is a
  tower.
* `isBaseChange_of_isPushout_of_linearEquiv`: let `D = S ⊗_R C` and let `φ : M ⟶ N` be a `C`-linear
  map to a `D`-module which is isomorphic, over `R` and `S`, to a map `M₀ ⟶ S ⊗_R M₀`. Then `φ`
  exhibits `N` as `D ⊗_C M`.
* `isBaseChange_pieceMap_gradedBaseChange`: for affine opens `W` of `S` and `W' ≤ g⁻¹W` of `S'`,
  `𝒜'ₙ(W') = 𝒜'₀(W') ⊗_{𝒜₀(W)} 𝒜ₙ(W)`.
* `isBaseChangeOnCharts_gradedBaseChange`: for affine opens `W` of `S` and `W' ≤ g⁻¹W` of `S'`, the
  homogeneous localizations of `𝒜'(W')` at the images of homogeneous elements of positive degree are
  the base changes of those of `𝒜(W)` along `𝒜₀(W) ⟶ 𝒜'₀(W')`.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DirectSum
open HomogeneousIdeal

universe u

namespace DCAG.RelativeProj

/-! ### Towers of restricted scalars -/

/-- If the actions of `R` and `C` on a `D`-module `N` are the restrictions of scalars along `R ⟶ D`
and `C ⟶ D` in a tower `R ⟶ C ⟶ D`, then `R ⟶ C ⟶ N` is a tower. -/
theorem isScalarTower_restrictScalars
    {R C D N : Type*} [CommSemiring R] [CommSemiring C] [Semiring D] [AddCommMonoid N]
    (aRC : Algebra R C) (aRD : Algebra R D) (aCD : Algebra C D) (tRCD : IsScalarTower R C D)
    (mDN : Module D N) (mRN : Module R N) (mCN : Module C N)
    (hR : ∀ (r : R) (z : N), r • z = (algebraMap R D r) • z)
    (hC : ∀ (c : C) (z : N), c • z = (algebraMap C D c) • z) :
    IsScalarTower R C N :=
  ⟨fun x y z ↦ by
    rw [Algebra.smul_def x y, hC, hR, hC, map_mul,
      IsScalarTower.algebraMap_apply R C D x, mul_smul]⟩

/-! ### Change of the base ring of a base change -/

/-- Let `D = S ⊗_R C` and let `φ : M ⟶ N` be a `C`-linear map to a `D`-module which is isomorphic,
over `R` and `S`, to a map `M₀ ⟶ S ⊗_R M₀`. Then `φ` exhibits `N` as `D ⊗_C M`. -/
theorem isBaseChange_of_isPushout_of_linearEquiv
    {R S C D M N M₀ N₀ : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing D]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₀] [AddCommGroup N₀]
    (aRS : Algebra R S) (aRC : Algebra R C) (aRD : Algebra R D) (aSD : Algebra S D)
    (aCD : Algebra C D) (tRSD : IsScalarTower R S D) (tRCD : IsScalarTower R C D)
    (push : Algebra.IsPushout R S C D)
    (mRM : Module R M) (mCM : Module C M) (tRCM : IsScalarTower R C M)
    (mRN : Module R N) (mSN : Module S N) (mCN : Module C N) (mDN : Module D N)
    (tRSN : IsScalarTower R S N) (tRCN : IsScalarTower R C N)
    (tSDN : IsScalarTower S D N) (tCDN : IsScalarTower C D N)
    (mRM₀ : Module R M₀)
    (mRN₀ : Module R N₀) (mSN₀ : Module S N₀) (tRSN₀ : IsScalarTower R S N₀)
    (φ : M →ₗ[C] N) {ρ : M₀ →ₗ[R] N₀} (hρ : IsBaseChange S ρ)
    (eM : M ≃ₗ[R] M₀) (eN : N ≃ₗ[S] N₀)
    (hφ : ∀ x : M, eN (φ x) = ρ (eM x)) :
    IsBaseChange D φ :=
  isBaseChange_of_isPushout φ
    (AlgebraicGeometry.IsBaseChange.of_linearEquiv hρ eM eN (φ.restrictScalars R) hφ)

/-- Let `f : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings and `ℬ₀ = S ⊗_R 𝒜₀`. If `𝒜ₙ ⟶
ℬₙ` is isomorphic to a map `M₀ ⟶ S ⊗_R M₀`, then `ℬₙ = ℬ₀ ⊗_{𝒜₀} 𝒜ₙ`. -/
theorem isBaseChange_pieceMap_of_isPushout
    {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    {𝒜 : ℕ → AddSubgroup A} {ℬ : ℕ → AddSubgroup B} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) [aCD : Algebra ↥(𝒜 0) ↥(ℬ 0)]
    (halg : ∀ r : ↥(𝒜 0), (algebraMap ↥(𝒜 0) ↥(ℬ 0) r : B) = f (r : A)) (n : ℕ)
    (aRS : Algebra R S) (aRC : Algebra R ↥(𝒜 0)) (aRD : Algebra R ↥(ℬ 0))
    (aSD : Algebra S ↥(ℬ 0))
    (tRSD : IsScalarTower R S ↥(ℬ 0)) (tRCD : IsScalarTower R ↥(𝒜 0) ↥(ℬ 0))
    (push : Algebra.IsPushout R S ↥(𝒜 0) ↥(ℬ 0))
    (mRM : Module R ↥(gradePieceSubmodule 𝒜 n))
    (tRCM : IsScalarTower R ↥(𝒜 0) ↥(gradePieceSubmodule 𝒜 n))
    (mSN : Module S ↥(gradePieceSubmodule ℬ n))
    (tSDN : IsScalarTower S ↥(ℬ 0) ↥(gradePieceSubmodule ℬ n))
    {M₀ N₀ : Type u} [AddCommGroup M₀] [AddCommGroup N₀]
    (mRM₀ : Module R M₀) (mRN₀ : Module R N₀) (mSN₀ : Module S N₀)
    (tRSN₀ : IsScalarTower R S N₀)
    {ρ : M₀ →ₗ[R] N₀} (hρ : IsBaseChange S ρ)
    (eM : ↥(gradePieceSubmodule 𝒜 n) ≃ₗ[R] M₀)
    (eN : ↥(gradePieceSubmodule ℬ n) ≃ₗ[S] N₀)
    (hφ : ∀ x, eN (DCAG.Proj.pieceMap f halg n x) = ρ (eM x)) :
    IsBaseChange ↥(ℬ 0) (DCAG.Proj.pieceMap f halg n) := by
  let mRN : Module R ↥(gradePieceSubmodule ℬ n) := Module.compHom _ (algebraMap R ↥(ℬ 0))
  let mCN : Module ↥(𝒜 0) ↥(gradePieceSubmodule ℬ n) := DCAG.Proj.targetPieceModule n
  have tRSN : IsScalarTower R S ↥(gradePieceSubmodule ℬ n) :=
    isScalarTower_restrictScalars aRS aRD aSD tRSD _ mRN mSN (fun _ _ ↦ rfl)
      fun c z ↦ (algebraMap_smul ↥(ℬ 0) c z).symm
  have tRCN : IsScalarTower R ↥(𝒜 0) ↥(gradePieceSubmodule ℬ n) :=
    isScalarTower_restrictScalars aRC aRD aCD tRCD _ mRN mCN (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact isBaseChange_of_isPushout_of_linearEquiv
    (R := R) (S := S) (C := ↥(𝒜 0)) (D := ↥(ℬ 0))
    (M := ↥(gradePieceSubmodule 𝒜 n)) (N := ↥(gradePieceSubmodule ℬ n))
    (M₀ := M₀) (N₀ := N₀)
    aRS aRC aRD aSD aCD tRSD tRCD push
    mRM _ tRCM mRN mSN _ _ tRSN tRCN tSDN _ mRM₀ mRN₀ mSN₀ tRSN₀ _ hρ eM eN hφ

namespace Situation

/-! ### The homogeneous parts of the ring of sections -/

variable (s : Situation.{u})

/-- The `Γ(S, W)`-module structure on the homogeneous parts of the graded ring of sections. -/
instance gradePieceModule (W : s.base.Opens) (n : ℕ) :
    Module ↥Γ(s.base, W) ↥(gradePieceSubmodule (s.sectionRingGrading W) n) :=
  Module.compHom _ (s.baseHom W).hom

/-- The action of `Γ(S, W)` on the homogeneous parts of the graded ring of sections factors through
the degree-zero part. -/
instance gradePieceTower (W : s.base.Opens) (n : ℕ) :
    IsScalarTower ↥Γ(s.base, W) ↥(s.sectionRingGrading W 0)
      ↥(gradePieceSubmodule (s.sectionRingGrading W) n) :=
  ⟨fun x y z ↦ mul_smul ((s.baseHom W).hom x) y z⟩

/-- The degree-`n` part of the graded ring of sections is the module of sections of `𝒜ₙ`, over `Γ(S,
W)`. -/
def gradePieceLinearEquiv (W : s.base.Opens) (n : ℕ) :
    ↥Γ(s.pieceNat n, W) ≃ₗ[↥Γ(s.base, W)] ↥(gradePieceSubmodule (s.sectionRingGrading W) n) where
  toFun a := ⟨DirectSum.of (s.sectionPieces W) n a, ⟨a, rfl⟩⟩
  invFun x := (x : s.sectionRing W) n
  map_add' a b := Subtype.ext (map_add (DirectSum.of (s.sectionPieces W) n) a b)
  map_smul' r a := Subtype.ext ((s.of_smul W n r a).trans (_root_.mul_comm _ _))
  left_inv a := by
    change (DirectSum.of (s.sectionPieces W) n a) n = a
    exact DirectSum.of_eq_same (β := s.sectionPieces W) n a
  right_inv x := by
    obtain ⟨a, ha⟩ : ∃ a, DirectSum.of (s.sectionPieces W) n a = (x : s.sectionRing W) := x.2
    refine Subtype.ext ?_
    change DirectSum.of (s.sectionPieces W) n ((x : s.sectionRing W) n)
      = (x : s.sectionRing W)
    exact (congrArg (DirectSum.of (s.sectionPieces W) n)
      ((congrArg (fun z : s.sectionRing W ↦ z n) ha).symm.trans
        (DirectSum.of_eq_same (β := s.sectionPieces W) n a))).trans ha

/-- The isomorphism `gradePieceLinearEquiv` carries a section of `𝒜ₙ` to the corresponding element
of the ring of sections. -/
@[simp] theorem coe_gradePieceLinearEquiv (W : s.base.Opens) (n : ℕ)
    (a : ↥Γ(s.pieceNat n, W)) :
    (gradePieceLinearEquiv s W n a : s.sectionRing W)
      = DirectSum.of (s.sectionPieces W) n a := rfl

/-- The inverse of `gradePieceLinearEquiv` is the degree-`n` component. -/
@[simp] theorem gradePieceLinearEquiv_symm_apply (W : s.base.Opens) (n : ℕ)
    (x : ↥(gradePieceSubmodule (s.sectionRingGrading W) n)) :
    (gradePieceLinearEquiv s W n).symm x = (x : s.sectionRing W) n := rfl

/-- A homogeneous element of degree `n` is the element defined by its degree-`n` component. -/
theorem of_gradePieceLinearEquiv_symm (W : s.base.Opens) (n : ℕ)
    (x : ↥(gradePieceSubmodule (s.sectionRingGrading W) n)) :
    DirectSum.of (s.sectionPieces W) n ((gradePieceLinearEquiv s W n).symm x)
      = (x : s.sectionRing W) :=
  (coe_gradePieceLinearEquiv s W n _).symm.trans
    (congrArg (fun y : ↥(gradePieceSubmodule (s.sectionRingGrading W) n) ↦
      (y : s.sectionRing W)) ((gradePieceLinearEquiv s W n).apply_symm_apply x))

/-! ### Base change of the homogeneous localizations -/

section

variable {s s' : Situation.{u}} (g : s'.base ⟶ s.base)
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra)

/-- Under the isomorphisms with the sections of `𝒜ₙ` and `𝒜'ₙ`, the degree-`n` part of `𝒜(W) ⟶
𝒜'(W')` is the map on sections. -/
theorem gradePieceLinearEquiv_symm_pieceMap (n : ℕ) (W : s.base.Opens)
    (W' : s'.base.Opens) (h : W' ≤ g ⁻¹ᵁ W)
    [Algebra ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0)]
    (halgAB : ∀ r : ↥(s.sectionRingGrading W 0),
      ((algebraMap ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0) r :
          s'.sectionRing W'))
        = gradedBaseChange g Φ W W' h (r : s.sectionRing W))
    [Module ↥Γ(s.base, W) ↥Γ(s'.pieceNat n, W')]
    (rho : ↥Γ(s.pieceNat n, W) →ₗ[↥Γ(s.base, W)] ↥Γ(s'.pieceNat n, W'))
    (hrho : ∀ a, rho a = pieceSectionHom g Φ n W W' h a)
    (x : ↥(gradePieceSubmodule (s.sectionRingGrading W) n)) :
    (gradePieceLinearEquiv s' W' n).symm
        (DCAG.Proj.pieceMap (gradedBaseChange g Φ W W' h) halgAB n x)
      = rho ((gradePieceLinearEquiv s W n).symm x) := by
  refine Eq.trans ?_ (hrho ((gradePieceLinearEquiv s W n).symm x)).symm
  refine (LinearEquiv.symm_apply_eq (gradePieceLinearEquiv s' W' n)).2 (Subtype.ext ?_)
  refine (DCAG.Proj.coe_pieceMap (gradedBaseChange g Φ W W' h) halgAB n x).trans ?_
  refine (congrArg (fun z : s.sectionRing W ↦ gradedBaseChange g Φ W W' h z)
    (of_gradePieceLinearEquiv_symm s W n x).symm).trans ?_
  refine (sectionRingBaseChange_of g Φ W W' h n _).trans ?_
  exact (coe_gradePieceLinearEquiv s' W' n _).symm

/-- For affine opens `W` of `S` and `W' ≤ g⁻¹W` of `S'`, `𝒜'ₙ(W') = 𝒜'₀(W') ⊗_{𝒜₀(W)} 𝒜ₙ(W)`. -/
theorem isBaseChange_pieceMap_gradedBaseChange (n : ℕ)
    {W : s.base.Opens} {W' : s'.base.Opens}
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W)
    (hΦ : ∀ m : ℕ, IsIso (Φ.app (m : ℤ)))
    [instCD : Algebra ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0)]
    (halgCD : ∀ a : ↥(s.sectionRingGrading W 0),
      algebraMap ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0) a
        = (gradedBaseChange g Φ W W' h).gradedZeroRingHom a)
    (halgAB : ∀ r : ↥(s.sectionRingGrading W 0),
      ((algebraMap ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0) r :
          s'.sectionRing W'))
        = gradedBaseChange g Φ W W' h (r : s.sectionRing W)) :
    IsBaseChange ↥(s'.sectionRingGrading W' 0)
      (DCAG.Proj.pieceMap (gradedBaseChange g Φ W W' h) halgAB n) := by
  let aRS : Algebra ↥Γ(s.base, W) ↥Γ(s'.base, W') := (g.appLE W W' h).hom.toAlgebra
  have halgRS : ∀ r : ↥Γ(s.base, W),
      algebraMap ↥Γ(s.base, W) ↥Γ(s'.base, W') r = (g.appLE W W' h).hom r := fun _ ↦ rfl
  let mRN' : Module ↥Γ(s.base, W) ↥Γ(s'.pieceNat n, W') :=
    Module.compHom _ (g.appLE W W' h).hom
  let tRSN' : IsScalarTower ↥Γ(s.base, W) ↥Γ(s'.base, W') ↥Γ(s'.pieceNat n, W') :=
    ⟨fun x y z ↦ mul_smul ((g.appLE W W' h).hom x) y z⟩
  let rho : ↥Γ(s.pieceNat n, W) →ₗ[↥Γ(s.base, W)] ↥Γ(s'.pieceNat n, W') :=
    { toFun := fun a ↦ pieceSectionHom g Φ n W W' h a
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun r a ↦ pieceSectionHom_smul g Φ n W W' h r a }
  let aRD : Algebra ↥Γ(s.base, W) ↥(s'.sectionRingGrading W' 0) :=
    (((gradedBaseChange g Φ W W' h).gradedZeroRingHom).comp (s.baseHom W).hom).toAlgebra
  let tRCD : IsScalarTower ↥Γ(s.base, W) ↥(s.sectionRingGrading W 0)
      ↥(s'.sectionRingGrading W' 0) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ (halgCD _).symm)
  let tRSD : IsScalarTower ↥Γ(s.base, W) ↥Γ(s'.base, W') ↥(s'.sectionRingGrading W' 0) :=
    IsScalarTower.of_algebraMap_eq'
      (CommRingCat.hom_ext_iff.1 (baseHom_gradedBaseChange g Φ W W' h)).symm
  exact isBaseChange_pieceMap_of_isPushout
    (M₀ := ↥Γ(s.pieceNat n, W)) (N₀ := ↥Γ(s'.pieceNat n, W'))
    (aCD := instCD) (gradedBaseChange g Φ W W' h) halgAB n
    aRS (s.gradeZeroAlgebra W) aRD (s'.gradeZeroAlgebra W') tRSD tRCD
    (isPushout_gradeZero_baseChange g Φ W W' hW hW' h (hΦ 0) halgRS halgCD)
    (gradePieceModule s W n) (gradePieceTower s W n) (gradePieceModule s' W' n)
    (gradePieceTower s' W' n) inferInstance mRN' inferInstance tRSN'
    (isBaseChange_pieceSectionHom g Φ n hW hW' h (hΦ n) halgRS rho (fun _ ↦ rfl))
    (gradePieceLinearEquiv s W n).symm (gradePieceLinearEquiv s' W' n).symm
    (gradePieceLinearEquiv_symm_pieceMap g Φ n W W' h halgAB rho (fun _ ↦ rfl))

/-- For affine opens `W` of `S` and `W' ≤ g⁻¹W` of `S'`, the homogeneous localizations of `𝒜'(W')`
at the images of homogeneous elements of positive degree are the base changes of those of `𝒜(W)`
along `𝒜₀(W) ⟶ 𝒜'₀(W')`. -/
theorem isBaseChangeOnCharts_gradedBaseChange
    {W : s.base.Opens} {W' : s'.base.Opens}
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W)
    (hΦ : ∀ m : ℕ, IsIso (Φ.app (m : ℤ))) :
    DCAG.Proj.IsBaseChangeOnCharts (gradedBaseChange g Φ W W' h) := by
  let aCD : Algebra ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0) :=
    ((gradedBaseChange g Φ W W' h).gradedZeroRingHom).toAlgebra
  have halgCD : ∀ a : ↥(s.sectionRingGrading W 0),
      algebraMap ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0) a
        = (gradedBaseChange g Φ W W' h).gradedZeroRingHom a := fun _ ↦ rfl
  have halgAB : ∀ r : ↥(s.sectionRingGrading W 0),
      ((algebraMap ↥(s.sectionRingGrading W 0) ↥(s'.sectionRingGrading W' 0) r :
          s'.sectionRing W'))
        = gradedBaseChange g Φ W W' h (r : s.sectionRing W) := fun _ ↦ rfl
  intro i hi a ha
  exact DCAG.Proj.isBaseChangeOnCharts_of_isBaseChange_pieces (gradedBaseChange g Φ W W' h)
    halgAB
    (fun n ↦ isBaseChange_pieceMap_gradedBaseChange g Φ n hW hW' h hΦ halgCD halgAB) hi a ha

end

end Situation

end DCAG.RelativeProj

end
