/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesPullbackChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.ConormalAlgebra.Pieces
public import SchemeTheory.Divisors.ReesGradedPullback

/-!
# The pullback of the Rees algebra over affine opens

Let `g : Z ⟶ X` be a morphism of schemes and `ℐ` an ideal sheaf on `X`. As functions, the
homomorphism from `g^* ℐⁿ` to `(ℐ 𝒪_Z)ⁿ` is the pullback of functions along `g`. Over affine opens
it is surjective.

## Main definitions

* `DCAG.Blowup.reesAmbientLinearMap`: the inclusion of `ℐⁿ` in the functions.
* `DCAG.Blowup.reesPullbackComparisonLinear`: the homomorphism from `g^* ℐⁿ` to `(ℐ 𝒪_Z)ⁿ` on
  sections.

## Main results

* `DCAG.Blowup.range_reesAmbientLinearMap`
* `DCAG.Blowup.reesPieceAmbient_reesPullbackComparison_pullbackSection`
* `DCAG.Blowup.surjective_reesPullbackComparisonLinear`

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open SheafOfModules.GradedAlgebra

universe u

namespace DCAG.Blowup

/-! ### Sections of the Rees algebra as functions -/

section Ambient

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The function given by a section of degree `n` of the Rees algebra, as a linear map. -/
noncomputable def reesAmbientLinearMap (n : ℤ) (U : X.Opens) :
    Γ(DCAG.Conormal.reesModule I n, U) →ₗ[Γ(X, U)] Γ(X, U) where
  toFun x := reesPieceAmbient I n U x
  map_add' x y := reesPieceAmbient_add I n U x y
  map_smul' r x := reesPieceAmbient_smul I n U r x

/-- The map `reesAmbientLinearMap` is `reesPieceAmbient`. -/
@[simp] lemma reesAmbientLinearMap_apply (n : ℤ) (U : X.Opens)
    (x : Γ(DCAG.Conormal.reesModule I n, U)) :
    reesAmbientLinearMap I n U x = reesPieceAmbient I n U x := rfl

/-- In the degrees `n ≥ 0`, a section of the Rees algebra is determined by its function. -/
lemma injective_reesAmbientLinearMap (n : ℤ) (hn : 0 ≤ n) (U : X.Opens) :
    Function.Injective (reesAmbientLinearMap I n U) :=
  reesPieceAmbient_injective I n hn U

/-- Over an affine open `U`, the functions given by the sections of degree `n` are the elements of
`ℐ(U)ⁿ`. -/
lemma range_reesAmbientLinearMap (n : ℤ) (hn : 0 ≤ n) (U : X.affineOpens) :
    LinearMap.range (reesAmbientLinearMap I n U.1) = I.ideal U ^ n.toNat := by
  refine le_antisymm ?_ ?_
  · rintro x ⟨y, rfl⟩
    exact reesPieceAmbient_mem_affine I n hn U y
  · intro x hx
    refine ⟨(reesPieceAffineEquiv I n hn U).symm ⟨x, hx⟩, ?_⟩
    exact (reesPieceAffineEquiv_coe I n hn U _).symm.trans
      (congrArg (fun b : ↥(I.ideal U ^ n.toNat) ↦ (b : Γ(X, U.1)))
        ((reesPieceAffineEquiv I n hn U).apply_symm_apply ⟨x, hx⟩))

end Ambient

/-! ### The pullback of the Rees algebra -/

section Comparison

variable {Z X : Scheme.{u}} (g : Z ⟶ X) (I : X.IdealSheafData)

/-- The pullback of a section to an open `V` of `g⁻¹ U` is the restriction of its pullback to `g⁻¹
U`. -/
lemma pullbackSection_eq_restrict (M : X.Modules) (U : X.Opens) (V : Z.Opens)
    (hVU : V ≤ g ⁻¹ᵁ U) (a : M.val.obj (op U)) :
    Scheme.Modules.pullbackSection g M U V hVU a =
      ((Scheme.Modules.pullback g).obj M).val.map (homOfLE hVU).op
        (Scheme.Modules.pullbackSection g M U (g ⁻¹ᵁ U) le_rfl a) :=
  congrArg (ConcreteCategory.hom (((Scheme.Modules.pullback g).obj M).val.map (homOfLE hVU).op))
    (DCAG.Conormal.pullbackSection_self g M U a).symm

/-- The homomorphism from `g^* ℐⁿ` to `(ℐ 𝒪_Z)ⁿ`. -/
noncomputable def reesPullbackComparison (n : ℤ) :
    (Scheme.Modules.pullback g).obj (DCAG.Conormal.reesModule I n) ⟶
      DCAG.Conormal.reesModule (I.comap g) n :=
  (reesGradedPullbackHom g I).app n

/-- As a function on `g⁻¹ U`, the image of the pullback of a section `a` of `ℐⁿ` is the pullback of
the function `a`. -/
lemma reesPieceAmbient_reesPullbackComparison (n : ℤ) (U : X.Opens)
    (a : (reesPiece I n).val.obj (op U)) :
    reesPieceAmbient (I.comap g) n (g ⁻¹ᵁ U)
        ((reesPullbackComparison g I n).val.app (op (g ⁻¹ᵁ U))
          (Scheme.Modules.pullbackSection g (reesPiece I n) U (g ⁻¹ᵁ U) le_rfl a)) =
      (g.app U) (reesPieceAmbient I n U a) :=
  reesPieceAmbient_reesGradedPullbackHom_pullbackSection g I n U a

/-- As a function on an open `V` of `g⁻¹ U`, the image of the pullback of a section `a` of `ℐⁿ` is
the pullback of the function `a`. -/
lemma reesPieceAmbient_reesPullbackComparison_pullbackSection (n : ℤ) (U : X.Opens)
    (V : Z.Opens) (hVU : V ≤ g ⁻¹ᵁ U) (a : (reesPiece I n).val.obj (op U)) :
    reesPieceAmbient (I.comap g) n V
        ((reesPullbackComparison g I n).val.app (op V)
          (Scheme.Modules.pullbackSection g (reesPiece I n) U V hVU a)) =
      (g.appLE U V hVU) (reesPieceAmbient I n U a) := by
  rw [pullbackSection_eq_restrict g (reesPiece I n) U V hVU a,
    PresheafOfModules.naturality_apply (reesPullbackComparison g I n).val (homOfLE hVU).op _,
    reesPieceAmbient_restrict (I.comap g) n V (g ⁻¹ᵁ U) hVU _,
    reesPieceAmbient_reesPullbackComparison g I n U a]
  exact (CommRingCat.comp_apply _ _ _).symm

/-- The homomorphism from `g^* ℐⁿ` to `(ℐ 𝒪_Z)ⁿ` on the sections over `V`, as a linear map. -/
noncomputable def reesPullbackComparisonLinear (n : ℤ) (V : Z.Opens) :
    Γ((Scheme.Modules.pullback g).obj (DCAG.Conormal.reesModule I n), V) →ₗ[Γ(Z, V)]
      Γ(DCAG.Conormal.reesModule (I.comap g) n, V) where
  toFun x := (reesPullbackComparison g I n).app V x
  map_add' x y := map_add (ConcreteCategory.hom ((reesPullbackComparison g I n).app V)) x y
  map_smul' r x := Scheme.Modules.Hom.app_smul (reesPullbackComparison g I n) r x

/-- The map `reesPullbackComparisonLinear` is `reesPullbackComparison` on sections. -/
@[simp] lemma reesPullbackComparisonLinear_apply (n : ℤ) (V : Z.Opens)
    (x : Γ((Scheme.Modules.pullback g).obj (DCAG.Conormal.reesModule I n), V)) :
    reesPullbackComparisonLinear g I n V x = (reesPullbackComparison g I n).app V x := rfl

/-- The pullback of a section, as a section of the pullback of the module. -/
noncomputable def pullbackSectionΓ (M : X.Modules) (U : X.Opens) (V : Z.Opens)
    (h : V ≤ g ⁻¹ᵁ U) (a : Γ(M, U)) : Γ((Scheme.Modules.pullback g).obj M, V) :=
  Scheme.Modules.pullbackSection g M U V h a

/-- The statement of `reesPieceAmbient_reesPullbackComparison_pullbackSection` for the linear maps.
-/
lemma reesAmbientLinearMap_reesPullbackComparisonLinear (n : ℤ) (U : X.Opens) (V : Z.Opens)
    (hVU : V ≤ g ⁻¹ᵁ U) (a : Γ(DCAG.Conormal.reesModule I n, U)) :
    reesAmbientLinearMap (I.comap g) n V (reesPullbackComparisonLinear g I n V
        (pullbackSectionΓ g (DCAG.Conormal.reesModule I n) U V hVU a)) =
      (g.appLE U V hVU) (reesAmbientLinearMap I n U a) :=
  reesPieceAmbient_reesPullbackComparison_pullbackSection g I n U V hVU a

end Comparison

/-! ### Surjectivity over affine opens -/

section Surjective

variable {Z X : Scheme.{u}} (g : Z ⟶ X) (I : X.IdealSheafData)

/-- Over an affine open of `Z` that lies over an affine open of `X`, the homomorphism from `g^* ℐⁿ`
to `(ℐ 𝒪_Z)ⁿ` is surjective for `n ≥ 0`. -/
lemma surjective_reesPullbackComparisonLinear (n : ℤ) (hn : 0 ≤ n) (U : X.affineOpens)
    (V : Z.affineOpens) (hVU : V.1 ≤ g ⁻¹ᵁ U.1) :
    Function.Surjective (reesPullbackComparisonLinear g I n V.1) := by
  intro t
  have hmem : reesPieceAmbient (I.comap g) n V.1 t ∈
      Ideal.map (g.appLE U.1 V.1 hVU).hom (I.ideal U ^ n.toNat) := by
    have h := reesPieceAmbient_mem_affine (I.comap g) n hn V t
    rwa [DCAG.IdealSheaf.ideal_comap_appLE I g U V hVU, ← Ideal.map_pow] at h
  rw [Ideal.map, Ideal.span, Submodule.mem_span_set'] at hmem
  obtain ⟨k, c, y, hsum⟩ := hmem
  have hlift : ∀ i : Fin k, ∃ x : Γ(DCAG.Conormal.reesModule I n, U.1),
      (g.appLE U.1 V.1 hVU) (reesAmbientLinearMap I n U.1 x) = (y i : Γ(Z, V.1)) := by
    intro i
    obtain ⟨a, ha, hya⟩ := (y i).2
    obtain ⟨x, hx⟩ := (range_reesAmbientLinearMap I n hn U).ge ha
    exact ⟨x, by rw [hx]; exact hya⟩
  choose x hx using hlift
  refine ⟨∑ i : Fin k, c i •
    pullbackSectionΓ g (DCAG.Conormal.reesModule I n) U.1 V.1 hVU (x i), ?_⟩
  refine injective_reesAmbientLinearMap (I.comap g) n hn V.1 ?_
  have hgoal : reesAmbientLinearMap (I.comap g) n V.1 t = ∑ i : Fin k, c i • (y i : Γ(Z, V.1)) :=
    hsum.symm
  rw [map_sum (reesPullbackComparisonLinear g I n V.1),
    map_sum (reesAmbientLinearMap (I.comap g) n V.1), hgoal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, reesAmbientLinearMap_reesPullbackComparisonLinear g I n U.1 V.1 hVU,
    hx i]

end Surjective

end DCAG.Blowup

end
