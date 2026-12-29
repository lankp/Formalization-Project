/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/PostnikovComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.ResolutionPostnikov
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDevissage
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Intersection.TorFormula.CoherentTorSheaves
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.PerfectFibreBands
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChange
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PointSheaf
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import Preliminaries.SheavesOfModules.ProperMapping.CoherenceClosure
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.BoxHomVanishing
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.SpecFieldPerfectSums
public import Preliminaries.DerivedCategories.SequentialPostnikovComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackPseudoCoherent

/-!
# Comparing the transforms of the two Postnikov systems of [Stacks, Section 0G07]

Let `k` be a field, `X` and `Y` proper smooth `k`-schemes, `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` a
`k`-linear exact fully faithful functor, `⋯ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ` a resolution of the
diagonal, and `𝓕` a coherent `𝒪_X`-module supported at a closed point. Write
`Ψ'(N) = R pr_{2,*}(L pr_1^*𝓕 ⊗^𝐋 N)` on `D(𝒪_{X ×_k X})` and `Ψ(N)` for the same transform on
`D(𝒪_{X ×_k Y})`. The source computes

`F(Ψ'(ℰᵢ ⊠ 𝒢ᵢ)) = F(Γ(X, 𝓕 ⊗ ℰᵢ) ⊗_k 𝒢ᵢ) = Γ(X, 𝓕 ⊗ ℰᵢ) ⊗_k F(𝒢ᵢ) = Ψ(ℰᵢ ⊠ F(𝒢ᵢ))`,

compatibly with the differentials, and concludes by uniqueness of Postnikov systems that the
systems `n ↦ F(Ψ'(Mₙ[n]))` and `n ↦ Ψ(Kₙ[n])` are isomorphic. This file carries that out:
the identifications are `AlgebraicGeometry.boxTransformMap` on both sides and
`AlgebraicGeometry.twistApply_comm` in the middle, with `V = Rf_*(𝓕 ⊗ ℰᵢ)` a finite sum of copies
of `𝒪_{Spec k}[0]` because `𝓕 ⊗ ℰᵢ` is supported at a point.

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-- The objects of a sequential Postnikov system lie in a triangulated subcategory containing
its terms. -/
theorem _root_.CategoryTheory.Triangulated.SequentialPostnikovSystem.prop_obj {D : Type*}
    [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ t : ℤ, (shiftFunctor D t).Additive] [Pretriangulated D] {X : ℕ → D}
    {d : ∀ n, X (n + 1) ⟶ X n} (P : Triangulated.SequentialPostnikovSystem X d)
    (S : ObjectProperty D) [S.IsTriangulated] (hS : ∀ {K L : D}, (K ≅ L) → S K → S L)
    (hX : ∀ n, S (X n)) (n : ℕ) : S (P.obj n) := by
  induction n with
  | zero => exact hS (asIso (P.π 0)).symm (hX 0)
  | succ n ih =>
    obtain ⟨Z, hZ, ⟨e⟩⟩ := S.ext_of_isTriangulatedClosed₂'
      (Pretriangulated.Triangle.mk (P.π (n + 1)) (P.p n) (P.δ n)).invRotate
      (Pretriangulated.inv_rot_of_distTriang _ (P.distinguished n))
      (S.le_shift (-1 : ℤ) _ ih) (hX (n + 1))
    exact hS e.symm hZ

/-- **A fully faithful exact functor has no negative `Ext` between the images of heart objects**,
read in the ambient derived category. -/
theorem hom_shift_obj_eq_zero_of_fullyFaithful {X Y : Scheme.{u}}
    (F : PerfectDerivedCategory X ⥤ PerfectDerivedCategory Y) (hFF : F.FullyFaithful)
    [F.CommShift ℤ] [F.IsTriangulated] (X₁ X₂ : PerfectDerivedCategory X) (h₁ : X₁.obj.IsLE 0)
    (h₂ : X₂.obj.IsGE 0) (s : ℤ) (hs : 0 < s) (c : (F.obj X₁).obj⟦s⟧ ⟶ (F.obj X₂).obj) :
    c = 0 := by
  let e := ((ObjectProperty.ι (fun K : DerivedCategory Y.Modules =>
    IsPerfect (X := Y.toRingedSpace) K)).commShiftIso s).app (F.obj X₁)
  have h0 := map_shift_hom_eq_zero_of_fullyFaithful F hFF X₁ X₂ h₁ h₂ s hs
    (ObjectProperty.homMk (e.hom ≫ c))
  have h1 : e.hom ≫ c = 0 := congrArg (fun x => x.hom) h0
  rwa [Preadditive.IsIso.comp_left_eq_zero] at h1

section Comparison

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} (B : Over (Spec (.of k)))
  [Smooth A.hom] [IsProper A.hom] (R : DiagonalResolution A.hom)
  (𝓕 : A.left.Modules) (h𝓕 : IsPerfect (X := A.left.toRingedSpace)
    ((DerivedCategory.singleFunctor A.left.Modules 0).obj 𝓕))

namespace DiagonalResolution

variable (F : PerfectDerivedCategory A.left ⥤ PerfectDerivedCategory B.left)
  [F.CommShift ℤ] [F.IsTriangulated]
  (hF : letI := modulesLinear k A; letI := modulesLinear k B; F.Linear k)
  (r : ℕ → ℕ)

/-- The category of functors from the perfect derived category of `A` to the derived category
of `B` has finite biproducts. -/
instance : HasFiniteBiproducts (PerfectDerivedCategory A.left ⥤ DerivedCategory B.left.Modules) :=
  HasFiniteBiproducts.of_hasFiniteProducts

omit [IsProper A.hom] [Smooth A.hom] in
/-- The pasting of the four squares behind `imgComparison_naturality`. -/
theorem comparison_paste {C : Type*} [Category C]
    {P Q T₁ T₂ T₃ U₁ U₂ U₃ W₁ W₂ : C} (h₁ : P ⟶ Q) (i : Q ⟶ T₃) (i' : P ⟶ T₁) (Lt : T₁ ⟶ T₂)
    (Rt : T₂ ⟶ T₃) (S : T₃ ⟶ U₃) (S' : T₂ ⟶ U₂) (S₁ : T₁ ⟶ U₁) (La : U₁ ⟶ U₂) (Ra : U₂ ⟶ U₃)
    (b : U₃ ⟶ W₂) (b₁ : U₁ ⟶ W₁) (ψ : W₁ ⟶ W₂)
    (hM : h₁ ≫ i = i' ≫ Lt ≫ Rt) (hG : Rt ≫ S = S' ≫ Ra) (hV : Lt ≫ S' = S₁ ≫ La)
    (hT : La ≫ Ra ≫ b = b₁ ≫ ψ) :
    h₁ ≫ i ≫ S ≫ b = (i' ≫ S₁ ≫ b₁) ≫ ψ := by
  rw [← Category.assoc, hM, Category.assoc, Category.assoc, reassoc_of% hG, reassoc_of% hV, hT]
  simp only [Category.assoc]

end DiagonalResolution

end Comparison

end AlgebraicGeometry
