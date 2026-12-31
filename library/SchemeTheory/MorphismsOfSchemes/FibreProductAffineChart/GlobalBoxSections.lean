/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/GlobalBoxSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionGeneration
public import Mathlib.LinearAlgebra.Dimension.Finite
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Varieties.NumericalIntersections.AsymptoticRiemannRoch
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Additivity
public import Preliminaries.SheavesOfModules.TensorProductSections

/-!
# The map `Γ(X, 𝒫) ⊗ Γ(Y, 𝒬) ⟶ Γ(X ×_k Y, 𝒫 ⊠ 𝒬)`

## Main definitions

* `AlgebraicGeometry.globalBoxSectionMap`: for schemes `X` and `Y` over a field `k`, the linear map
  that takes `s ⊗ t` to `s ⊠ t`.

## Main results

* `DCAG.ExternalTensorPullback.externalTensorSection_smul_left`,
  `DCAG.ExternalTensorPullback.externalTensorSection_smul_right`: the section `s ⊠ t` is semilinear
  in `s` and in `t`.

## References

* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open AlgebraicGeometry CommRingCat RingHomClass
open DCAG.ExternalTensorPullback

universe u

namespace DCAG.ExternalTensorPullback

/-- The pullback of `r · s` is `g^♯ r` times the pullback of `s`. -/
theorem modulesPullbackUnit_smul {X Y : Scheme.{u}} (g : X ⟶ Y) (F : Y.Modules) (U : Y.Opens)
    (r : Γ(Y, U)) (s : Γ(F, U)) :
    modulesPullbackUnit g F U (r • s)
      = g.app U r • modulesPullbackUnit g F U s := by
  exact Scheme.Modules.Hom.app_smul _ r s

/-- For a function `r` on `U`, `(r · x) ⊠ y = pr₁^♯ r · (x ⊠ y)`. -/
theorem externalTensorSection_smul_left {S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S)
    (F : P.Modules) (G : Q.Modules) {U : P.Opens} {V : Q.Opens} (r : Γ(P, U)) (x : Γ(F, U))
    (y : Γ(G, V)) (W : (pullback p q).Opens) (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U)
    (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V) :
    externalTensorSection p q F G (r • x) y W hW₁ hW₂
      = (pullback.fst p q).appLE U W hW₁ r • externalTensorSection p q F G x y W hW₁ hW₂ := by
  unfold externalTensorSection
  rw [modulesPullbackUnit_smul, Scheme.Modules.map_smul]
  exact DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection_smul_left _ _ _ _ _ _ _

/-- For a function `r` on `V`, `x ⊠ (r · y) = pr₂^♯ r · (x ⊠ y)`. -/
theorem externalTensorSection_smul_right {S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S)
    (F : P.Modules) (G : Q.Modules) {U : P.Opens} {V : Q.Opens} (r : Γ(Q, V)) (x : Γ(F, U))
    (y : Γ(G, V)) (W : (pullback p q).Opens) (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U)
    (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V) :
    externalTensorSection p q F G x (r • y) W hW₁ hW₂
      = (pullback.snd p q).appLE V W hW₂ r • externalTensorSection p q F G x y W hW₁ hW₂ := by
  unfold externalTensorSection
  rw [modulesPullbackUnit_smul, Scheme.Modules.map_smul]
  exact DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection_smul_right _ _ _ _ _ _ _

end DCAG.ExternalTensorPullback

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))

/-- The structure morphism of `X ×_k Y` over `Spec k`. -/
abbrev boxBase : pullback a b ⟶ Spec (.of k) := pullback.fst a b ≫ a

/-- The first projection commutes with the maps from `k` to the global functions. -/
theorem appLE_fst_comp_scalars :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ a.appLE ⊤ ⊤ (by simp)) ≫
        (pullback.fst a b).appLE ⊤ ⊤ (by simp)
      = (Scheme.ΓSpecIso (.of k)).inv ≫ (boxBase k a b).appLE ⊤ ⊤ (by simp) := by
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]

/-- The second projection commutes with the maps from `k` to the global functions. -/
theorem appLE_snd_comp_scalars :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ b.appLE ⊤ ⊤ (by simp)) ≫
        (pullback.snd a b).appLE ⊤ ⊤ (by simp)
      = (Scheme.ΓSpecIso (.of k)).inv ≫ (boxBase k a b).appLE ⊤ ⊤ (by simp) := by
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE, boxBase, pullback.condition]

/-- The scheme `X ×_k Y` is the preimage of `X`. -/
theorem boxTopFst : (⊤ : (pullback a b).Opens) ≤ pullback.fst a b ⁻¹ᵁ (⊤ : X.Opens) :=
  (Scheme.Hom.preimage_top (pullback.fst a b)).ge

/-- The scheme `X ×_k Y` is the preimage of `Y`. -/
theorem boxTopSnd : (⊤ : (pullback a b).Opens) ≤ pullback.snd a b ⁻¹ᵁ (⊤ : Y.Opens) :=
  (Scheme.Hom.preimage_top (pullback.snd a b)).ge

variable (P : X.Modules) (Q : Y.Modules)

/-- The map from `k` to the global functions on `X`. -/
abbrev globalSectionsScalars : CommRingCat.of k ⟶ Γ(X, ⊤) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ a.appLE ⊤ ⊤ (by simp)

/-- The global section `s ⊠ t` is `k`-linear in `s`. -/
theorem externalTensorSection_top_smul_left (c : k) (s : ↑Γ(P, ⊤)) (t : ↑Γ(Q, ⊤)) :
    externalTensorSection a b P Q (globalSectionsScalars k a c • s) t ⊤
        (boxTopFst k a b) (boxTopSnd k a b)
      = globalSectionsScalars k (boxBase k a b) c
          • externalTensorSection a b P Q s t ⊤ (boxTopFst k a b) (boxTopSnd k a b) := by
  rw [DCAG.ExternalTensorPullback.externalTensorSection_smul_left]
  exact congrArg (· • externalTensorSection a b P Q s t ⊤ (boxTopFst k a b) (boxTopSnd k a b))
    (ConcreteCategory.congr_hom (appLE_fst_comp_scalars k a b) c)

/-- The global section `s ⊠ t` is `k`-linear in `t`. -/
theorem externalTensorSection_top_smul_right (c : k) (s : ↑Γ(P, ⊤)) (t : ↑Γ(Q, ⊤)) :
    externalTensorSection a b P Q s (globalSectionsScalars k b c • t) ⊤
        (boxTopFst k a b) (boxTopSnd k a b)
      = globalSectionsScalars k (boxBase k a b) c
          • externalTensorSection a b P Q s t ⊤ (boxTopFst k a b) (boxTopSnd k a b) := by
  rw [DCAG.ExternalTensorPullback.externalTensorSection_smul_right]
  exact congrArg (· • externalTensorSection a b P Q s t ⊤ (boxTopFst k a b) (boxTopSnd k a b))
    (ConcreteCategory.congr_hom (appLE_snd_comp_scalars k a b) c)

/-- The bilinear map `(s, t) ↦ s ⊠ t` on global sections. -/
def globalBoxSectionBilin :
    ↑(globalSectionsOverField k a P) →ₗ[k] ↑(globalSectionsOverField k b Q) →ₗ[k]
      ↑(globalSectionsOverField k (boxBase k a b) (externalTensorProduct a b P Q)) :=
  LinearMap.mk₂ k
    (fun s t ↦ externalTensorSection a b P Q s t ⊤ (boxTopFst k a b) (boxTopSnd k a b))
    (fun s s' t ↦ DCAG.ExternalTensorPullback.externalTensorSection_add_left
      a b P Q s s' t ⊤ (boxTopFst k a b) (boxTopSnd k a b))
    (fun c s t ↦ externalTensorSection_top_smul_left k a b P Q c s t)
    (fun s t t' ↦ DCAG.ExternalTensorPullback.externalTensorSection_add_right
      a b P Q s t t' ⊤ (boxTopFst k a b) (boxTopSnd k a b))
    (fun c s t ↦ externalTensorSection_top_smul_right k a b P Q c s t)

/-- The map `Γ(X, 𝒫) ⊗ Γ(Y, 𝒬) ⟶ Γ(X ×_k Y, 𝒫 ⊠ 𝒬)` over `k` that takes `s ⊗ t` to `s ⊠ t`. -/
def globalBoxSectionMap :
    TensorProduct k ↑(globalSectionsOverField k a P) ↑(globalSectionsOverField k b Q) →ₗ[k]
      ↑(globalSectionsOverField k (boxBase k a b) (externalTensorProduct a b P Q)) :=
  TensorProduct.lift (globalBoxSectionBilin k a b P Q)

/-- The map `globalBoxSectionMap` takes `s ⊗ t` to `s ⊠ t`. -/
@[simp] theorem globalBoxSectionMap_tmul (s : ↑(globalSectionsOverField k a P))
    (t : ↑(globalSectionsOverField k b Q)) :
    globalBoxSectionMap k a b P Q (s ⊗ₜ[k] t)
      = externalTensorSection a b P Q s t ⊤ (boxTopFst k a b) (boxTopSnd k a b) := rfl

end AlgebraicGeometry
