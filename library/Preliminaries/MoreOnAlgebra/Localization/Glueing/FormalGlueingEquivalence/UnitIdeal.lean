/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingEquivalence/UnitIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingCategory.Adjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Exact
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.LeftQuasiInverse
import all Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.LeftQuasiInverse

/-!
# Formal glueing of module categories: the case of a unit ideal

When `f` generates the unit ideal, the canonical functor `Can` from `R`-modules to module glueing
data and the functor `H⁰` of compatible sections are already an equivalence: this is ordinary
glueing of modules along a Zariski cover. This file proves it, by showing that the projections
from compatible sections to the local pieces are localizations.

It then begins flat base change of module glueing data along `R → R'`: the canonical base-change
comparisons for the generic localization, the generic/local tensor product and the local/local
overlaps, and the base-changed overlap isomorphisms together with their compatibility with those
comparisons.

## References

* [Stacks Project, Tag 05EP](https://stacks.math.columbia.edu/tag/05EP)
-/

section

namespace FormalGlueing

universe u v w

open CategoryTheory FormalGlueing TensorProduct Cech

attribute [local instance] restrictScalars_isScalarTower

variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]
variable {r : ℕ} (f : Fin r → R)

private theorem iterated_localized_mk (M : Type*) [AddCommGroup M] [Module R M]
    (s t : Finset (Fin r)) (x : cechMod f M s) :
    (localizationComparisons f).iterated M t s
        (localizedMap f s (LocalizedModule.mkLinearMap (cechSub f t) M) x) =
      cechModCongr f (Finset.union_comm s t)
        ((localizationComparisons f).iterated M s t
          (LocalizedModule.mkLinearMap (cechSub f t) _ x)) := by
  have hu (a : cechSub f s) : IsUnit (algebraMap R
      (Module.End R (cechMod f M (t ∪ s))) a) :=
    IsLocalizedModule.map_units (S := Submonoid.closure (f '' (↑(t ∪ s) : Set (Fin r))))
      (LocalizedModule.mkLinearMap (cechSub f (t ∪ s)) M)
      ⟨a, cechSub_le_closure f Finset.subset_union_right a.2⟩
  have h : ((localizationComparisons f).iterated M t s).toLinearMap.comp
      (localizedMap f s (LocalizedModule.mkLinearMap (cechSub f t) M)) =
      (cechModCongr f (Finset.union_comm s t)).toLinearMap.comp
        (((localizationComparisons f).iterated M s t).toLinearMap.comp
          (LocalizedModule.mkLinearMap (cechSub f t) _)) := by
    apply IsLocalizedModule.ext (cechSub f s) (LocalizedModule.mkLinearMap (cechSub f s) M) hu
    ext m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, localizedMap_mk,
      iterated_mk, cechModCongr_mk]
  exact LinearMap.congr_fun h x

private theorem exists_compatible_family
    {ι : Type*} [Finite ι] (a : ι → R)
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module (Localization.Away (a i)) (M i)]
    [∀ i, IsScalarTower R (Localization.Away (a i)) (M i)]
    (T : ι → Submonoid R) (hT : T = fun i ↦ Submonoid.powers (a i))
    (ψ : ∀ i j, LocalizedModule (T j) (M i) ≃ₗ[R] LocalizedModule (T i) (M j))
    (hc : ∀ i j k (m : M i),
      LocalizedModule.map (T i) (LocalizedModule.mkLinearMap (T j) (M k))
        (ψ i k (LocalizedModule.mkLinearMap (T k) (M i) m)) =
      LocalizedModule.map (T i) (ψ j k).toLinearMap
        (LocalizedModule.map (T i) (LocalizedModule.mkLinearMap (T k) (M j))
          (ψ i j (LocalizedModule.mkLinearMap (T j) (M i) m))))
    (i : ι) (y : M i) :
    ∃ (n : ℕ) (m : ∀ j, M j), (a i) ^ n • y = m i ∧
      ∀ j k, ψ j k (LocalizedModule.mkLinearMap (T k) (M j) (m j)) =
        LocalizedModule.mkLinearMap (T j) (M k) (m k) := by
  classical
  let := Fintype.ofFinite ι
  subst T
  let D : ModuleGluingData ι a :=
    { M := M
      ψ := ψ
      cocycle i j k := by ext m; exact hc i j k m }
  have := ModuleGluingData.proj_isLocalizedModule D i
  obtain ⟨⟨m, b⟩, hb⟩ := IsLocalizedModule.surj (Submonoid.powers (a i)) (D.proj i) y
  obtain ⟨n, hn⟩ := b.2
  refine ⟨n, fun j ↦ D.proj j m, ?_, fun j k ↦ D.psi_apply_of_mem_gluedModule m j k⟩
  simpa only [Submonoid.smul_def, ← hn] using hb

private theorem local_transition_cocycle
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f))
    (i j k : Fin r) (m : restrictFromAway f i (X.localPiece i)) :
    localizedMap f {i} (LocalizedModule.mkLinearMap (cechSub f {j}) _)
        (X.alphaIJ i k (LocalizedModule.mkLinearMap (cechSub f {k}) _ m)) =
      localizedMap f {i} (X.alphaIJ j k).toLinearMap
        (localizedMap f {i} (LocalizedModule.mkLinearMap (cechSub f {k}) _)
          (X.alphaIJ i j (LocalizedModule.mkLinearMap (cechSub f {j}) _ m))) := by
  have hc := LinearMap.congr_fun (X.cocycle i j k)
    (LocalizedModule.mkLinearMap (cechSub f ({j} ∪ {k})) _ m)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, iterated_symm_mk,
    localizedMap_mk, cechModCongr_mk] at hc
  apply ((localizationComparisons f).iterated
    (restrictFromAway f k (X.localPiece k)) {j} {i}).injective
  rw [iterated_localized_mk]
  rw [← iterated_localized_mk] at hc
  simp only [LinearEquiv.symm_apply_apply] at hc
  exact hc.symm

private def localSections
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) :
    Submodule R (∀ i, restrictFromAway f i (X.localPiece i)) where
  carrier := {m | ∀ i j, X.alphaIJ i j (LocalizedModule.mkLinearMap (cechSub f {j}) _ (m i)) =
    LocalizedModule.mkLinearMap (cechSub f {i}) _ (m j)}
  zero_mem' := by intro i j; simp
  add_mem' hx hy := by
    intro i j
    simpa only [Pi.add_apply, map_add] using congrArg₂ (· + ·) (hx i j) (hy i j)
  smul_mem' a m hm := by
    intro i j
    simpa only [Pi.smul_apply, map_smul] using congrArg (a • ·) (hm i j)

private noncomputable abbrev localSectionsProjection
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) (i : Fin r) :
    localSections S f X →ₗ[R] restrictFromAway f i (X.localPiece i) :=
  (LinearMap.proj i).comp (localSections S f X).subtype

private theorem localSectionsProjection_surj
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) (i : Fin r)
    (y : restrictFromAway f i (X.localPiece i)) :
    ∃ (n : ℕ) (m : localSections S f X), (f i) ^ n • y = localSectionsProjection S f X i m := by
  obtain ⟨n, m, hm, hc⟩ := exists_compatible_family f
    (fun i ↦ restrictFromAway f i (X.localPiece i)) (fun i ↦ cechSub f {i})
    (by ext i; simp only [cechSub, Finset.prod_singleton]) X.alphaIJ
    (local_transition_cocycle S f X) i y
  exact ⟨n, ⟨m, hc⟩, hm⟩

private theorem localSections_compatibility
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f))
    (m : localSections S f X) (i j : Fin r) :
    X.alphaIJ i j (LocalizedModule.mkLinearMap (cechSub f {j}) _
      (localSectionsProjection S f X i m)) =
      LocalizedModule.mkLinearMap (cechSub f {i}) _
        (localSectionsProjection S f X j m) := m.2 i j

private noncomputable def genericComparison
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) (i : Fin r) :
    restrictFromTarget (R := R) S X.generic →ₗ[R]
      S ⊗[R] restrictFromAway f i (X.localPiece i) := by
  letI : Module R X.generic := Module.compHom _ (algebraMap R S)
  letI : IsScalarTower R S X.generic := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact ((X.alpha i).toLinearMap.comp
    (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap R S (f i))) _)).restrictScalars R

private theorem genericComparison_isLocalized
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) (i : Fin r) :
    IsLocalizedModule (Submonoid.powers (f i)) (genericComparison S f X i) := by
  let : Module R X.generic := Module.compHom _ (algebraMap R S)
  let : IsScalarTower R S X.generic := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have := IsLocalizedModule.of_linearEquiv
    (Submonoid.powers (algebraMap R S (f i)))
    (LocalizedModule.mkLinearMap (Submonoid.powers (algebraMap R S (f i))) X.generic)
    (X.alpha i)
  exact IsLocalizedModule.restrictScalars_powers (M := X.generic) (f i)
    ((X.alpha i).toLinearMap.comp (LocalizedModule.mkLinearMap _ X.generic))

private theorem comparison_difference_torsion
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f))
    (m : localSections S f X)
    (g : restrictFromTarget (R := R) S X.generic) (i : Fin r)
    (hi : genericComparison S f X i g = (1 : S) ⊗ₜ[R] localSectionsProjection S f X i m)
    (j : Fin r) :
    ∃ n : ℕ, (f i) ^ n •
      (genericComparison S f X j g - (1 : S) ⊗ₜ[R] localSectionsProjection S f X j m) = 0 := by
  let l := (LocalizedModule.mkLinearMap (cechSub f {i})
    (restrictFromAway f j (X.localPiece j))).lTensor S
  have := singletonLocalization_isLocalized f (restrictFromAway f j (X.localPiece j)) i
  have := isLocalized_lTensor S (Submonoid.powers (f i))
    (LocalizedModule.mkLinearMap (cechSub f {i}) (restrictFromAway f j (X.localPiece j)))
  have h : l (genericComparison S f X j g) =
      l ((1 : S) ⊗ₜ[R] localSectionsProjection S f X j m) := by
    have hc := X.alpha_compatibility i j g
    change TensorProduct.map LinearMap.id (X.alphaIJ i j).toLinearMap
      (TensorProduct.map LinearMap.id (LocalizedModule.mkLinearMap (cechSub f {j}) _)
        (genericComparison S f X i g)) = l (genericComparison S f X j g) at hc
    rw [hi, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.coe_coe, localSections_compatibility] at hc
    exact hc.symm
  obtain ⟨⟨a, n, hn⟩, ha⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers (f i)) h
  change (f i) ^ n = a at hn
  refine ⟨n, ?_⟩
  rw [smul_sub, sub_eq_zero, hn]
  exact ha

private theorem exists_section_of_glued
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f))
    (m : localSections S f X) (i : Fin r) :
    ∃ (n : ℕ) (x : sections S f X),
      (f i) ^ n • localSectionsProjection S f X i m = sectionsLocalProjection S f X i x := by
  have := genericComparison_isLocalized S f X i
  obtain ⟨⟨g, a⟩, ha⟩ := IsLocalizedModule.surj (Submonoid.powers (f i))
    (genericComparison S f X i) ((1 : S) ⊗ₜ[R] localSectionsProjection S f X i m)
  obtain ⟨n, hn⟩ := a.2
  change (f i) ^ n = (a : R) at hn
  let m' := (f i) ^ n • m
  have hi : genericComparison S f X i g =
      (1 : S) ⊗ₜ[R] localSectionsProjection S f X i m' := by
    rw [← ha]
    simp only [m', map_smul, ← TensorProduct.tmul_smul, Submonoid.smul_def, hn]
  obtain ⟨N, hN⟩ := ModuleGluingData.exists_uniform_pow_annihilator (f i)
    (fun j ↦ genericComparison S f X j g -
      (1 : S) ⊗ₜ[R] localSectionsProjection S f X j m')
    (comparison_difference_torsion S f X m' g i hi)
  let x : sections S f X :=
    ⟨((f i) ^ N • g, fun j ↦ localSectionsProjection S f X j ((f i) ^ N • m')),
      ⟨by
        intro j
        change genericComparison S f X j ((f i) ^ N • g) =
          (1 : S) ⊗ₜ[R] localSectionsProjection S f X j ((f i) ^ N • m')
        rw [map_smul, map_smul, TensorProduct.tmul_smul]
        exact sub_eq_zero.mp (by simpa only [smul_sub] using hN j),
      fun j k ↦ localSections_compatibility S f X ((f i) ^ N • m') j k⟩⟩
  refine ⟨N + n, x, ?_⟩
  change (f i) ^ (N + n) • _ = localSectionsProjection S f X i ((f i) ^ N • m')
  simp only [m', map_smul, pow_add, mul_smul]

private theorem sectionsLocalProjection_zero_torsion
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) (i : Fin r)
    (x : sections S f X) (hx : sectionsLocalProjection S f X i x = 0) :
    ∃ n : ℕ, (f i) ^ n • x = 0 := by
  have := genericComparison_isLocalized S f X i
  have hg : genericComparison S f X i x.1.1 = genericComparison S f X i 0 := by
    rw [map_zero]
    change X.alpha i (LocalizedModule.mkLinearMap _ _ x.1.1) = 0
    rw [x.2.1 i]
    change (1 : S) ⊗ₜ[R] sectionsLocalProjection S f X i x = 0
    rw [hx, TensorProduct.tmul_zero]
  obtain ⟨⟨a, n, hn⟩, ha⟩ := IsLocalizedModule.exists_of_eq
    (S := Submonoid.powers (f i)) hg
  change (f i) ^ n = a at hn
  have hloc j : LocalizedModule.mkLinearMap (cechSub f {i})
      (restrictFromAway f j (X.localPiece j)) (x.1.2 j) = 0 := by
    have h := x.2.2 i j
    change X.alphaIJ i j (LocalizedModule.mkLinearMap _ _
      (sectionsLocalProjection S f X i x)) = _ at h
    rw [hx, map_zero, map_zero] at h
    exact h.symm
  have hpow (j : Fin r) : ∃ n : ℕ, (f i) ^ n • x.1.2 j = 0 := by
    have := singletonLocalization_isLocalized f (restrictFromAway f j (X.localPiece j)) i
    obtain ⟨b, hb⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers (f i))
      ((hloc j).trans (map_zero _).symm)
    obtain ⟨n, hn⟩ := b.2
    exact ⟨n, by simpa only [Submonoid.smul_def, ← hn, smul_zero] using hb⟩
  obtain ⟨N, hN⟩ := ModuleGluingData.exists_uniform_pow_annihilator (f i) x.1.2 hpow
  refine ⟨n + N, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change (f i) ^ (n + N) • x.1.1 = 0
    rw [pow_add, mul_comm, mul_smul, hn]
    have ha' : a • x.1.1 = 0 := by simpa only [Submonoid.smul_def, smul_zero] using ha
    rw [ha', smul_zero]
  · funext j
    change (f i) ^ (n + N) • x.1.2 j = 0
    rw [pow_add, mul_smul, hN j, smul_zero]

private theorem sectionsLocalProjection_isLocalized
    (X : ModuleGlueingDatum.{u, v, w} S f (localizationComparisons f)) (i : Fin r) :
    IsLocalizedModule (Submonoid.powers (f i)) (sectionsLocalProjection S f X i) where
  map_units := localPiece_map_units S f X i
  surj y := by
    obtain ⟨n, m, hm⟩ := localSectionsProjection_surj S f X i y
    obtain ⟨N, x, hx⟩ := exists_section_of_glued S f X m i
    refine ⟨⟨x, ⟨(f i) ^ (N + n), ⟨N + n, rfl⟩⟩⟩, ?_⟩
    change (f i) ^ (N + n) • y = sectionsLocalProjection S f X i x
    rw [pow_add, mul_smul, hm]
    exact hx
  exists_of_eq {x y} h := by
    obtain ⟨n, hn⟩ := sectionsLocalProjection_zero_torsion S f X i (x - y) (by
      rw [map_sub, h, sub_self])
    refine ⟨⟨(f i) ^ n, ⟨n, rfl⟩⟩, ?_⟩
    exact sub_eq_zero.mp (by simpa only [smul_sub, Submonoid.smul_def] using hn)

end FormalGlueing

end

/-! ### Base change for module glueing data -/

section

namespace FormalGlueing

universe u v x w

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TensorProduct
open scoped ChangeOfRings

attribute [local instance] Algebra.TensorProduct.rightAlgebra

public theorem restrictScalars_tower {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : ModuleCat S) :
    let : Module R M := Module.compHom M (algebraMap R S)
    IsScalarTower R S M := by
  let : Module R M := Module.compHom M (algebraMap R S)
  exact ⟨fun r s m ↦ by
    change (r • s) • m = algebraMap R S r • (s • m)
    rw [Algebra.smul_def, mul_smul]⟩

@[expose] public noncomputable def extendScalarsEquiv
    {A : Type*} (B : Type*) [CommRing A] [CommRing B] [Algebra A B] (M : ModuleCat A) :
    (ModuleCat.extendScalars (algebraMap A B)).obj M ≃ₗ[B] B ⊗[A] M := by
  let N := (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)
  letI : IsScalarTower A B N := restrictScalars_tower (ModuleCat.of B B)
  let e : N ≃ₗ[B] B :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact AlgebraTensorModule.congr e (LinearEquiv.refl A M)

end FormalGlueing

end
