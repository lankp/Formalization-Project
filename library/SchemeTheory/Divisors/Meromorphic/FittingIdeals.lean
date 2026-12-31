/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/FittingIdeals.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import SchemeTheory.Schemes.ResidueFieldMapFromSpec
import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
import SchemeTheory.Divisors.DivisorFlatPullback.Basic
import SchemeTheory.MoreOnMorphisms.FlatLocus
import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# Ideal sheaves of finite type

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType`: a quasi-coherent ideal sheaf whose ideals
  on affine opens are finitely generated.

## References

* [Stacks Project, Tag 0C3D](https://stacks.math.columbia.edu/tag/0C3D)
* [Stacks Project, Tag 0C3E](https://stacks.math.columbia.edu/tag/0C3E)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

private lemma moduleFittingIdeal_eq_of_linearEquiv
    {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (e : M ≃ₗ[R] N) (k : ℤ) :
    Module.fittingIdeal (R := R) (M := M) k = Module.fittingIdeal (R := R) (M := N) k := by
  by_cases hk : k < 0
  · simp [Module.fittingIdeal, hk]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hk)
    exact Module.fittingIdeal_eq_of_linearEquiv e n

@[sga "7 VI 5.1"]
private lemma moduleFittingIdeal_baseChange
    {R M S : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [CommRing S] [Algebra R S] (k : ℤ) :
    Module.fittingIdeal (R := S) (M := TensorProduct R S M) k =
      Ideal.map (algebraMap R S) (Module.fittingIdeal (R := R) (M := M) k) := by
  by_cases hk : k < 0
  · simp [Module.fittingIdeal, hk]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hk)
    exact (Module.fittingIdeal_basic_properties.{u, u, u, u} (R := R) (M := M)).2.2.1 S n

/-- The Fitting ideal commutes with base change along an isomorphism with an extension of
scalars. -/
private lemma moduleFittingIdeal_map_eq_of_extendScalars_iso {R S : CommRingCat.{u}} (α : R ⟶ S)
    {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module S N] [Module.Finite S N]
    (e : (ModuleCat.extendScalars α.hom).obj (ModuleCat.of R M) ≅ ModuleCat.of S N) (k : ℤ) :
    Ideal.map α.hom (Module.fittingIdeal (R := R) (M := M) k) =
      Module.fittingIdeal (R := S) (M := N) k := by
  let : Algebra R S := α.hom.toAlgebra
  let ε : TensorProduct R S M ≃ₗ[S] N :=
    LinearEquiv.ofBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom)
  exact (moduleFittingIdeal_baseChange k).symm.trans (moduleFittingIdeal_eq_of_linearEquiv ε k)

private noncomputable def moduleSectionsIsoOfIso {X : Scheme.{u}} {F G : X.Modules}
    (e : F ≅ G) (U : X.Opens) : Γ(F, U) ≃ₗ[Γ(X, U)] Γ(G, U) := by
  let φ : Γ(F, U) →ₗ[Γ(X, U)] Γ(G, U) := (e.hom.val.app (Opposite.op U)).hom
  let ψ : Γ(G, U) →ₗ[Γ(X, U)] Γ(F, U) := (e.inv.val.app (Opposite.op U)).hom
  have hleft : ψ.comp φ = LinearMap.id := by
    convert congrArg (fun α : F ⟶ F => (α.val.app (Opposite.op U)).hom)
      e.hom_inv_id using 1 <;> rfl
  have hright : φ.comp ψ = LinearMap.id := by
    convert congrArg (fun α : G ⟶ G => (α.val.app (Opposite.op U)).hom)
      e.inv_hom_id using 1 <;> rfl
  exact LinearEquiv.ofLinearMap φ ψ hright hleft

private lemma moduleFittingIdeal_map_basicOpen {X : Scheme.{u}} (F : X.Modules)
    [F.IsFiniteType] [F.IsQuasicoherent] (U : X.affineOpens) (s : Γ(X, U.1))
    [Module.Finite Γ(X, U.1) Γ(F, U.1)]
    [Module.Finite Γ(X, (X.affineBasicOpen s).1) Γ(F, (X.affineBasicOpen s).1)] (k : ℤ) :
    Ideal.map (((𝟙 X : X ⟶ X).appLE U.1 (X.affineBasicOpen s).1
      (X.basicOpen_le s)).hom)
        (Module.fittingIdeal (M := Γ(F, U.1)) k) =
      Module.fittingIdeal (M := Γ(F, (X.affineBasicOpen s).1)) k := by
  classical
  let i : X ⟶ X := 𝟙 X
  let V : X.affineOpens := X.affineBasicOpen s
  have : Module.Finite Γ(X, V.1) Γ(F, V.1) := moduleFinite_sections_on_affine F V.1 V.2
  exact moduleFittingIdeal_map_eq_of_extendScalars_iso (N := Γ(F, V.1))
    (i.appLE U.1 V.1 (X.basicOpen_le s))
    (affinePullbackSectionsBaseChangeIso i F U.2 V.2 (X.basicOpen_le s) ≪≫
      (moduleSectionsIsoOfIso ((Scheme.Modules.pullbackId X).app F) V.1).toModuleIso) k

/-- The `k`-th Fitting ideal sheaf of a sheaf of modules on a scheme. On
affine opens it is determined by the Fitting ideals of the modules of
sections. -/
@[sga "7 VI 5.2" "more general", sga "7 VI 5.5" "special case"]
noncomputable def fittingIdeal {X : Scheme.{u}} (F : X.Modules) (k : ℤ) :
    X.IdealSheafData := by
  classical
  exact Scheme.IdealSheafData.ofIdeals fun U ↦
    if h : Module.Finite Γ(X, U.1) Γ(F, U.1) then
      haveI := h
      Module.fittingIdeal (M := Γ(F, U.1)) k
    else ⊥

/-- On every affine open, the Fitting ideal sheaf of a finite type
quasi-coherent module is the module-theoretic Fitting ideal of its sections. -/
theorem fittingIdeal_ideal {X : Scheme.{u}} (F : X.Modules)
    [F.IsFiniteType] [F.IsQuasicoherent] (k : ℤ) (U : X.affineOpens)
    [Module.Finite Γ(X, U.1) Γ(F, U.1)] :
    (fittingIdeal F k).ideal U =
      Module.fittingIdeal (M := Γ(F, U.1)) k := by
  classical
  let A : ∀ V : X.affineOpens, Ideal Γ(X, V.1) := fun V ↦
    if h : Module.Finite Γ(X, V.1) Γ(F, V.1) then
      have := h
      Module.fittingIdeal (M := Γ(F, V.1)) k
    else ⊥
  have hmap (V : X.affineOpens) (s : Γ(X, V.1)) :
      (A V).map (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom =
        A (X.affineBasicOpen s) := by
    have hV : Module.Finite Γ(X, V.1) Γ(F, V.1) := moduleFinite_sections_on_affine F V.1 V.2
    have hD : Module.Finite Γ(X, (X.affineBasicOpen s).1) Γ(F, (X.affineBasicOpen s).1) :=
      moduleFinite_sections_on_affine F _ (X.affineBasicOpen s).2
    simp only [A]
    rw [dite_eq_left hV, dite_eq_left hD]
    exact moduleFittingIdeal_map_basicOpen F V s k
  let J : X.IdealSheafData :=
    { ideal := A
      map_ideal_basicOpen := hmap }
  change (Scheme.IdealSheafData.ofIdeals J.ideal).ideal U = _
  rw [Scheme.IdealSheafData.ofIdeals_ideal J]
  exact dite_eq_left ‹Module.Finite Γ(X, U.1) Γ(F, U.1)›

/-- **Stacks Project, Tag 0C3D.** Fitting ideal sheaves of finite type
quasi-coherent modules commute with arbitrary base change. -/
@[stacks 0C3D]
theorem fittingIdeal_comap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Y.Modules) [F.IsFiniteType] [F.IsQuasicoherent] (k : ℤ) :
    (fittingIdeal F k).comap f =
      fittingIdeal ((Scheme.Modules.pullback f).obj F) k := by
  classical
  let G := (Scheme.Modules.pullback f).obj F
  have : G.IsFiniteType := SheafOfModules.pullback_isFiniteType f.toLRSHom.toShHom F
  have : G.IsQuasicoherent :=
    @SheafOfModules.modulePullback_isQuasicoherent X.toRingedSpace Y.toRingedSpace
      f.toLRSHom.toShHom F ‹F.IsQuasicoherent›
  let ι := Σ U : Y.affineOpens, {V : X.affineOpens // (V : X.Opens) ≤ f ⁻¹ᵁ (U : Y.Opens)}
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun i : ι ↦ i.2.1) ?_ ?_
  · refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ f ⁻¹ᵁ U from hxU) (f ⁻¹ᵁ U).isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨⟨U, hU⟩, ⟨V, hV⟩, hVU⟩, hxV⟩
  · rintro ⟨U, V, hVU⟩
    change ((fittingIdeal F k).comap f).ideal V = (fittingIdeal G k).ideal V
    rw [DCAG.IdealSheaf.ideal_comap_appLE (fittingIdeal F k) f U V hVU]
    have : Module.Finite Γ(Y, U.1) Γ(F, U.1) := moduleFinite_sections_on_affine F U.1 U.2
    have : Module.Finite Γ(X, V.1) Γ(G, V.1) := moduleFinite_sections_on_affine G V.1 V.2
    rw [fittingIdeal_ideal F k U, fittingIdeal_ideal G k V]
    exact moduleFittingIdeal_map_eq_of_extendScalars_iso (f.appLE U.1 V.1 hVU)
      (affinePullbackSectionsBaseChangeIso f F U.2 V.2 hVU) k

/-- A quasi-coherent ideal sheaf is of finite type when its ideal on every affine
open is finitely generated. -/
def Scheme.IdealSheafData.IsFiniteType {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ U, (I.ideal U).FG

end AlgebraicGeometry
