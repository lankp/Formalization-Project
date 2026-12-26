/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.ProjSheafFunctoriality.TwistQuotient
public import FourierMukai.ForStacks.AlgebraicGeometry.RelativeProj.SectionModuleFinite
public import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.AlgebraicGeometry.FlatBaseChange.Descent
public import StacksFrontier.AlgebraicGeometry.RelativeProj.FiniteTypeConditions
public import StacksFrontier.AlgebraicGeometry.RelativeProjSituation.DegreeOneGeneration
public import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.RelativeProjQuasicoherent

/-!
# Coherence of the sheaf of a graded module of finite type on the relative `Proj`

Let `𝒜` be a quasi-coherent graded algebra on a locally Noetherian scheme `X`, zero in negative
degrees and generated in degree one, with `𝒜₀` finite over `𝒪_X` and `𝒜` of finite type over `𝒜₀`.
Let `M` be a graded `𝒜`-module of finite type with quasi-coherent pieces.  Then the sheaf `M~` on
the relative `Proj` of `𝒜` is coherent: over an affine open of `X` on which `M` is finitely
generated, `M~` is a quotient of a finite direct sum of invertible sheaves `𝒪(-d_j)`.

## Main results

In the namespace `Stacks.RelativeProj.Situation`:

* `isNoetherianRing_sectionRing`: `Γ(W, 𝒜)` is Noetherian for `W` affine open.
* `isCoherent_moduleSheaf`: `M~` is coherent.

## References

* [Stacks Project, Tag 01O5](https://stacks.math.columbia.edu/tag/01O5)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

public section

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjSheafFunctoriality

namespace Stacks.RelativeProj.Situation

attribute [local instance] sectionModuleDecomposition

variable {s : Situation.{u}} [IsLocallyNoetherian s.base]

/-- If the base is locally Noetherian, `𝒜₀` is finite over the structure sheaf and `𝒜` is of finite
type over `𝒜₀`, then the graded ring `Γ(W, 𝒜)` is Noetherian for every affine open `W`. -/
theorem isNoetherianRing_sectionRing (h₀ : s.IsDegreeZeroFiniteType)
    (h₁ : s.IsFiniteTypeOverDegreeZero) (W : s.base.affineOpens) :
    IsNoetherianRing (s.sectionRing W.1) := by
  have : IsNoetherianRing Γ(s.base, W.1) := IsLocallyNoetherian.component_noetherian W
  let f : Γ(s.base, W.1) →+* s.sectionRingGrading W.1 0 := (s.sectionRingZeroMap W.1).hom
  let _ := f.toAlgebra
  have : Module.Finite Γ(s.base, W.1) (s.sectionRingGrading W.1 0) := h₀ W.1 W.2
  have : IsNoetherianRing (s.sectionRingGrading W.1 0) :=
    IsNoetherianRing.of_finite Γ(s.base, W.1) _
  have : Algebra.FiniteType (s.sectionRingGrading W.1 0) (s.sectionRing W.1) := h₁ W.1 W.2
  exact Algebra.FiniteType.isNoetherianRing (s.sectionRingGrading W.1 0) _

variable (M : SheafOfModules.GradedModule.{u, u, u} s.algebra)
  [∀ n : ℤ, (M.piece n).IsQuasicoherent]

/-- Over an affine open `W` with `Γ(W, M)` finite over `Γ(W, 𝒜)`, the pullback of `M~` to the
chart `Proj Γ(W, 𝒜)` is of finite type, if `𝒜` is generated in degree one: it is a quotient of a
finite direct sum of invertible sheaves `𝒪(-d_j)`
(`ProjSheafFunctoriality.GradedModuleCat.isFiniteType_associatedModuleSheafFunctor_obj`). -/
theorem isFiniteType_pullback_moduleSheaf (h₀ : s.IsDegreeZeroFiniteType)
    (h₁ : s.IsFiniteTypeOverDegreeZero) (W : s.base.affineOpens)
    (hgen : s.IsLocallyDegreeOneGenerated W.1)
    [Module.Finite (s.sectionRing W.1) (sectionModule (leftModule M) W.1)] :
    ((Scheme.Modules.pullback (relativeProjChart s W)).obj
      (moduleSheaf (leftModule M))).IsFiniteType :=
  have := isNoetherianRing_sectionRing h₀ h₁ W
  have : (moduleChart (leftModule M) W).IsFiniteType :=
    ({ carrier := sectionModule (leftModule M) W.1
       grade := sectionModuleGrading (leftModule M) W.1 } : GradedModuleCat (s.sectionRingGrading
        W.1)).isFiniteType_associatedModuleSheafFunctor_obj
      (s.adjoin_sectionRingGrading_one_eq_top W.1 W.2 hgen)
  Stacks.SheafOfModules.isFiniteType_of_iso.{u} ((moduleSheafChartIso (leftModule M) W).symm ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (relativeProjChart s W)).app _)

/-- Let the base be locally Noetherian, `𝒜₀` finite over the structure sheaf and `𝒜` of finite type
over `𝒜₀` and generated in degree one.  If `M` is a graded `𝒜`-module of finite type with
quasi-coherent pieces, then the sheaf `M~` on the relative `Proj` is coherent. -/
theorem isCoherent_moduleSheaf (h₀ : s.IsDegreeZeroFiniteType)
    (h₁ : s.IsFiniteTypeOverDegreeZero)
    (hgen : ∀ W : s.base.affineOpens, s.IsLocallyDegreeOneGenerated W.1) [M.IsFiniteType] :
    (moduleSheaf (leftModule M)).IsCoherent := by
  have hs := (properFiniteType_tfae s).out 1 2
  have : LocallyOfFiniteType (relativeProjToBase s) :=
    relativeProj_locallyOfFiniteType s
      (isFiniteType_of_isFiniteTypeOverBase s (hs.mp ⟨h₀, h₁⟩).2)
  have : IsLocallyNoetherian (relativeProj s) :=
    LocallyOfFiniteType.isLocallyNoetherian (relativeProjToBase s)
  choose W hxW hW using exists_affineOpen_finite_sectionModule M
  let 𝒲 : (relativeProj s).OpenCover := Scheme.Cover.mkOfCovers s.base
    (fun x ↦ AlgebraicGeometry.Proj (s.sectionRingGrading (W x).1))
    (fun x ↦ relativeProjChart s (W x)) (fun y ↦ by
      have hy : y ∈ (relativeProjChart s (W (relativeProjToBase s y))).opensRange := by
        rw [opensRange_relativeProjChart]
        exact hxW _
      obtain ⟨z, hz⟩ := hy
      exact ⟨_, z, hz⟩) inferInstance
  have : (moduleSheaf (leftModule M)).IsFiniteType :=
    Stacks.AlgebraicGeometry.FlatBaseChange.isFiniteType_of_openCover _ 𝒲 fun x ↦
      have := hW x
      isFiniteType_pullback_moduleSheaf M h₀ h₁ (W x) (hgen _)
  exact Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType _

end Stacks.RelativeProj.Situation
