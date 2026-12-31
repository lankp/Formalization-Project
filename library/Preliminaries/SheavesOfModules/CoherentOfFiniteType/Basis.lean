/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentOfFiniteType/Basis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite

/-!
# Coherence on a basis of open sets

## Main results

* `DCAG.AlgebraicGeometry.CoherentOfFiniteType.isFiniteType_over_of_isFiniteType_over`: on a site, a
  sheaf of modules of finite type over an object is of finite type over the objects below it.
* `DCAG.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_basis`: on a ringed space, a sheaf of
  modules of finite type is coherent if the relations of finitely many sections over the members of
  a basis are of finite type.
* `DCAG.AlgebraicGeometry.CoherentOfFiniteType.isFiniteType_unit`,
  `DCAG.AlgebraicGeometry.CoherentOfFiniteType.isQuasicoherent_unit`: the structure sheaf is of
  finite type and quasi-coherent.

## References

* [Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace SheafOfModules

universe u

namespace DCAG.AlgebraicGeometry.CoherentOfFiniteType

/-! ### Finite type over an object of a site is hereditary -/

section Site

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasFiniteWidePullbacks C] [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A sheaf of modules of finite type over `U` is of finite type over every `V` with a morphism to
`U`. -/
theorem isFiniteType_over_of_isFiniteType_over {M : SheafOfModules.{u} R} {U V : C}
    (hU : (M.over U).IsFiniteType) (f : V ⟶ U) : (M.over V).IsFiniteType := by
  have := hU
  have h1 : ((M.over U).over (Over.mk f)).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_over_of_isFiniteType (J := J.over U) (Over.mk f)
  have h2 := DCAG.SheafOfModules.isFiniteType_overOverEquivalence_inverse_obj
    (R := R) U (Over.mk f) h1
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    (DCAG.SheafOfModules.Site.overOverIso M U (Over.mk f))

end Site

/-! ### Checking coherence on a basis of opens -/

section RingedSpace

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Let `Z` be an object of the slice site over `U`.  If the kernels of the morphisms from finite
free sheaves to `M` over `Z.left` are of finite type, then so is, over `Z`, the kernel of a morphism
from a finite free sheaf to `M` over `U`. -/
theorem isFiniteType_kernel_over_of_kernel_free {M : SheafOfModules.{u} R} (U : Opens X)
    {A : Type u} [Finite A] (φ : (free A : SheafOfModules.{u} (R.over U)) ⟶ M.over U)
    (Z : Over U)
    (hZ : ∀ (B : Type u) (_ : Finite B)
      (ψ : (free B : SheafOfModules.{u} (R.over Z.left)) ⟶ M.over Z.left),
      (kernel ψ).IsFiniteType) :
    ((kernel φ).over Z).IsFiniteType := by
  have key : (kernel (φ.over Z)).IsFiniteType := by
    let e := DCAG.SheafOfModules.Site.overOverEquivalence (R := R) U Z
    let τ : (((free A : SheafOfModules.{u} (R.over U)).over Z)).GeneratingSections :=
      (free.generatingSections (R := R.over U) A).map (overFunctor (R.over U) Z) (by rfl)
    let σ := τ.map e.inverse (Iso.refl (unit (R.over Z.left)))
    have hfin : Finite σ.I := inferInstanceAs (Finite A)
    have h1 := hZ σ.I hfin (σ.π ≫ (e.inverse.map (φ.over Z) ≫
      (DCAG.SheafOfModules.Site.overOverIso M U Z).hom))
    have h2 : (kernel (e.inverse.map (φ.over Z) ≫
        (DCAG.SheafOfModules.Site.overOverIso M U Z).hom)).IsFiniteType :=
      DCAG.SheafOfModules.isFiniteType_kernel_of_epi_comp σ.π _ h1
    have h3 : (kernel (e.inverse.map (φ.over Z))).IsFiniteType :=
      DCAG.SheafOfModules.isFiniteType_of_iso.{u}
        (M := kernel (e.inverse.map (φ.over Z) ≫
          (DCAG.SheafOfModules.Site.overOverIso M U Z).hom))
        (N := kernel (e.inverse.map (φ.over Z)))
        (kernel.mapIso _ (e.inverse.map (φ.over Z)) (Iso.refl _)
          (DCAG.SheafOfModules.Site.overOverIso M U Z).symm (by simp))
    have h4 : (e.inverse.obj (kernel (φ.over Z))).IsFiniteType :=
      DCAG.SheafOfModules.isFiniteType_of_iso.{u}
        (PreservesKernel.iso e.inverse (φ.over Z)).symm
    exact DCAG.SheafOfModules.isFiniteType_of_overOverEquivalence_inverse U Z h4
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    (DCAG.SheafOfModules.overKernelIso φ Z).symm

/-- If the kernels of the morphisms from finite free sheaves to `M` over the members of a basis are
of finite type, then so are those over every open set. -/
theorem isFiniteType_kernel_free_of_basis {M : SheafOfModules.{u} R} (P : Opens X → Prop)
    (hbasis : ∀ (W : Opens X) (x : X), x ∈ W → ∃ V, P V ∧ x ∈ V ∧ V ≤ W)
    (hP : ∀ (V : Opens X), P V → ∀ (B : Type u) (_ : Finite B)
      (ψ : (free B : SheafOfModules.{u} (R.over V)) ⟶ M.over V), (kernel ψ).IsFiniteType)
    (U : Opens X) {A : Type u} [Finite A]
    (φ : (free A : SheafOfModules.{u} (R.over U)) ⟶ M.over U) : (kernel φ).IsFiniteType := by
  have hcover : ((Opens.grothendieckTopology X).over U).CoversTop
      (Subtype.val : { Z : Over U // ((kernel φ).over Z).IsFiniteType } → Over U) := by
    intro Y
    have hYU : Y.left ≤ U := leOfHom Y.hom
    have hS : Sieve.ofObjects (fun v : { V : Opens X // P V ∧ V ≤ U } ↦ v.1) Y.left ∈
        Opens.grothendieckTopology X Y.left := by
      intro x hx
      obtain ⟨V, hV, hxV, hVY⟩ := hbasis Y.left x hx
      exact ⟨V, homOfLE hVY, (Sieve.mem_ofObjects_iff _ _).2
        ⟨⟨V, hV, hVY.trans hYU⟩, ⟨𝟙 V⟩⟩, hxV⟩
    refine ((Opens.grothendieckTopology X).over U).superset_covering ?_
      ((Over.forget U).cover_lift ((Opens.grothendieckTopology X).over U)
        (Opens.grothendieckTopology X) hS)
    intro Z g hg
    obtain ⟨i, ⟨h⟩⟩ := (Sieve.mem_ofObjects_iff _ ((Over.forget U).map g)).1 hg
    refine (Sieve.mem_ofObjects_iff _ g).2 ⟨⟨Z, ?_⟩, ⟨𝟙 Z⟩⟩
    refine isFiniteType_over_of_isFiniteType_over
      (isFiniteType_kernel_over_of_kernel_free U φ (Over.mk (homOfLE i.2.2))
        fun B hB ψ ↦ hP i.1 i.2.1 B hB ψ) (Over.homMk h ?_)
    apply Subsingleton.elim
  exact DCAG.SheafOfModules.LocalKernel.isFiniteType_of_coversTop (kernel φ)
    Subtype.val hcover fun i ↦ i.2

/-- A sheaf of modules `M` of finite type is coherent if the kernels of the morphisms from finite
free sheaves to `M` over the members of a basis are of finite type. -/
theorem isCoherent_of_basis (M : SheafOfModules.{u} R) [M.IsFiniteType] (P : Opens X → Prop)
    (hbasis : ∀ (W : Opens X) (x : X), x ∈ W → ∃ V, P V ∧ x ∈ V ∧ V ≤ W)
    (hP : ∀ (V : Opens X), P V → ∀ (B : Type u) (_ : Finite B)
      (ψ : (free B : SheafOfModules.{u} (R.over V)) ⟶ M.over V), (kernel ψ).IsFiniteType) :
    _root_.SheafOfModules.IsCoherent M where
  isFiniteType := inferInstance
  kernel_isFiniteType U _A hA φ :=
    have := hA
    isFiniteType_kernel_free_of_basis P hbasis hP U φ

/-! ### The structure sheaf is free on one generator -/

/-- The free sheaf of modules on one generator is the structure sheaf. -/
noncomputable abbrev freeIsoUnit : free (R := R) PUnit.{u + 1} ≅ unit.{u} R :=
  coproductUniqueIso fun _ : PUnit.{u + 1} ↦ unit.{u} R

/-- The structure sheaf is of finite type. -/
instance isFiniteType_unit : (unit.{u} R).IsFiniteType :=
  DCAG.SheafOfModules.isFiniteType_of_iso.{u} freeIsoUnit

/-- The structure sheaf is quasi-coherent. -/
theorem isQuasicoherent_unit : (unit.{u} R).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent R).prop_of_iso freeIsoUnit inferInstance

end RingedSpace

end DCAG.AlgebraicGeometry.CoherentOfFiniteType

end
