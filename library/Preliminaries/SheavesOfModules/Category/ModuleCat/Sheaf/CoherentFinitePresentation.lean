/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/CoherentFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent

/-!
# Coherent sheaves of modules are of finite presentation

## Main definitions

* `SheafOfModules.overPresentation`: a presentation of `M` over an object `V` of the slice site over
  `U`, from generating sections of `M` over `U` and of their relations over `V`.

## Main results

* `SheafOfModules.isFinitePresentation_of_isCoherent`: a coherent sheaf of modules is of finite
  presentation.
* `SheafOfModules.isQuasicoherent_of_isCoherent`: a coherent sheaf of modules is quasi-coherent.

## References

* [Stacks Project, Tag 01BW](https://stacks.math.columbia.edu/tag/01BW)
-/

@[expose] public section

open CategoryTheory SheafOfModules Limits TopologicalSpace

universe u w v₁ v₂ u₁ u₂

namespace SheafOfModules

section GeneralSite

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {Rs : Sheaf J RingCat.{u}}
  [∀ U : C, HasSheafify (J.over U) AddCommGrpCat.{u}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (U : C) (V : Over U), HasSheafify ((J.over U).over V) AddCommGrpCat.{u}]
  [∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The image of a finite presentation under a functor that preserves colimits is finite. -/
instance Presentation.IsFinite.map {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'} {S : Sheaf J' RingCat.{u}}
    [HasSheafify J' AddCommGrpCat.{u}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M : SheafOfModules.{u} R} (P : M.Presentation)
    (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    [PreservesColimitsOfSize.{u, u} F]
    (η : unit S ≅ F.obj (unit R)) [P.IsFinite] :
    (P.map F η).IsFinite where
  isFiniteType_generators := by
    refine ⟨?_⟩
    rw [Presentation.map_generators_I]
    exact (Presentation.IsFinite.isFiniteType_generators (p := P)).finite
  isFiniteType_relations := by
    refine ⟨?_⟩
    rw [Presentation.map_relations_I]
    exact (Presentation.IsFinite.isFiniteType_relations (p := P)).finite

/-- A presentation that an isomorphism carries over is finite if the given one is. -/
private theorem Presentation.isFinite_ofIsIso {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] {M N : SheafOfModules.{u} R} (e : M ≅ N)
    (P : M.Presentation) (hP : P.IsFinite) : (P.ofIsIso e.hom).IsFinite :=
  inferInstance

/-- The image of a finite presentation under a functor that commutes with colimits is finite. -/
private theorem Presentation.isFinite_map {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'} {S : Sheaf J' RingCat.{u}}
    [HasSheafify J' AddCommGrpCat.{u}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M : SheafOfModules.{u} R} (P : M.Presentation) (hP : P.IsFinite)
    (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S) (hF : PreservesColimitsOfSize.{u, u} F)
    (η : unit S ≅ F.obj (unit R)) : (P.map F η).IsFinite :=
  inferInstance

/-- Quasi-coherent data glued from finite presentations over the members of a covering consist of
finite presentations. -/
theorem QuasicoherentData.bind_isFinitePresentation
    (M : SheafOfModules.{u} Rs) {I : Type u}
    (Xc : I → C) (hX : J.CoversTop Xc)
    (D : (i : I) → (M.over (Xc i)).QuasicoherentData)
    [hD : ∀ i, (D i).IsFinitePresentation] :
    (QuasicoherentData.bind M Xc hX D).IsFinitePresentation := by
  constructor
  rintro ⟨i, j⟩
  have : ((D i).presentation j).IsFinite := (hD i).isFinite_presentation j
  refine Presentation.isFinite_ofIsIso _ _ ?_
  exact Presentation.isFinite_map ((D i).presentation j) this _ _ _

/-- Let `g` be finitely many generating sections of `M` over `U`, and `r` generating sections over
`V` of the kernel of `g.π`.  They give a presentation of `M` over `V`, with the restrictions of `g`
as generators and `r` as relations. -/
noncomputable def overPresentation (M : SheafOfModules.{u} Rs) (U : C) (V : Over U)
    (g : (M.over U).GeneratingSections) [Finite g.I]
    (r : ((kernel g.π).over V).GeneratingSections) :
    ((M.over U).over V).Presentation :=
  letI : Fintype g.I := Fintype.ofFinite g.I
  letI : DecidableEq g.I := Classical.decEq g.I
  let F := SheafOfModules.overFunctor (Rs.over U) V
  haveI : F.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  haveI : PreservesFiniteLimits F :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits V
  haveI : PreservesFiniteColimits F :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits V
  haveI : F.PreservesEpimorphisms :=
    DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesEpimorphisms V
  haveI : Epi g.π := g.epi
  let e := mapFreeIso F g.I (Iso.refl (unit ((Rs.over U).over V)))
  haveI hepi : Epi (F.map g.π) := inferInstance
  let φ : (free g.I : SheafOfModules ((Rs.over U).over V)) ⟶ ((M.over U).over V) :=
    e.hom ≫ F.map g.π
  haveI : Epi φ := epi_comp _ _
  let gens : ((M.over U).over V).GeneratingSections :=
    ⟨g.I, ((M.over U).over V).freeHomEquiv φ, by rw [Equiv.symm_apply_apply]; infer_instance⟩
  have hgensπ : gens.π = φ := ((M.over U).over V).freeHomEquiv.symm_apply_apply φ
  let i1 : F.obj (kernel g.π) ≅ kernel (F.map g.π) := PreservesKernel.iso F g.π
  let i2 : kernel φ ≅ kernel (F.map g.π) := kernelIsIsoComp e.hom (F.map g.π)
  let iso : F.obj (kernel g.π) ≅ kernel gens.π :=
    i1 ≪≫ i2.symm ≪≫ eqToIso (by rw [hgensπ])
  let relations {N : SheafOfModules ((Rs.over U).over V)} (i : F.obj (kernel g.π) ≅ N) :
      N.GeneratingSections := r.ofEpi i.hom
  ⟨gens, relations iso⟩

/-- The presentation `overPresentation` is finite if there are finitely many relations. -/
instance overPresentation_isFinite (M : SheafOfModules.{u} Rs) (U : C) (V : Over U)
    (g : (M.over U).GeneratingSections) [Finite g.I]
    (r : ((kernel g.π).over V).GeneratingSections) [Finite r.I] :
    (overPresentation M U V g r).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite g.I)⟩
  isFiniteType_relations := ⟨inferInstanceAs (Finite r.I)⟩

/-- If `M` has finitely many generating sections over `U` and the kernel of the corresponding
morphism is of finite type, then `M` over `U` has quasi-coherent data of finite presentation. -/
theorem exists_quasicoherentData_isFinitePresentation_over
    (M : SheafOfModules.{u} Rs) (U : C)
    (g : (M.over U).GeneratingSections) [Finite g.I]
    (hker : (kernel g.π).IsFiniteType) :
    ∃ q : QuasicoherentData.{max u₁ v₁} (M.over U), q.IsFinitePresentation := by
  obtain ⟨τ, hτ⟩ := hker.exists_localGeneratorsData
  have : ∀ k, Finite (τ.generators k).I := fun k ↦ (hτ.isFiniteType k).finite
  let q : QuasicoherentData.{max u₁ v₁} (M.over U) :=
    { I := τ.I
      X := τ.X
      coversTop := τ.coversTop
      presentation := fun k ↦ overPresentation M U (τ.X k) g (τ.generators k) }
  exact ⟨q, ⟨fun k ↦ overPresentation_isFinite M U (τ.X k) g (τ.generators k)⟩⟩

end GeneralSite

variable {X : Type u} [TopologicalSpace X] {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- A coherent sheaf of modules on a ringed space is of finite presentation. -/
@[stacks 01BW "(1)", ega "0 5.3.2"]
theorem isFinitePresentation_of_isCoherent (M : SheafOfModules.{u} R)
    [M.IsCoherent] : M.IsFinitePresentation := by
  obtain ⟨σ, hσ⟩ :=
    (SheafOfModules.IsCoherent.isFiniteType (M := M)).exists_localGeneratorsData
  have hQ : ∀ i, ∃ q : QuasicoherentData.{u, u, u, u} (M.over (σ.X i)),
      q.IsFinitePresentation := by
    intro i
    have hfin : Finite (σ.generators i).I := (hσ.isFiniteType i).finite
    exact exists_quasicoherentData_isFinitePresentation_over M (σ.X i)
      (σ.generators i) (SheafOfModules.IsCoherent.kernel_isFiniteType (σ.X i) _ hfin _)
  choose D hD using hQ
  constructor
  exact ⟨QuasicoherentData.bind M σ.X σ.coversTop D,
    QuasicoherentData.bind_isFinitePresentation M σ.X σ.coversTop D⟩

/-- A sheaf of modules of finite presentation on a ringed space is quasi-coherent. -/
@[stacks 01BW "(2)"]
theorem isQuasicoherent_of_isFinitePresentation (M : SheafOfModules.{u} R)
    [M.IsFinitePresentation] : M.IsQuasicoherent :=
  inferInstance

/-- A coherent sheaf of modules on a ringed space is quasi-coherent. -/
theorem isQuasicoherent_of_isCoherent (M : SheafOfModules.{u} R)
    [M.IsCoherent] : M.IsQuasicoherent :=
  have := isFinitePresentation_of_isCoherent M
  inferInstance

end SheafOfModules
