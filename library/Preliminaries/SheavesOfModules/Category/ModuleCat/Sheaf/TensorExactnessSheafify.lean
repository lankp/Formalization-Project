/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorExactnessSheafify.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import Preliminaries.Tags.StacksAttribute

/-!
# Kernels of epimorphisms onto modules of finite presentation

## Main definitions

* `DCAG.SheafOfModules.LocalKernel.bindLocalGeneratorsData`: Local generators of `M` from those of
  its restrictions to the members of a covering.

## Main results

* `DCAG.SheafOfModules.LocalKernel.isFiniteType_of_coversTop`: a module is of finite type if its
  restrictions to the members of a covering are.
* `DCAG.SheafOfModules.LocalKernel.kernel_isFiniteType_of_epi_from_finiteType`: the kernel of an
  epimorphism from a module of finite type onto one of finite presentation is of finite type.
* `DCAG.SheafOfModules.LocalKernel.kernel_isFiniteType_of_epi_from_finite_free`: the kernel of an
  epimorphism from a finite free module onto one of finite presentation is of finite type.

## References

* [Stacks Project, Tag 01BP](https://stacks.math.columbia.edu/tag/01BP)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules

universe u v₁ u₁

namespace DCAG.SheafOfModules.LocalKernel

section Restrict

variable {C : Type u₁} [Category.{v₁} C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (V W : C) (f : W ⟶ V), PreservesColimitsOfSize.{u, u} (overMap.{u} R f)]

/-- The restriction of a presentation along `W ⟶ V`. -/
noncomputable def presentationOver {M : SheafOfModules.{u} R} {V W : C} (f : W ⟶ V)
    (P : (M.over V).Presentation) : (M.over W).Presentation :=
  (P.map (overMap R f) (overMapUnitIso f).symm).ofIsIso ((overFunctorMap R f).app M).hom

/-- The restriction of a finite presentation is finite. -/
instance presentationOver_isFinite {M : SheafOfModules.{u} R} {V W : C} (f : W ⟶ V)
    (P : (M.over V).Presentation) [P.IsFinite] : (presentationOver f P).IsFinite := by
  have h₁ : ((P.map (overMap R f) (overMapUnitIso f).symm)).IsFinite := by
    constructor
    · exact ⟨by simpa using (inferInstance : Finite P.generators.I)⟩
    · exact ⟨by simpa using (inferInstance : Finite P.relations.I)⟩
  exact inferInstanceAs (Presentation.IsFinite (Presentation.ofIsIso _ _))

/-- The restriction of generating sections along `W ⟶ V`. -/
noncomputable def generatingSectionsOver {M : SheafOfModules.{u} R} {V W : C} (f : W ⟶ V)
    (gs : (M.over V).GeneratingSections) : (M.over W).GeneratingSections :=
  (gs.map (overMap R f) (overMapUnitIso f).symm).ofEpi ((overFunctorMap R f).app M).hom

/-- The restriction of finitely many generating sections is finite. -/
instance generatingSectionsOver_isFiniteType {M : SheafOfModules.{u} R} {V W : C} (f : W ⟶ V)
    (gs : (M.over V).GeneratingSections) [gs.IsFiniteType] :
    (generatingSectionsOver f gs).IsFiniteType :=
  inferInstanceAs (GeneratingSections.IsFiniteType (GeneratingSections.ofEpi _ _))

end Restrict

section Bind

variable {C : Type u₁} [Category.{v₁} C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (X : C) (Z : Over X), HasSheafify ((J.over X).over Z) AddCommGrpCat.{u}]
  [∀ (X : C) (Z : Over X), ((J.over X).over Z).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Generating sections of a module restricted twice, as generating sections of its restriction to
the smaller object. -/
noncomputable def generatingSectionsIteratedSlice {M : SheafOfModules.{u} R} {W : C}
    (Z : Over W) (s : ((M.over W).over Z).GeneratingSections) :
    (M.over Z.left).GeneratingSections :=
  letI e := pushforwardPushforwardEquivalence (Over.iteratedSliceEquiv Z)
    (S := (R.over W).over Z) (R := R.over Z.left) (𝟙 _) (𝟙 _)
    (by ext : 2; exact R.1.map_id _) (by ext : 2; exact R.1.map_id _)
  (s.map e.inverse (.refl _)).ofEpi
    (e.fullyFaithfulFunctor.preimageIso
      (by exact e.counitIso.app ((M.over W).over Z))).hom

/-- The generating sections `generatingSectionsIteratedSlice` are finite if the given ones are. -/
instance generatingSectionsIteratedSlice_isFiniteType {M : SheafOfModules.{u} R} {W : C}
    (Z : Over W) (s : ((M.over W).over Z).GeneratingSections) [s.IsFiniteType] :
    (generatingSectionsIteratedSlice Z s).IsFiniteType :=
  ⟨inferInstanceAs (Finite s.I)⟩

/-- Local generators of `M` from those of its restrictions to the members of a covering. -/
noncomputable def bindLocalGeneratorsData (M : SheafOfModules.{u} R) {I : Type u₁}
    (Xc : I → C) (hX : J.CoversTop Xc)
    (D : Π i, (M.over (Xc i)).LocalGeneratorsData.{max u₁ v₁}) :
    M.LocalGeneratorsData.{max u₁ v₁} where
  I := (i : I) × (D i).I
  X ij := ((D ij.1).X ij.2).left
  coversTop := hX.over (fun i ↦ (D i).coversTop)
  generators ij := generatingSectionsIteratedSlice _ ((D ij.1).generators ij.2)

/-- The local generators `bindLocalGeneratorsData` are of finite type if the given ones are. -/
instance bindLocalGeneratorsData_isFiniteType (M : SheafOfModules.{u} R) {I : Type u₁}
    (Xc : I → C) (hX : J.CoversTop Xc)
    (D : Π i, (M.over (Xc i)).LocalGeneratorsData.{max u₁ v₁})
    [hD : ∀ i, (D i).IsFiniteType] :
    (bindLocalGeneratorsData M Xc hX D).IsFiniteType where
  isFiniteType ij :=
    have := (hD ij.1).isFiniteType ij.2
    ⟨inferInstanceAs (Finite ((D ij.1).generators ij.2).I)⟩

/-- Local generators of finite type stay so in a smaller universe. -/
instance shrink_isFiniteType {M : SheafOfModules.{u} R}
    (q : M.LocalGeneratorsData.{max u₁ v₁}) [hq : q.IsFiniteType] :
    (q.shrink).IsFiniteType where
  isFiniteType _ := hq.isFiniteType _

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A module is of finite type if its restrictions to the members of a covering are. -/
theorem isFiniteType_of_coversTop (M : SheafOfModules.{u} R) {I : Type u₁}
    (Xc : I → C) (hX : J.CoversTop Xc) (h : ∀ i, (M.over (Xc i)).IsFiniteType) :
    M.IsFiniteType := by
  choose D hD using fun i ↦ (h i).exists_localGeneratorsData
  exact ⟨⟨(bindLocalGeneratorsData M Xc hX D).shrink,
    have : ∀ i, (D i).IsFiniteType := hD
    inferInstance⟩⟩

end Bind

section Main

variable {C : Type u₁} [Category.{v₁} C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (X : C) (Z : Over X), HasSheafify ((J.over X).over Z) AddCommGrpCat.{u}]
  [∀ (X : C) (Z : Over X), ((J.over X).over Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : C, PreservesColimitsOfSize.{u, u} (overFunctor.{u} R V)]
  [∀ (V : C) (Z : Over V), PreservesColimitsOfSize.{u, u} (overFunctor.{u} (R.over V) Z)]
  [∀ (V W : C) (f : W ⟶ V), PreservesColimitsOfSize.{u, u} (overMap.{u} R f)]

omit [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (X : C) (Z : Over X), HasSheafify ((J.over X).over Z) AddCommGrpCat.{u}]
  [∀ (X : C) (Z : Over X), ((J.over X).over Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ (V : C) (Z : Over V), PreservesColimitsOfSize.{u, u} (overFunctor.{u} (R.over V) Z)]
  [∀ (V W : C) (f : W ⟶ V), PreservesColimitsOfSize.{u, u} (overMap.{u} R f)] in
/-- The restriction of an epimorphism is an epimorphism. -/
theorem over_epi {M N : SheafOfModules.{u} R} (p : M ⟶ N) [Epi p] (V : C) :
    Epi (p.over V) := by
  have : PreservesColimitsOfSize.{0, 0} (overFunctor.{u} R V) :=
    preservesColimitsOfSize_shrink _
  have h : (overFunctor.{u} R V).PreservesEpimorphisms := by
    have : PreservesColimitsOfShape WalkingSpan (overFunctor.{u} R V) := inferInstance
    infer_instance
  exact h.preserves p

/-- A finite free module is of finite type. -/
instance isFiniteType_free (I : Type u) [Finite I] :
    (free I : SheafOfModules.{u} R).IsFiniteType :=
  ⟨⟨FiniteTypeKernel.localGeneratorsDataOfGeneratingSections
      (free.generatingSections (R := R) I),
    ⟨fun _ ↦ ⟨inferInstanceAs (Finite I)⟩⟩⟩⟩

omit [∀ (V W : C) (f : W ⟶ V), PreservesColimitsOfSize.{u, u} (overMap.{u} R f)] in
/-- If the target has a finite presentation over `V` and the source finitely many generators, then
the kernel of an epimorphism is of finite type over `V`. -/
theorem isFiniteType_kernel_over {F G : SheafOfModules.{u} R} (θ : G ⟶ F) [Epi θ] (V : C)
    (P : (F.over V).Presentation) [P.IsFinite]
    (gs : (G.over V).GeneratingSections) [gs.IsFiniteType] :
    ((kernel θ).over V).IsFiniteType := by
  have : Epi (θ.over V) := over_epi θ V
  have := FiniteTypeKernel.isFiniteType_kernel_of_presentation P gs (θ.over V)
  exact DCAG.SheafOfModules.isFiniteType_of_epi
    (PreservesKernel.iso (overFunctor R V) θ).inv this

/-- The kernel of an epimorphism from a module of finite type onto one of finite presentation is of
finite type. -/
@[stacks 01BP "part (2)"]
instance kernel_isFiniteType_of_epi_from_finiteType {F G : SheafOfModules.{u} R}
    [F.IsFinitePresentation] [G.IsFiniteType] (theta : G ⟶ F) [Epi theta] :
    (kernel theta).IsFiniteType := by
  obtain ⟨q, hq⟩ := IsFinitePresentation.exists_quasicoherentData F
  obtain ⟨σ, hσ⟩ := IsFiniteType.exists_localGeneratorsData G
  refine isFiniteType_of_coversTop _
    (Subtype.val : { V : C // ((kernel theta).over V).IsFiniteType } → C) ?_ fun i ↦ i.2
  intro Y
  refine J.superset_covering ?_
    (J.intersection_covering (q.coversTop Y) (σ.coversTop Y))
  rintro V g ⟨hg₁, hg₂⟩
  obtain ⟨i, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff _ g).1 hg₁
  obtain ⟨j, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff _ g).1 hg₂
  have := hq.isFinite_presentation i
  have := hσ.isFiniteType j
  exact (Sieve.mem_ofObjects_iff _ g).2
    ⟨⟨V, isFiniteType_kernel_over theta V (presentationOver a (q.presentation i))
      (generatingSectionsOver b (σ.generators j))⟩, ⟨𝟙 V⟩⟩

/-- The kernel of an epimorphism from a finite free module onto one of finite presentation is of
finite type. -/
instance kernel_isFiniteType_of_epi_from_finite_free {I : Type u} [Finite I]
    {F : SheafOfModules.{u} R} [F.IsFinitePresentation] (psi : free I ⟶ F) [Epi psi] :
    (kernel psi).IsFiniteType :=
  kernel_isFiniteType_of_epi_from_finiteType psi

end Main

end DCAG.SheafOfModules.LocalKernel

end
