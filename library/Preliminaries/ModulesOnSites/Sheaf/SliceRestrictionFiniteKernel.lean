/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceRestrictionFiniteKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionFinite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Kernels of surjections onto finitely presented sheaves of modules

## References

* [Stacks Project, Tag 082T](https://stacks.math.columbia.edu/tag/082T)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules Opposite

universe u v₁ u₁

namespace DCAG.SheafOfModules.SliceFinite

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A presentation of `(M|_W)|_Z` as one of `M|_Z`. -/
noncomputable def presentationIteratedSlice {M : SheafOfModules.{u} R} {W : C} (Z : Over W)
    [HasSheafify ((J.over W).over Z) AddCommGrpCat.{u}]
    [((J.over W).over Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (P : ((M.over W).over Z).Presentation) :
    (M.over Z.left).Presentation :=
  letI e := pushforwardPushforwardEquivalence (Over.iteratedSliceEquiv Z)
    (S := (R.over W).over Z) (R := R.over Z.left) (𝟙 _) (𝟙 _)
    (by ext : 2; exact R.1.map_id _) (by ext : 2; exact R.1.map_id _)
  (P.map e.inverse (.refl _)).ofIsIso
    (e.fullyFaithfulFunctor.preimageIso
      (by exact e.counitIso.app ((M.over W).over Z))).hom

/-- `presentationIteratedSlice Z P` is finite if `P` is. -/
instance presentationIteratedSlice_isFinite {M : SheafOfModules.{u} R} {W : C} (Z : Over W)
    [HasSheafify ((J.over W).over Z) AddCommGrpCat.{u}]
    [((J.over W).over Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (P : ((M.over W).over Z).Presentation) [P.IsFinite] :
    (presentationIteratedSlice Z P).IsFinite := by
  let e := pushforwardPushforwardEquivalence (Over.iteratedSliceEquiv Z)
    (S := (R.over W).over Z) (R := R.over Z.left) (𝟙 _) (𝟙 _)
    (by ext : 2; exact R.1.map_id _) (by ext : 2; exact R.1.map_id _)
  have : (P.map e.inverse (.refl _)).IsFinite :=
    ⟨⟨inferInstanceAs (Finite P.generators.I)⟩, ⟨inferInstanceAs (Finite P.relations.I)⟩⟩
  exact inferInstanceAs (Presentation.IsFinite (Presentation.ofIsIso _ _))

/-- The presentation of `M|_V` for an object `V` over a member of the covering. -/
noncomputable def presentationOfHomToQuasicoherentData {M : SheafOfModules.{u} R}
    (q : M.QuasicoherentData) [q.IsFinitePresentation] (i : q.I) {V : C} (a : V ⟶ q.X i) :
    (M.over V).Presentation :=
  have _ : ∀ (X : C) (Z : Over X), HasSheafify ((J.over X).over Z) AddCommGrpCat.{u} :=
    fun X Z ↦ hasSheafify_iteratedSlice J X Z
  have _ : ∀ (X : C) (Z : Over X),
      ((J.over X).over Z).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    fun X Z ↦ wEqualsLocallyBijective_iteratedSlice J X Z
  presentationIteratedSlice (Over.mk a) (slicePresentation (q.presentation i) (Over.mk a))

/-- `presentationOfHomToQuasicoherentData q i a` is finite. -/
instance presentationOfHomToQuasicoherentData_isFinite {M : SheafOfModules.{u} R}
    (q : M.QuasicoherentData) [q.IsFinitePresentation] (i : q.I) {V : C} (a : V ⟶ q.X i) :
    (presentationOfHomToQuasicoherentData q i a).IsFinite := by
  have _ : ∀ (X : C) (Z : Over X), HasSheafify ((J.over X).over Z) AddCommGrpCat.{u} :=
    hasSheafify_iteratedSlice J
  have _ : ∀ (X : C) (Z : Over X),
      ((J.over X).over Z).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    wEqualsLocallyBijective_iteratedSlice J
  exact inferInstanceAs (Presentation.IsFinite
    (presentationIteratedSlice (Over.mk a) (slicePresentation (q.presentation i) (Over.mk a))))

/-- The generators of `M|_V` for an object `V` over a member of the covering. -/
noncomputable def generatorsOfHomToLocalGeneratorsData {M : SheafOfModules.{u} R}
    (σ : M.LocalGeneratorsData) (j : σ.I) [(σ.generators j).IsFiniteType] {V : C}
    (b : V ⟶ σ.X j) :
    (M.over V).GeneratingSections :=
  have _ : ∀ (X : C) (Z : Over X), HasSheafify ((J.over X).over Z) AddCommGrpCat.{u} :=
    fun X Z ↦ hasSheafify_iteratedSlice J X Z
  have _ : ∀ (X : C) (Z : Over X),
      ((J.over X).over Z).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    fun X Z ↦ wEqualsLocallyBijective_iteratedSlice J X Z
  LocalKernel.generatingSectionsIteratedSlice (Over.mk b)
    (sliceGenerators (σ.generators j) (Over.mk b))

/-- `generatorsOfHomToLocalGeneratorsData σ j b` is finite. -/
instance generatorsOfHomToLocalGeneratorsData_isFiniteType {M : SheafOfModules.{u} R}
    (σ : M.LocalGeneratorsData) (j : σ.I) [(σ.generators j).IsFiniteType] {V : C}
    (b : V ⟶ σ.X j) :
    (generatorsOfHomToLocalGeneratorsData σ j b).IsFiniteType := by
  have _ : ∀ (X : C) (Z : Over X), HasSheafify ((J.over X).over Z) AddCommGrpCat.{u} :=
    hasSheafify_iteratedSlice J
  have _ : ∀ (X : C) (Z : Over X),
      ((J.over X).over Z).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    wEqualsLocallyBijective_iteratedSlice J
  exact inferInstanceAs (GeneratingSections.IsFiniteType
    (LocalKernel.generatingSectionsIteratedSlice (Over.mk b)
      (sliceGenerators (σ.generators j) (Over.mk b))))

/-- The kernel of a surjection `G ⟶ F` is of finite type over `V`, if `F` has a finite presentation
over `V` and `G` finitely many generators. -/
theorem isFiniteType_kernel_over [∀ (X : C) (Z : Over X),
      HasSheafify ((J.over X).over Z) AddCommGrpCat.{u}]
    [∀ (X : C) (Z : Over X), ((J.over X).over Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F G : SheafOfModules.{u} R} (θ : G ⟶ F) [Epi θ] (V : C)
    (P : (F.over V).Presentation) [P.IsFinite]
    (gs : (G.over V).GeneratingSections) [gs.IsFiniteType] :
    ((kernel θ).over V).IsFiniteType :=
  isFiniteType_of_epi (PreservesKernel.iso (overFunctor R V) θ).inv
    (isFiniteType_kernel_of_presentation P gs (θ.over V))

/-- The kernel of a surjection from a sheaf of modules of finite type to one of finite presentation
is of finite type. -/
@[stacks 082T]
theorem isFiniteType_kernel_of_epi {F G : SheafOfModules.{u} R}
    [F.IsFinitePresentation] [G.IsFiniteType] (theta : G ⟶ F) [Epi theta] :
    (kernel theta).IsFiniteType := by
  have _ : ∀ (X : C) (Z : Over X), HasSheafify ((J.over X).over Z) AddCommGrpCat.{u} :=
    hasSheafify_iteratedSlice J
  have _ : ∀ (X : C) (Z : Over X),
      ((J.over X).over Z).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    wEqualsLocallyBijective_iteratedSlice J
  obtain ⟨q, hq⟩ := IsFinitePresentation.exists_quasicoherentData F
  obtain ⟨σ, hσ⟩ := IsFiniteType.exists_localGeneratorsData G
  refine LocalKernel.isFiniteType_of_coversTop _
    (Subtype.val : { V : C // ((kernel theta).over V).IsFiniteType } → C) ?_ fun i ↦ i.2
  intro Y
  refine J.superset_covering ?_
    (J.intersection_covering (q.coversTop Y) (σ.coversTop Y))
  rintro V g ⟨hg₁, hg₂⟩
  obtain ⟨i, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff _ g).1 hg₁
  obtain ⟨j, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff _ g).1 hg₂
  have := hσ.isFiniteType j
  exact (Sieve.mem_ofObjects_iff _ g).2
    ⟨⟨V, isFiniteType_kernel_over theta V (presentationOfHomToQuasicoherentData q i a)
      (generatorsOfHomToLocalGeneratorsData σ j b)⟩, ⟨𝟙 V⟩⟩

end DCAG.SheafOfModules.SliceFinite
