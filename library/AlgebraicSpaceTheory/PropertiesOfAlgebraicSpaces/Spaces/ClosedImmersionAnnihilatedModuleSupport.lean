/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionAnnihilatedModuleSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RegularSections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedMinimalSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionDirectImageOffSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleStalkLargeFiber
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Modules annihilated by the ideal of a closed subspace are supported on it

Let `i : Z ⟶ X` be a closed immersion of algebraic spaces, `ℐ` the kernel of `𝒪_X ⟶ i_* 𝒪_Z` and `M`
an `𝒪_X`-module annihilated by `ℐ`.

## Main results

* `AlgebraicGeometry.Space.supportOfSheaf_subset_of_annihilatedByKerIdeal`: the support of `M` lies
  in `Z`.
* `AlgebraicGeometry.Space.subsingleton_geometricModuleStalk_of_annihilatedByKerIdeal_of_notMem`:
  the stalk of `M` at a geometric point outside `Z` is zero.

## References

* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v' u' u v

namespace DCAG.SheafOfModules

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D} {R : Sheaf K RingCat.{w}}

/-- A sheaf of modules has at most one section over `U` if the unit section of the ring maps all
sections over `U` to zero. -/
private theorem subsingleton_obj_of_one_smul_eq_zero (M : SheafOfModules.{w} R) (U : Dᵒᵖ)
    (h : ∀ m : M.val.obj U, (1 : R.obj.obj U) • m = 0) : Subsingleton (M.val.obj U) :=
  ⟨fun m m' ↦ by rw [← one_smul (R.obj.obj U) m, ← one_smul (R.obj.obj U) m', h m, h m']⟩

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- Over a chart with empty preimage in `Z`, the kernel of `𝒪_X ⟶ i_* 𝒪_Z` contains the unit
section. -/
private theorem one_mem_kerIdeal_structureSharp_of_isEmpty (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (V : SmallEtale B S hS X.1)
    (hV : IsEmpty ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Z.1).obj ((smallBaseChange B S hS i hi).obj V)))) :
    (1 : (structureRingSheaf B S hS X).obj.obj (op V)) ∈
      (SheafOfModules.kerIdeal (structureSharp B S hS i)).obj (op V) := by
  have := subsingleton_structureRingSheafDirectImage_of_isEmpty B S hS i hi V hV
  rw [SheafOfModules.mem_kerIdeal, RingHom.mem_ker]
  exact Subsingleton.elim _ _

/-- A module annihilated by the kernel of `𝒪_X ⟶ i_* 𝒪_Z` has at most one section over a chart with
empty preimage in `Z`. -/
theorem subsingleton_sections_of_annihilatedByKerIdeal_of_isEmpty (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : AnnihilatedByKerIdeal B S hS i M) (V : SmallEtale B S hS X.1)
    (hV : IsEmpty ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Z.1).obj ((smallBaseChange B S hS i hi).obj V)))) :
    Subsingleton (M.val.obj (op V)) := by
  have h1 := one_mem_kerIdeal_structureSharp_of_isEmpty B S hS i hi V hV
  exact DCAG.SheafOfModules.subsingleton_obj_of_one_smul_eq_zero M (op V)
    fun m ↦ hM (op V) 1 h1 m

/-- A module annihilated by the kernel of `𝒪_X ⟶ i_* 𝒪_Z` has at most one section over a chart
without points over `Z`. -/
theorem subsingleton_sections_of_annihilatedByKerIdeal_of_chartPreimage_eq_empty (i : Z ⟶ X)
    (hi : yoneda.relativelyRepresentable i.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : AnnihilatedByKerIdeal B S hS i M) (V : SmallEtale B S hS X.1)
    (hV : chartPreimage B S hS i V = ∅) :
    Subsingleton (M.val.obj (op V)) :=
  subsingleton_sections_of_annihilatedByKerIdeal_of_isEmpty B S hS i hi M hM V
    (isEmpty_smallBaseChange_of_disjoint_range B S hS i hi V hV)

attribute [local instance] pointTopology

/-- For a closed immersion `i : Z ⟶ X`, an abelian sheaf with at most one section over every chart
without points over `Z` is supported on `Z`. -/
theorem supportOfSheaf_subset_range_of_subsingleton_sections (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom)
    (F : Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{v})
    (hF : ∀ W : SmallEtale B S hS X.1, chartPreimage B S hS i W = ∅ →
      Subsingleton (F.obj.obj (op W))) :
    supportOfSheaf B S hS X.1 F ⊆ Set.range (pointsMap B S hS Z.1 i.hom) := by
  rw [supportOfSheaf_eq_iUnion_image_supportOfSection B S hS X.1 X.property]
  simp only [Set.iUnion_subset_iff]
  intro V σ y hy
  obtain ⟨v, hv, rfl⟩ := hy
  by_contra hmem
  refine hv ((largestOpenZeroLocus_maximal B S hS X.1 F V σ
    ⟨(chartPreimage B S hS i V)ᶜ, (isClosed_chartPreimage B S hS i hi V).isOpen_compl⟩
    fun W f hf ↦ ?_) hmem)
  have hW : chartPreimage B S hS i W = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun y hy ↦
      hf y (chartPreimage_subset_preimage B S hS i f hy)
  have := hF W hW
  exact Subsingleton.elim _ _

/-- For a closed immersion `i : Z ⟶ X`, a module annihilated by the kernel of `𝒪_X ⟶ i_* 𝒪_Z` is
supported on `Z`. -/
theorem supportOfSheaf_subset_of_annihilatedByKerIdeal (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : AnnihilatedByKerIdeal B S hS i M) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M) ⊆
      Set.range (pointsMap B S hS Z.1 i.hom) :=
  supportOfSheaf_subset_range_of_subsingleton_sections B S hS i hi _ fun W hW ↦
    subsingleton_sections_of_annihilatedByKerIdeal_of_chartPreimage_eq_empty B S hS i hi.rep M
      hM W hW

/-- For a closed immersion `i : Z ⟶ X`, the stalk of a module annihilated by the kernel of
`𝒪_X ⟶ i_* 𝒪_Z` at a geometric point outside `Z` is zero. -/
theorem subsingleton_geometricModuleStalk_of_annihilatedByKerIdeal_of_notMem (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : AnnihilatedByKerIdeal B S hS i M) (x : GeometricPoint B S hS X.1)
    (hx : x.image ∉ Set.range (pointsMap B S hS Z.1 i.hom)) :
    Subsingleton (geometricModuleStalk B S hS X x M) := by
  rw [← not_nontrivial_iff_subsingleton]
  intro hnt
  exact hx (supportOfSheaf_subset_of_annihilatedByKerIdeal B S hS i hi M hM
    ((mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X M x.image).mpr
      ⟨x, rfl, hnt⟩))

/-- For a closed immersion `i : Z ⟶ X`, the fibre of a module annihilated by the kernel of
`𝒪_X ⟶ i_* 𝒪_Z` at the point of the site of a geometric point outside `Z` is zero. -/
theorem subsingleton_sheafModuleFiber_of_annihilatedByKerIdeal_of_notMem (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : AnnihilatedByKerIdeal B S hS i M) (x : GeometricPoint B S hS X.1)
    (hx : x.image ∉ Set.range (pointsMap B S hS Z.1 i.hom)) :
    Subsingleton ((DCAG.sheafModuleFiber (etaleSitePoint B S hS X.1 x X.2)
      (structureRingSheaf B S hS X)).obj M) := by
  have hzero := subsingleton_geometricModuleStalk_of_annihilatedByKerIdeal_of_notMem
    B S hS i hi M hM x hx
  refine ⟨fun c c' ↦ ?_⟩
  refine (DCAG.moduleStalkLargeFiberAddEquiv (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedTopos B S hS X).O M).symm.injective ?_
  refine (geometricModuleStalkAddEquiv B S hS X x M).injective ?_
  exact hzero.elim _ _

end AlgebraicGeometry.Space
