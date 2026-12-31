/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionModuleEssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RegularSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionKerIdealFibre
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImageUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionAnnihilatedModuleSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackGeometricFibre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleStalkConservative
public import Preliminaries.ModulesOnSites.ExtendScalarsAlongSurjection
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The essential image of the direct image of modules

Let `i : Z ⟶ X` be a closed immersion of algebraic spaces with ideal `ℐ`. An `𝒪_X`-module is
isomorphic to a direct image along `i` if and only if `ℐ` annihilates it.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
* [Stacks Project, Tag 08AM](https://stacks.math.columbia.edu/tag/08AM)
* [Stacks Project, Tag 08M0](https://stacks.math.columbia.edu/tag/08M0)
* [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 08LU](https://stacks.math.columbia.edu/tag/08LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ v₂ u₁ u₂ u

namespace DCAG

/-- Let `L` be left adjoint to `R`. If the counit is an isomorphism at `L.obj A`, then `L` maps the
unit at `A` to an isomorphism. -/
theorem isIso_leftAdjoint_map_unit_app {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (A : C)
    (h : IsIso (adj.counit.app (L.obj A))) : IsIso (L.map (adj.unit.app A)) := by
  have := h
  have hid : IsIso (𝟙 (L.obj A)) := inferInstance
  have hcomp : IsIso (L.map (adj.unit.app A) ≫ adj.counit.app (L.obj A)) :=
    (adj.left_triangle_components A) ▸ hid
  exact IsIso.of_isIso_comp_right _ (adj.counit.app (L.obj A))

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Unconditional

variable {Z X : AlgebraicSpaces B S hS}

/-- Let `i : Z ⟶ X` be a closed immersion of algebraic spaces and `M` an `𝒪_X`-module. The inverse
image along `i` of the unit `M ⟶ i_*i^*M` is an isomorphism. -/
theorem isIso_modulePullback_map_modulePullbackAdjunction_unit (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (M : Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((modulePullback B S hS i).map ((modulePullbackAdjunction B S hS i).unit.app M)) :=
  DCAG.isIso_leftAdjoint_map_unit_app (modulePullbackAdjunction B S hS i) M
    (isIso_modulePullbackAdjunction_counit B S hS i hi ((modulePullback B S hS i).obj M))

/-- `CategoryTheory.Functor.map_isIso` with the isomorphism as an explicit hypothesis, for morphisms
of modules whose types agree only after unfolding. -/
private theorem isIso_map_of_isIso {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y : C}
    {f : X ⟶ Y} (_ : IsIso f) : IsIso (F.map f) := F.map_isIso f

/-- Let `M` be an `𝒪_X`-module that the ideal of `Z` annihilates. The unit `M ⟶ i_*i^*M` is an
isomorphism on the stalk at the image of a geometric point of `Z`. -/
theorem isIso_sheafModuleFiber_map_unit_of_mem_range (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : AnnihilatedByKerIdeal B S hS i M) (z : GeometricPoint B S hS Z.1) :
    IsIso ((DCAG.sheafModuleFiber
      (etaleSitePoint B S hS X.1 (geometricPointMap i.hom z) X.2)
      (structureRingSheaf B S hS X)).map ((modulePullbackAdjunction B S hS i).unit.app M)) := by
  have htgt : IsIso ((ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS i z)).map
      ((DCAG.sheafModuleFiberOfCommRing
        (etaleSitePoint B S hS X.1 (geometricPointMap i.hom z) X.2)
        (smallEtaleRingedTopos B S hS X).O).map
          ((modulePullbackAdjunction B S hS i).unit.app M))) :=
    have h : IsIso ((DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS Z.1 z Z.2)
        (smallEtaleRingedTopos B S hS Z).O).map
          ((modulePullback B S hS i).map ((modulePullbackAdjunction B S hS i).unit.app M))) :=
      isIso_map_of_isIso _ (isIso_modulePullback_map_modulePullbackAdjunction_unit B S hS i hi M)
    (NatIso.isIso_map_iff (modulePullbackFiberIso B S hS i z)
      ((modulePullbackAdjunction B S hS i).unit.app M)).1 h
  refine isIso_sheafModuleFiber_map_of_isIso_moduleStalkFunctor_map B S hS _ _ ?_
  refine DCAG.ModuleCat.isIso_of_isIso_extendScalars_map
    (smallEtaleStalkPullbackRingMap B S hS i z)
    (surjective_smallEtaleStalkPullbackRingMap_of_isClosedImmersion B S hS i z hi) _
    (fun a ha m ↦ smul_eq_zero_of_mem_ker_smallEtaleStalkPullbackRingMap B S hS i hi z M hM
      a ha m)
    (fun a ha n ↦ smul_eq_zero_of_mem_ker_smallEtaleStalkPullbackRingMap B S hS i hi z
      ((modulePushforward B S hS i).obj ((modulePullback B S hS i).obj M))
      (annihilatedByKerIdeal_modulePushforward B S hS i ((modulePullback B S hS i).obj M))
      a ha n) htgt

/-- Every `𝒪_X`-module that the ideal of `Z` annihilates is isomorphic to a direct image along the
closed immersion `i : Z ⟶ X`. -/
theorem essImage_modulePushforward_of_annihilatedByKerIdeal (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (M : Modules.{u, u} B S hS X.1 X.2)
    (hM : AnnihilatedByKerIdeal B S hS i M) :
    (modulePushforward B S hS i).essImage M := by
  refine (essImage_modulePushforward_iff_isIso_modulePullbackAdjunction_unit B S hS i hi M).2 ?_
  refine isIso_of_isIso_geometricModuleStalk B S hS X.1 X.2 (structureRingSheaf B S hS X)
    ((modulePullbackAdjunction B S hS i).unit.app M) fun x ↦ ?_
  by_cases hx : x.image ∈ Set.range (pointsMap B S hS Z.1 i.hom)
  · obtain ⟨z, rfl⟩ := exists_geometricPoint_map_eq_of_mem_range B S hS i hi x hx
    exact isIso_sheafModuleFiber_map_unit_of_mem_range B S hS i hi M hM z
  · have h (N : Modules.{u, u} B S hS X.1 X.2) (hN : AnnihilatedByKerIdeal B S hS i N) :
        Limits.IsZero ((geometricModuleStalkFunctor B S hS X.1 X.2
          (structureRingSheaf B S hS X) x).obj N) :=
      have := subsingleton_sheafModuleFiber_of_annihilatedByKerIdeal_of_notMem B S hS i hi N hN x hx
      ModuleCat.isZero_of_subsingleton _
    exact Limits.IsZero.isIso (h M hM) (h _ (annihilatedByKerIdeal_modulePushforward B S hS i
      ((modulePullback B S hS i).obj M))) _

/-- Let `i : Z ⟶ X` be a closed immersion of algebraic spaces with ideal `ℐ`. An `𝒪_X`-module is
isomorphic to a direct image along `i` if and only if `ℐ` annihilates it. -/
@[stacks 08KS "essential image of the direct image: exactly the annihilated modules"]
theorem essImage_modulePushforward_iff (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforward B S hS i).essImage M ↔ AnnihilatedByKerIdeal B S hS i M :=
  ⟨annihilatedByKerIdeal_of_essImage_modulePushforward B S hS i,
    essImage_modulePushforward_of_annihilatedByKerIdeal B S hS i hi M⟩

end Unconditional

end AlgebraicGeometry.Space

end
