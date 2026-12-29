/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentHomColimitOverComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleTopos
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.TwoFibreProductAlgebraicStack
public import Preliminaries.Categories.TwoFibreProduct.OverDiagonalBaseChange
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# Morphisms from ideal-power multiples over the complement of a closed subspace

Let `X` be an algebraic space over a scheme `S`, let `ℐ ⊆ 𝒪_X` be a quasi-coherent sheaf of
ideals, let `Z = V(ℐ)` be the closed subspace it cuts out and let `U = X ∖ Z`.  For `𝒪_X`-modules
`𝒢` and `ℱ` this file constructs the canonical map

`colim_n Hom_{𝒪_X}(ℐⁿ 𝒢, ℱ) ⟶ Hom_{𝒪_U}(𝒢|_U, ℱ|_U)`

and identifies it on each leg of the colimit.

The open subspace `U` is taken to be the one cut out by the unit locus of `ℐ`, which is the
complement of the closed subspace of [Stacks, Tag 03MB] by
`AlgebraicGeometry.Space.openComplement_eq_openSubspaceOfPoints_idealUnitLocus`; taking the unit
locus as the primitive avoids choosing the closed subspace out of an existence statement.
Restriction to `U` is the étale restriction of `𝒪_X`-modules along the open immersion
`j : U ⟶ X`, which on an étale chart of `U` is the identity on sections.

## Main definitions

* `AlgebraicGeometry.Space.idealComplement` is the open subspace `U = X ∖ V(ℐ)`, with
  `AlgebraicGeometry.Space.idealComplementι` the open immersion `j : U ⟶ X`.
* `AlgebraicGeometry.Space.restrictToIdealComplement` is restriction of modules to `U`.
* `AlgebraicGeometry.Space.idealPowRestrictIso` is the isomorphism `(ℐⁿ 𝒢)|_U ≅ 𝒢|_U`.
* `AlgebraicGeometry.Space.homSystem` is the direct system `n ↦ Hom_{𝒪_X}(ℐⁿ 𝒢, ℱ)` and
  `AlgebraicGeometry.Space.homRestrict` the morphism `𝒢|_U ⟶ ℱ|_U` attached to a morphism
  `ℐⁿ 𝒢 ⟶ ℱ`.

## Main results

* `AlgebraicGeometry.Space.idealPowSubmodule_obj_pc_eq_top`: over an étale chart of `U` the
  submodule `ℐⁿ 𝒢` is all of `𝒢`, because the charts on which `ℐ` is the whole structure sheaf
  cover such a chart.  This is what makes `idealPowRestrictIso` an isomorphism.

## Implementation notes

**No comparison isomorphism is needed for the second display.**  Étale restriction of modules is
restriction along postcomposition of charts with `j`, with the identity change of scalars, and
postcomposition leaves the underlying scheme of a chart — hence its ring of regular functions —
unchanged.  So `𝒪_X|_U` and `𝒪_U` are not merely isomorphic but *equal*, and
`AlgebraicGeometry.Space.restrictToIdealComplement_unit_eq` holds by `rfl`.  The second display
is therefore the first display at `𝒢 = 𝒪_X` composed with `SheafOfModules.unitHomEquiv`, and
nothing has to be transported: a reader looking for the comparison map between `𝒪_X|_U` and
`𝒪_U` should not build one.

No `@[stacks 07UM]` attribute is placed here: Tag 07UM asserts that the canonical maps
constructed below are *bijective*, and only their construction and the identification of their
legs are proved here.  The attribute sits on the two statements of
`StacksFrontier/AlgebraicGeometry/Spaces/CoherentHomColimitBijective.lean` —
`AlgebraicGeometry.Space.canonicalMapToHomRestrict_bijective` for the first display and
`AlgebraicGeometry.Space.canonicalMapToSections_bijective` for the "in particular" display, the
bijectivity of `AlgebraicGeometry.Space.canonicalMapToSections` below.

## References

* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS) (I : IdealSheaves B S hS X.1 X.2)

/-! ### The open complement `U = X ∖ V(ℐ)` -/

/-- `U = X ∖ V(ℐ)`, as a subfunctor of `X`: the open subspace cut out by the unit locus of the
sheaf of ideals. -/
def idealComplementSubfunctor : Subfunctor X.1 :=
  openSubspaceOfPoints B S hS X.1 (idealUnitLocus B S hS X I)

/-- The complement of `V(ℐ)` is an open subspace of `X`. -/
theorem isOpenSubspace_idealComplementSubfunctor :
    IsOpenSubspace B S hS (idealComplementSubfunctor B S hS X I) :=
  isOpenSubspace_openSubspaceOfPoints B S hS X.2 _ (isOpen_idealUnitLocus B S hS X I)

/-- `U = X ∖ V(ℐ)` as an algebraic space over `S`. -/
def idealComplement : AlgebraicSpaces B S hS :=
  ⟨(idealComplementSubfunctor B S hS X I).toFunctor,
    (isOpenSubspace_idealComplementSubfunctor B S hS X I).1⟩

/-- The open immersion `j : U ⟶ X` of the complement of `V(ℐ)`. -/
def idealComplementι : idealComplement B S hS X I ⟶ X :=
  ObjectProperty.homMk (idealComplementSubfunctor B S hS X I).ι

/-- The inclusion of the complement of `V(ℐ)` is étale, being an open immersion. -/
theorem isEtale_idealComplementι :
    IsEtale B S hS (idealComplementι B S hS X I).hom :=
  Space.isEtale_of_isOpenImmersion B S hS
    (isOpenSubspace_idealComplementSubfunctor B S hS X I).2

/-- Restriction of `𝒪_X`-modules to `U = X ∖ V(ℐ)`, along the open immersion `j : U ⟶ X`. -/
def restrictToIdealComplement :
    Modules.{u, u} B S hS X.1 X.2 ⥤
      Modules.{u, u} B S hS (idealComplement B S hS X I).1
        (idealComplement B S hS X I).2 :=
  etaleModulePullback B S hS (idealComplementι B S hS X I)
    (isEtale_idealComplementι B S hS X I)

/-- The chart of `X` obtained from a chart of `U` by composing with `j : U ⟶ X`. -/
abbrev pc (V : SmallEtale B S hS (idealComplement B S hS X I).1) :
    SmallEtale B S hS X.1 :=
  (smallEtalePostcomp B S hS (idealComplementι B S hS X I)
    (isEtale_idealComplementι B S hS X I)).obj V

/-! ### `ℐⁿ 𝒢` and `𝒢` agree over `U` -/

/-- A point of an étale chart of `U = X ∖ V(ℐ)`, pushed into `X`, lies in the unit locus of
`ℐ`. -/
private theorem mem_idealUnitLocus_pc
    (V : SmallEtale B S hS (idealComplement B S hS X I).1)
    (y : points B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (pc B S hS X I V)))) :
    pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (pc B S hS X I V)))
        (pc B S hS X I V).1.hom y ∈ idealUnitLocus B S hS X I := by
  have h2 : pointsMap B S hS (idealComplement B S hS X I).1
      (idealComplementι B S hS X I).hom
      (pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS (idealComplement B S hS X I).1).obj V))
        V.1.hom y) ∈ idealUnitLocus B S hS X I :=
    (range_pointsMap_ι_openSubspaceOfPoints B S hS (F := X.1)
      (idealUnitLocus B S hS X I)).le ⟨_, rfl⟩
  change pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS (idealComplement B S hS X I).1).obj V))
      (V.1.hom ≫ (idealComplementι B S hS X I).hom) y ∈ idealUnitLocus B S hS X I
  rw [pointsMap_comp]
  exact h2

/-- The charts on which `ℐ` is the whole structure sheaf cover an étale chart of
`U = X ∖ V(ℐ)`. -/
private theorem unitSieve_mem_topology
    (V : SmallEtale B S hS (idealComplement B S hS X I).1) :
    unitSieve B S hS X I (pc B S hS X I V) ∈
      SmallEtale.topology B S hS X.1 (pc B S hS X I V) := by
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro x
  obtain ⟨y, hy⟩ := surjective_pointsToScheme B S hS
    ((SmallEtale.toOver B S hS X.1).obj (pc B S hS X I V)) x
  obtain ⟨W, g, hW, w, hw⟩ := (mem_idealUnitLocus_iff_exists_over B S hS X I
    (pc B S hS X I V) y).1 (mem_idealUnitLocus_pc B S hS X I V y)
  refine ⟨W, g, hW, pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj W) w, ?_⟩
  rw [← pointsToScheme_pointsMap_yoneda, hw]
  exact hy

/-- Over a chart on which `ℐ` is the whole structure sheaf, every section of `𝒢` is a section of
`ℐⁿ 𝒢`: the unit ideal already generates there. -/
private theorem map_mem_idealPowSubmodule_of_eq_top (n : ℕ)
    (G : Modules.{u, u} B S hS X.1 X.2) {W₀ Y : SmallEtale B S hS X.1} (g : Y ⟶ W₀)
    (hY : I.obj (op Y) = ⊤) (z : G.val.obj (op W₀)) :
    G.val.map g.op z ∈ (idealPowSubmodule I n G).obj (op Y) := by
  have hring : DCAG.Sites.ringSectionIdeal I (op Y) = ⊤ := hY
  have hle := DCAG.Sites.pow_smul_le_idealPowSmul (M := G) I n ⊤ (op Y)
  rw [hring, Ideal.top_pow, Submodule.top_smul] at hle
  exact hle (mem_top_submodule_obj B S hS X.1 X.2 G (W := op Y) (G.val.map g.op z))

/-- **Over an étale chart of `U = X ∖ V(ℐ)` the submodule `ℐⁿ 𝒢` is all of `𝒢`.** -/
theorem idealPowSubmodule_obj_pc_eq_top (n : ℕ) (G : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS (idealComplement B S hS X I).1) :
    (idealPowSubmodule I n G).obj (op (pc B S hS X I V)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => (idealPowSubmodule I n G).isSheaf z ?_
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    (unitSieve_mem_topology B S hS X I V)
  intro Y g hg
  exact map_mem_idealPowSubmodule_of_eq_top B S hS X I n G g hg z

/-- Every section of `𝒢` over an étale chart of `U = X ∖ V(ℐ)` lies in `ℐⁿ 𝒢`. -/
theorem mem_idealPowSubmodule_pc (n : ℕ) (G : Modules.{u, u} B S hS X.1 X.2)
    (V : SmallEtale B S hS (idealComplement B S hS X I).1)
    (z : G.val.obj (op (pc B S hS X I V))) :
    z ∈ (idealPowSubmodule I n G).obj (op (pc B S hS X I V)) := by
  rw [idealPowSubmodule_obj_pc_eq_top B S hS X I n G V]
  exact Submodule.mem_top

/-- The restriction to `U` of the inclusion `ℐⁿ 𝒢 ⟶ 𝒢` is bijective on sections. -/
theorem bijective_restrictToIdealComplement_map_idealPowModuleι (n : ℕ)
    (G : Modules.{u, u} B S hS X.1 X.2)
    (V : (SmallEtale B S hS (idealComplement B S hS X I).1)ᵒᵖ) :
    Function.Bijective
      ((((restrictToIdealComplement B S hS X I).map
        (idealPowModuleι I n G)).val.app V).hom) :=
  ⟨fun _ _ hab => Subtype.ext hab,
    fun z => ⟨⟨z, mem_idealPowSubmodule_pc B S hS X I n G V.unop z⟩, rfl⟩⟩

/-- The restriction to `U` of the inclusion `ℐⁿ 𝒢 ⟶ 𝒢` is an isomorphism. -/
instance isIso_restrictToIdealComplement_map_idealPowModuleι (n : ℕ)
    (G : Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((restrictToIdealComplement B S hS X I).map (idealPowModuleι I n G)) := by
  have hall : ∀ V, IsIso (((SheafOfModules.forget
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (idealComplement B S hS X I).1
          (idealComplement B S hS X I).2).O)) ⋙ PresheafOfModules.toPresheaf _).map
      ((restrictToIdealComplement B S hS X I).map (idealPowModuleι I n G))).app V) := by
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_restrictToIdealComplement_map_idealPowModuleι B S hS X I n G V
  have : IsIso ((SheafOfModules.forget
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (idealComplement B S hS X I).1
          (idealComplement B S hS X I).2).O)) ⋙ PresheafOfModules.toPresheaf _).map
      ((restrictToIdealComplement B S hS X I).map (idealPowModuleι I n G))) :=
    NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _)

/-- **`(ℐⁿ 𝒢)|_U ≅ 𝒢|_U`**: away from `V(ℐ)` the unit ideal already generates, so `ℐⁿ 𝒢` is all
of `𝒢` there. -/
def idealPowRestrictIso (n : ℕ) (G : Modules.{u, u} B S hS X.1 X.2) :
    (restrictToIdealComplement B S hS X I).obj (idealPowModule I n G) ≅
      (restrictToIdealComplement B S hS X I).obj G :=
  asIso ((restrictToIdealComplement B S hS X I).map (idealPowModuleι I n G))

/-- The isomorphism `(ℐⁿ 𝒢)|_U ≅ 𝒢|_U` is the restriction of the inclusion of `ℐⁿ 𝒢` in `𝒢`. -/
@[simp] theorem idealPowRestrictIso_hom (n : ℕ) (G : Modules.{u, u} B S hS X.1 X.2) :
    (idealPowRestrictIso B S hS X I n G).hom =
      (restrictToIdealComplement B S hS X I).map (idealPowModuleι I n G) := rfl

/-! ### The direct system `n ↦ Hom_{𝒪_X}(ℐⁿ 𝒢, ℱ)` and the canonical map -/

/-- The morphism `𝒢|_U ⟶ ℱ|_U` attached to a morphism `φ : ℐⁿ 𝒢 ⟶ ℱ`: the inverse of
`(ℐⁿ 𝒢)|_U ≅ 𝒢|_U` followed by the restriction of `φ`. -/
def homRestrict {G F : Modules.{u, u} B S hS X.1 X.2} {n : ℕ}
    (φ : idealPowModule I n G ⟶ F) :
    (restrictToIdealComplement B S hS X I).obj G ⟶
      (restrictToIdealComplement B S hS X I).obj F :=
  (idealPowRestrictIso B S hS X I n G).inv ≫ (restrictToIdealComplement B S hS X I).map φ

end AlgebraicGeometry.Space

end
