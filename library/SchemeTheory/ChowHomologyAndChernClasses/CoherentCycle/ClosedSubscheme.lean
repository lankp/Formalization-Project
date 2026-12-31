/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/CoherentCycle/ClosedSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.Order.WithBotTop
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.LocalCohomology.CoherentPushforwardCriterion.ClosedImmersionStalkVanishing
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCoherentImage.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.Reflexive.Basic
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration

/-!
# The multiplicities of the structure sheaf of a closed subscheme

For a closed immersion `i : Z ⟶ X` the stalk of `i_* 𝒪_Z` at `i(z)` is the local ring `𝒪_{Z,z}`. So
the multiplicity of `i_* 𝒪_Z` at the generic point of an irreducible component of `Z` is the
multiplicity of this component.

## Main definitions

* `DCAG.Chow.stalkPushforwardComparison`: the canonical map from the stalk of `i_* M` at `i z` to
  the stalk of `M` at `z`, as a map of abelian groups: the comparison map of
  `TopCat.Presheaf.stalkPushforward`.
* `DCAG.Chow.structureSheafStalkComparison`: the comparison from the stalk of `i_* 𝒪_Z` at `i z` to
  the local ring `𝒪_{Z,z}`: the stalk comparison of the direct image, followed by the identification
  of the stalk of `𝒪_Z` read as a module with the stalk of `𝒪_Z` read as a ring.
* `DCAG.Chow.stalkPushforwardStructureSheafLinearEquiv`: for a closed immersion `i : Z ⟶ X` the
  stalk of `i_* 𝒪_Z` at `i z` is the local ring `𝒪_{Z,z}`, as a module over `𝒪_{X, i z}` by
  restriction of scalars along the stalk map of `i`.

## Main results

* `DCAG.Chow.bijective_stalkPushforwardComparison`: the comparison map is bijective as soon as the
  underlying map of `i` is inducing, a closed immersion for instance.
* `DCAG.Chow.supp_pushforwardStructureSheaf`: off the image of a closed immersion the stalk of a
  direct image vanishes, and on the image it is a local ring.
* `DCAG.Chow.isCoherent_pushforwardStructureSheaf`: `i_* 𝒪_Z` is coherent when `X` is locally
  Noetherian: the structure sheaf of `X` surjects onto it.
* `DCAG.Chow.sheafMultiplicity_pushforwardStructureSheaf`: the multiplicity of `i_* 𝒪_Z` at the
  generic point of an irreducible component of `Z` is the multiplicity of that component in `Z`.

## References

* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 02QY](https://stacks.math.columbia.edu/tag/02QY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

variable {X Z : Scheme.{u}} (i : Z ⟶ X) (M : Z.Modules) (z : Z)

/-- The canonical map from the stalk of `i_* M` at `i z` to the stalk of `M` at `z`, as a map of
abelian groups: the comparison map of `TopCat.Presheaf.stalkPushforward`. -/
def stalkPushforwardComparison :
    ((Scheme.Modules.pushforward i).obj M).presheaf.stalk (i z) → M.presheaf.stalk z :=
  fun s ↦ (TopCat.Presheaf.stalkPushforward Ab.{u} i.base M.val.presheaf z).hom s

/-- The comparison map sends the germ at `i z` of a section of `i_* M` over `U` to the germ at `z`
of the same section, read over `i⁻¹ U`. -/
theorem stalkPushforwardComparison_germ (U : X.Opens) (hU : i z ∈ U)
    (t : Γ((Scheme.Modules.pushforward i).obj M, U)) :
    stalkPushforwardComparison i M z
        ((((Scheme.Modules.pushforward i).obj M).presheaf.germ U (i z) hU).hom t) =
      (M.presheaf.germ (i ⁻¹ᵁ U) z hU).hom t :=
  TopCat.Presheaf.stalkPushforward_germ_apply Ab.{u} i.base M.val.presheaf U z hU t

/-- The comparison map is additive. -/
theorem stalkPushforwardComparison_add (a b) :
    stalkPushforwardComparison i M z (a + b) =
      stalkPushforwardComparison i M z a + stalkPushforwardComparison i M z b :=
  map_add _ a b

/-- The comparison map is semilinear over the stalk map of `i`: a scalar from `𝒪_{X, i z}` acts on
the target through `AlgebraicGeometry.Scheme.Hom.stalkMap`. -/
theorem stalkPushforwardComparison_smul (r : X.presheaf.stalk (i z))
    (s : ((Scheme.Modules.pushforward i).obj M).presheaf.stalk (i z)) :
    stalkPushforwardComparison i M z (r • s) =
      i.stalkMap z r • stalkPushforwardComparison i M z s := by
  let N := (Scheme.Modules.pushforward i).obj M
  obtain ⟨W, hW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.presheaf s
  obtain ⟨U, hUW, hU, a, rfl⟩ := X.presheaf.exists_le_germ_eq r hW
  let t' : Γ(N, U) := N.presheaf.map (homOfLE hUW).op t
  let b : Γ(M, i ⁻¹ᵁ U) := t'
  have ht : N.presheaf.germ W (i z) hW t = N.presheaf.germ U (i z) hU t' :=
    (N.presheaf.germ_res_apply (homOfLE hUW) (i z) hU t).symm
  calc stalkPushforwardComparison i M z
        (X.presheaf.germ U (i z) hU a • N.presheaf.germ W (i z) hW t)
      = stalkPushforwardComparison i M z (N.presheaf.germ U (i z) hU (a • t')) := by
        rw [ht]
        exact congrArg _ (PresheafOfModules.germ_smul N.val (i z) U hU a t').symm
    _ = M.presheaf.germ (i ⁻¹ᵁ U) z hU (i.app U a • b) :=
        stalkPushforwardComparison_germ i M z U hU _
    _ = Z.presheaf.germ (i ⁻¹ᵁ U) z hU (i.app U a) • M.presheaf.germ (i ⁻¹ᵁ U) z hU b :=
        PresheafOfModules.germ_smul M.val z (i ⁻¹ᵁ U) hU (i.app U a) b
    _ = i.stalkMap z (X.presheaf.germ U (i z) hU a) •
          stalkPushforwardComparison i M z (N.presheaf.germ W (i z) hW t) := by
        rw [ht, stalkPushforwardComparison_germ i M z U hU t']
        exact congrArg (· • _) (Scheme.Hom.germ_stalkMap_apply i U z hU a).symm

/-- The comparison map is bijective as soon as the underlying map of `i` is inducing, a closed
immersion for instance. -/
theorem bijective_stalkPushforwardComparison
    (hi : Topology.IsInducing (ConcreteCategory.hom i.base)) :
    Function.Bijective (stalkPushforwardComparison i M z) := by
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab.{u} hi
    M.val.presheaf z
  exact ConcreteCategory.bijective_of_isIso
    (TopCat.Presheaf.stalkPushforward Ab.{u} i.base M.val.presheaf z)

/-- Reading the stalk of `𝒪_Y` as a module and as a ring gives the same abelian group. -/
theorem bijective_unitStalkFun (Y : Scheme.{u}) (y : Y) :
    Function.Bijective (DCAG.Ample.unitStalkFun Y y) :=
  ConcreteCategory.bijective_of_isIso (DCAG.Ample.unitStalkIso Y y).hom

/-- The comparison from the stalk of `i_* 𝒪_Z` at `i z` to the local ring `𝒪_{Z,z}`: the stalk
comparison of the direct image, followed by the identification of the stalk of `𝒪_Z` read as a
module with the stalk of `𝒪_Z` read as a ring. -/
def structureSheafStalkComparison (i : Z ⟶ X) (z : Z) :
    ((Scheme.Modules.pushforward i).obj (Ample.unitModule Z)).presheaf.stalk (i z) →
      Z.presheaf.stalk z :=
  fun s ↦ DCAG.Ample.unitStalkFun Z z
    (stalkPushforwardComparison i (DCAG.Ample.unitModule Z) z s)

/-- The comparison to `𝒪_{Z,z}` turns the action of `𝒪_{X, i z}` into multiplication by the image of
the scalar under the stalk map of `i`. -/
theorem structureSheafStalkComparison_smul (r : X.presheaf.stalk (i z))
    (s : ((Scheme.Modules.pushforward i).obj (Ample.unitModule Z)).presheaf.stalk (i z)) :
    structureSheafStalkComparison i z (r • s) =
      i.stalkMap z r * structureSheafStalkComparison i z s := by
  rw [structureSheafStalkComparison, stalkPushforwardComparison_smul]
  exact DCAG.Ample.unitStalkFun_smul Z z _ _

/-- The comparison to `𝒪_{Z,z}` is bijective when the underlying map of `i` is inducing. -/
theorem bijective_structureSheafStalkComparison
    (hi : Topology.IsInducing (ConcreteCategory.hom i.base)) :
    Function.Bijective (structureSheafStalkComparison i z) :=
  (bijective_unitStalkFun Z z).comp (bijective_stalkPushforwardComparison i _ z hi)

/-- For a closed immersion `i : Z ⟶ X` the stalk of `i_* 𝒪_Z` at `i z` is the local ring `𝒪_{Z,z}`,
as a module over `𝒪_{X, i z}` by restriction of scalars along the stalk map of `i`. -/
def stalkPushforwardStructureSheafLinearEquiv (i : Z ⟶ X) (z : Z)
    (hi : Topology.IsInducing (ConcreteCategory.hom i.base)) :
    letI : Module (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
      Module.compHom (Z.presheaf.stalk z) (i.stalkMap z).hom
    ((Scheme.Modules.pushforward i).obj (Ample.unitModule Z)).presheaf.stalk (i z)
      ≃ₗ[X.presheaf.stalk (i z)] Z.presheaf.stalk z :=
  letI : Module (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
    Module.compHom (Z.presheaf.stalk z) (i.stalkMap z).hom
  { toFun := structureSheafStalkComparison i z
    map_add' := fun a b ↦ by
      simp only [structureSheafStalkComparison, stalkPushforwardComparison_add,
        DCAG.Ample.unitStalkFun_add]
    map_smul' := fun r s ↦ structureSheafStalkComparison_smul i z r s
    invFun := Function.surjInv (bijective_structureSheafStalkComparison i z hi).2
    left_inv := Function.leftInverse_surjInv (bijective_structureSheafStalkComparison i z hi)
    right_inv := Function.rightInverse_surjInv (bijective_structureSheafStalkComparison i z hi).2 }

/-- The length of the stalk of `i_* 𝒪_Z` at `i z` over the local ring of `X` is the length of
`𝒪_{Z,z}` over that same local ring. -/
theorem length_stalk_pushforwardStructureSheaf (i : Z ⟶ X) (z : Z)
    (hi : Topology.IsInducing (ConcreteCategory.hom i.base)) :
    letI : Module (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
      Module.compHom (Z.presheaf.stalk z) (i.stalkMap z).hom
    Module.length (X.presheaf.stalk (i z))
        (((Scheme.Modules.pushforward i).obj (Ample.unitModule Z)).presheaf.stalk (i z)) =
      Module.length (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
  let : Module (X.presheaf.stalk (i z)) (Z.presheaf.stalk z) :=
    Module.compHom (Z.presheaf.stalk z) (i.stalkMap z).hom
  (stalkPushforwardStructureSheafLinearEquiv i z hi).length_eq

/-- The stalk of `i_* 𝒪_Z` at a point of the image is nonzero. -/
theorem nontrivial_stalk_pushforwardStructureSheaf (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) :
    Nontrivial (((Scheme.Modules.pushforward i).obj (Ample.unitModule Z)).presheaf.stalk (i z)) :=
  (Equiv.ofBijective _ (bijective_structureSheafStalkComparison i z
    (IsClosedImmersion.isClosedEmbedding i).isInducing)).nontrivial

/-- Off the image of a closed immersion the stalk of a direct image vanishes, and on the image it is
a local ring. -/
theorem supp_pushforwardStructureSheaf (i : Z ⟶ X) [IsClosedImmersion i] :
    SheafOfModules.supp ((Scheme.Modules.pushforward i).obj (Ample.unitModule Z)) =
      Set.range (ConcreteCategory.hom i.base) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · by_contra hrange
    have := AlgebraicGeometry.subsingleton_stalk_pushforward_of_notMemRange' i
      (DCAG.Ample.unitModule Z) x hrange
    obtain ⟨a, ha⟩ := hx
    exact ha (Subsingleton.elim _ _)
  · subst hz
    exact (SheafOfModules.mem_supp_iff_nontrivial_stalk _ _).mpr
      (nontrivial_stalk_pushforwardStructureSheaf i z)

/-- `i_* 𝒪_Z` is coherent when `X` is locally Noetherian: the structure sheaf of `X` surjects onto
it. -/
instance isCoherent_pushforwardStructureSheaf (i : Z ⟶ X) [IsClosedImmersion i]
    [IsLocallyNoetherian X] :
    ((Scheme.Modules.pushforward i).obj (Ample.unitModule Z)).IsCoherent :=
  AlgebraicGeometry.ClosedImmersionCoherentImage.isCoherent_pushforward_unit i

/-- The multiplicity of `i_* 𝒪_Z` at the generic point of an irreducible component of `Z` is the
multiplicity of that component in `Z`. -/
theorem sheafMultiplicity_pushforwardStructureSheaf (i : Z ⟶ X) [IsClosedImmersion i]
    (ξ : genericPoints Z) :
    sheafMultiplicity ((Scheme.Modules.pushforward i).obj (Ample.unitModule Z)) (i ξ.1) =
      componentMultiplicity i ξ := by
  unfold sheafMultiplicity componentMultiplicity
  congr 2
  exact length_stalk_pushforwardStructureSheaf i ξ.1
    (IsClosedImmersion.isClosedEmbedding i).isInducing

end DCAG.Chow
