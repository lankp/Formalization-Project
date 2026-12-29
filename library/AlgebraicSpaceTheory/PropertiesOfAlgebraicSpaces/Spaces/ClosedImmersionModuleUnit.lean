/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionModuleUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionAnnihilatedModuleSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ComplexesWithSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackGeometricFibre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleStalkConservative
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardTensorMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Zero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs

/-!
# The unit of `i⁻¹ ⊣ i_*` on sheaves of modules, for a closed immersion

Let `i : Z ⟶ X` be a closed immersion of algebraic spaces over a scheme `S` and let `𝒜` be a
sheaf of commutative rings on the small étale site of `X`. For a sheaf of `𝒜`-modules `N` the
adjunction of Stacks 03D4 between the inverse image of Stacks 03D2 and the direct image of
Stacks 03D3 has a unit `N ⟶ i_*i⁻¹N`, and this file proves that it is an isomorphism as soon as
`N` has exactly one section over every étale chart of `X` whose points avoid the point set of
`Z` — in particular whenever `N` is a tensor product one of whose factors is a direct image
along `i`.

The argument is stalkwise, as in
`MorphismsOfAlgebraicSpaces/Spaces/ClosedImmersionModuleEssentialImage.lean`, which runs it
for the *structure* sheaf: geometric fibres detect isomorphisms of sheaves of modules over an
arbitrary sheaf of rings (part of Stacks 04K5,
`AlgebraicGeometry.Space.isIso_of_isIso_geometricModuleStalk`), a geometric point of `X` whose
image lies in the point set of `Z` lifts to `Z`
(`AlgebraicGeometry.Space.exists_geometricPoint_map_eq_of_mem_range`), and the two cases are
settled separately: over `Z` the unit is invertible on the fibre because the counit is, and off
`Z` both fibres have one element.

## Implementation notes

The sheaf of rings is arbitrary throughout, which is what Stacks 04G0 needs and what the
structure-sheaf argument of
`AlgebraicGeometry.Space.essImage_modulePushforward_of_annihilatedByKerIdeal` does not provide:
there the hypothesis is annihilation by the ideal `ker(i♯) ⊆ 𝒪_X`, which has no analogue for a
`φ : 𝒜 ⟶ i_{small,*}ℬ` that is not assumed surjective. What replaces it is the weaker and purely
sectionwise hypothesis used here, and it is available for exactly the modules Stacks 04G0 needs
it for: a direct image along `i` has no nonzero section over a chart whose base change along `i`
is empty, because such a chart is covered by the empty sieve.

The passage from "one section over every chart avoiding `Z`" to "one-element fibre off `Z`" goes
through the support of Stacks 04KA: the first hypothesis bounds the support by the point set of
`Z` (`AlgebraicGeometry.Space.supportOfSheaf_subset_range_of_subsingleton_sections`, which is
already stated for an arbitrary abelian sheaf), so the set-valued stalk off `Z` is a
subsingleton, and `AlgebraicGeometry.Space.subsingleton_moduleStalkLarge_of_subsingleton_stalkSet`
together with `DCAG.moduleStalkLargeFiberAddEquiv` carries that to the fibre of
`DCAG.sheafModuleFiber`, the form the conservativity statement consumes. Both of those are
stated for an arbitrary sheaf of commutative rings.

For a tensor product the hypothesis is not checked on sections of the tensor product sheaf
directly — those are sections of a sheafification — but through
`DCAG.SheafOfModules.smul_tensorSheafBifunctor_eq_zero`: the unit section of the structure
sheaf annihilates the direct-image factor over every chart below one avoiding `Z`, hence
annihilates the tensor product there, hence that tensor product has one section there. That step
is stated for an arbitrary site, which is where it is cheap; writing the `Subsingleton` of the
sections of a *concrete* tensor product sheaf on the small étale site makes the elaborator unfold
the sheafification and exhausts it, so the concrete instance is left to the consumer, whose
expected type is already instantiated.

## References

* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
* [Stacks Project, Tag 03D4](https://stacks.math.columbia.edu/tag/03D4)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 04G0](https://stacks.math.columbia.edu/tag/04G0)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 04K5](https://stacks.math.columbia.edu/tag/04K5)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 0DK1](https://stacks.math.columbia.edu/tag/0DK1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.StalkInverseImage DCAG.Sheaves.ToposPushforward

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

universe v' u' u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-! ### The fibre off the closed subspace -/

/-- The colimit of a presheaf of sets over the elements of the geometric fibre is the set-valued
stalk at the geometric point, for values in any universe. -/
private def fiberColimitEquivStalkSet.{w} (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (x : GeometricPoint B S hS F) (P : (SmallEtale B S hS F)ᵒᵖ ⥤ Type w) :
    ((Functor.Elements.π (geometricFiber B S hS F x)).op ⋙ P).ColimitType ≃ stalkSet x P where
  toFun := Quot.map
    (fun a => ⟨op ((fiberElementsToNeighborhood B S hS F x).obj a.1.unop), a.2⟩)
    (by
      rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
      exact ⟨((fiberElementsToNeighborhood B S hS F x).map f.unop).op, h⟩)
  invFun := Quot.map
    (fun a => ⟨op ((neighborhoodToFiberElements B S hS F x).obj a.1.unop), a.2⟩)
    (by
      rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
      exact ⟨((neighborhoodToFiberElements B S hS F x).map f.unop).op, h⟩)
  left_inv a := by
    induction a using Quot.inductionOn
    rfl
  right_inv a := by
    induction a using Quot.inductionOn
    rfl

/-- **A sheaf of modules whose underlying set-valued stalk at a geometric point is a subsingleton
has a subsingleton module stalk at the corresponding point of the small étale site.** The sheaf
of commutative rings is arbitrary: the argument compares two colimits of the same sections and
never uses the ring. The private `moduleStalkLarge_subsingleton_of_stalkSet` of
`StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedSupport.lean` is the case of the
structure sheaf. -/
theorem subsingleton_moduleStalkLarge_of_subsingleton_stalkSet
    (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)
    (O : Sheaf (SmallEtale.topology B S hS X.1) CommRingCat.{u})
    (F : SheafOfModules.{m} (DCAG.commRingSheafToRingSheaf.{u, u + 1, u} O))
    (h : Subsingleton
      (stalkSet x (((SheafOfModules.toSheaf _).obj F).obj ⋙ forget AddCommGrpCat.{m}))) :
    Subsingleton (DCAG.moduleStalkLarge (etaleSitePoint B S hS X.1 x X.2) O F) := by
  classical
  let p := etaleSitePoint B S hS X.1 x X.2
  have hp : p.fiber = geometricFiber B S hS X.1 x := etaleSitePoint_fiber B S hS X.1 x X.2
  let D := FinallySmall.FilteredFinalModel.{u} (p.fiber.Elementsᵒᵖ)
  let J : D ⥤ p.fiber.Elementsᵒᵖ := FinallySmall.fromFilteredFinalModel _
  let P0 := F.val.presheaf
  let P := P0 ⋙ AddCommGrpCat.uliftFunctor.{u} ⋙ forget AddCommGrpCat
  let G := (Functor.Elements.π p.fiber).op ⋙ P0 ⋙ AddCommGrpCat.uliftFunctor.{u}
  let GType := (Functor.Elements.π p.fiber).op ⋙ P
  let _ : HasColimit G := Functor.Final.hasColimit_of_comp J
  let up : stalkSet x (P0 ⋙ forget AddCommGrpCat.{m}) → stalkSet x P :=
    Quot.map (fun a => by
        dsimp [SmallEtaleNeighborhood.sections, AddCommGrpCat.uliftFunctor] at a ⊢
        exact ⟨a.1, ULift.up.{u, m} a.2⟩)
      (by
        rintro ⟨j, a⟩ ⟨k, b⟩ ⟨f, h⟩
        exact ⟨f, congrArg ULift.up h⟩)
  have hup : Function.Surjective up := by
    intro a
    induction a using Quot.inductionOn with
    | h a => exact ⟨Quot.mk _ ⟨a.1, a.2.down⟩, rfl⟩
  have : Subsingleton (stalkSet x (P0 ⋙ forget AddCommGrpCat.{m})) := h
  have hStalk : Subsingleton (stalkSet x P) := hup.subsingleton
  let e : GType.ColimitType ≃ stalkSet x P := by
    change ((Functor.Elements.π p.fiber).op ⋙ P).ColimitType ≃ _
    rw [hp]
    exact fiberColimitEquivStalkSet B S hS X.1 x P
  let cG := colimit.cocone G
  have hι (j : p.fiber.Elementsᵒᵖ) (a : G.obj j) : cG.ι.app j a = 0 := by
    have hq : GType.ιColimitType j a = GType.ιColimitType j (0 : G.obj j) :=
      e.injective (Subsingleton.elim _ _)
    obtain ⟨k, f, g, hfg⟩ :=
      (Functor.ιColimitType_eq_iff_of_isFiltered (F := GType) a (0 : G.obj j)).mp hq
    calc
      cG.ι.app j a = cG.ι.app k (G.map f a) := by simp
      _ = cG.ι.app k (G.map g (0 : G.obj j)) := congrArg _ hfg
      _ = 0 := by simp
  have hId : (𝟙 cG.pt : cG.pt ⟶ cG.pt) = 0 := colimit.hom_ext fun j ↦ by
    ext a
    change cG.ι.app j a = 0
    exact hι j a
  exact ((forget AddCommGrpCat).mapIso
      (Functor.Final.colimitIso J G)).toEquiv.subsingleton_congr.mpr
    (AddCommGrpCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero cG.pt).mpr hId))

end AlgebraicGeometry.Space

end
