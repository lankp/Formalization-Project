/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SurjectiveLocusOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFiniteTypeQuotient
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Flatness.Flattening.LimitPreserving
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Sites.Sheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# The locus where a map of quasi-coherent modules is surjective is an open subspace

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` and let `u : F ⟶ G` be a
map of quasi-coherent `𝒪_X`-modules, that is, a situation of Stacks 083F.  Assume `f` is
locally of finite presentation, `G` is of finite type, and the support of `G` is proper over
`Y`.  Then the locus `F_surj` of schemes `T` over `Y` at which the base change `u_T` is
surjective is the open subspace of `Y` on the complement of `|f|(Supp(Coker u))`.

The argument is the one of the source.  Pullback of modules is a left adjoint, hence right
exact, so `Coker(u_T) = (Coker u)_T`; and `u_T` is surjective exactly when its cokernel
vanishes, which — a module being zero exactly when its support is empty — happens exactly when
the support of `(Coker u)_T` is empty.  Formation of the support commutes with pullback, so that
support is the inverse image under the base-change projection `X_T ⟶ X` of `Supp(Coker u)`, and
it is empty exactly when the image of `|T|` in `|Y|` misses `|f|(Supp(Coker u))`: that is the
surjectivity of the comparison map from the points of a fibre product onto the fibre product of
the point sets, Stacks 03H4.  Finally `Supp(Coker u)` is a closed subset of `Supp(G)`, hence
proper over `Y`, so its image is closed by Stacks 0CZG, and the complement of that image carries
an open subspace of `Y` by Stacks 03BZ.

## Main results

* `AlgebraicGeometry.Space.range_le_openSubspaceOfPoints_iff`: a morphism from a representable
  presheaf factors through the subfunctor cut out by a set of points exactly when the image of
  its points lies in that set.

## Implementation notes

The equality of supports `Supp(g^*M) = |g|⁻¹(Supp M)` the argument turns on is
`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq`, Stacks 07TZ part (3), which holds
for an arbitrary morphism `g` of algebraic spaces and a quasi-coherent `M` of finite type.  It is
proved from the stalk formula `(g^*M)_x̄ = M_ȳ ⊗_{𝒪_{Y,ȳ}} 𝒪_{X,x̄}` of Stacks 05VQ, which is
`AlgebraicGeometry.Space.geometricModuleStalkPullbackIso` with no hypothesis on `g` at all; an
étale `g` would not suffice, since the base-change projection `X ×_Y T ⟶ X` is not étale.

The two hypotheses the equality wants of `Coker u` are both discharged here.  It is of finite
type because `𝒢` is, by
`AlgebraicGeometry.Space.ModuleMapSituation.isFiniteTypeOnSite_cokernelModule`;
and it is quasi-coherent by
`AlgebraicGeometry.Space.ModuleMapSituation.isQuasicoherentOnSite_cokernel_u`, which is
unconditional — the local presentation step is discharged
in `AlgebraicGeometry.Space.isQuasicoherentOnSite_cokernel`.

The Stacks Project's proof of Stacks 09TP cites Stacks 07TY for "formation of the support commutes
with pullback"; 07TY is the étale-chart case and the fact actually used is part (3) of
Stacks 07TZ.

The surjectivity locus is `AlgebraicGeometry.Space.ModuleMapSituation.surjFunctor`, a
subterminal presheaf on the test schemes over `Y`.  Saying that it *is an algebraic space with
an open immersion to `Y`* is saying that it is represented by an open subspace of `Y`: the
conclusion below produces a subfunctor `U` of `Y` which is an
`AlgebraicGeometry.Space.IsOpenSubspace` — an algebraic space whose inclusion is an open
immersion — together with, at every test scheme, the identification of the value of the locus
with the factorizations of the structure morphism through `U`.  Since both are subterminal, that
identification is the isomorphism of functors over `Y`.

Everything is at the module universe of the structure rings, because
`AlgebraicGeometry.Space.modulePullbackSystem` — the system of pullback functors the loci of
Stacks 083F consume — is available only there; this follows Stacks 0CVM,
`AlgebraicGeometry.Space.ModuleMapSituation.isoFunctor_secondMap_eq_zeroFunctor`, which is
stated at `ModuleMapSituation.{u, u}` for the same reason.

## References

* [Stacks Project, Tag 09TP](https://stacks.math.columbia.edu/tag/09TP)
* [Stacks Project, Tag 083F](https://stacks.math.columbia.edu/tag/083F)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 0CZE](https://stacks.math.columbia.edu/tag/0CZE)
* [Stacks Project, Tag 0CZG](https://stacks.math.columbia.edu/tag/0CZG)
* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
* [Stacks Project, Tag 05VR](https://stacks.math.columbia.edu/tag/05VR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Factoring a representable presheaf through the subspace cut out by a set of points -/

/-- A morphism from a representable presheaf factors through the subfunctor cut out by a set
`W` of points exactly when the image of its points lies in `W`.

One direction is the definition of `AlgebraicGeometry.Space.openSubspaceOfPoints` read at the
identity section; the other restricts a section to the representable presheaf it is defined
over. -/
theorem range_le_openSubspaceOfPoints_iff {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (W : Set (points B S hS F)) {A : BigFppfOver B S hS} (t : yoneda.obj A ⟶ F) :
    Subfunctor.range t ≤ openSubspaceOfPoints B S hS F W ↔
      Set.range (pointsMap B S hS (yoneda.obj A) t) ⊆ W := by
  constructor
  · intro h
    have h1 : t.app (Opposite.op A) (𝟙 A) ∈
        (openSubspaceOfPoints B S hS F W).obj (Opposite.op A) := h _ ⟨𝟙 A, rfl⟩
    rw [mem_openSubspaceOfPoints_iff] at h1
    have ht : yonedaEquiv.symm (t.app (Opposite.op A) (𝟙 A)) = t := by
      rw [← yonedaEquiv_apply, Equiv.symm_apply_apply]
    rwa [ht] at h1
  · rintro h X x ⟨g, rfl⟩
    rw [mem_openSubspaceOfPoints_iff]
    have hg : yonedaEquiv.symm (t.app X g) = yoneda.map g ≫ t := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    rw [hg, pointsMap_comp]
    exact (Set.range_comp_subset_range _ _).trans h

/-- A morphism from a representable presheaf whose points land in a set of points factors
through the subfunctor that set cuts out, and conversely. -/
theorem exists_factor_openSubspaceOfPoints_iff {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (W : Set (points B S hS F)) {A : BigFppfOver B S hS} (t : yoneda.obj A ⟶ F) :
    (∃ k : yoneda.obj A ⟶ (openSubspaceOfPoints B S hS F W).toFunctor,
        k ≫ (openSubspaceOfPoints B S hS F W).ι = t) ↔
      Set.range (pointsMap B S hS (yoneda.obj A) t) ⊆ W := by
  rw [← range_le_openSubspaceOfPoints_iff B S hS W t]
  refine ⟨fun ⟨k, hk⟩ X x hx => ?_, fun h => ⟨Subfunctor.lift t h, Subfunctor.lift_ι t h⟩⟩
  obtain ⟨y, rfl⟩ := hx
  exact hk ▸ (k.app X y).property

end AlgebraicGeometry.Space

end
