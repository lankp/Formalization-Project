/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentStalkLocalProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import Mathlib.CategoryTheory.Limits.Final.Type
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence

/-!
# Local properties of coherent modules at a geometric point

Let `X` be an algebraic space, `x̄` a geometric point of `X` lying over a point `x` of the
point set of `X`.  A coherent `𝒪_X`-module whose stalk at `x̄` vanishes already vanishes on an
open subspace containing `x`, because the support of a module of finite type is closed; and
injectivity, surjectivity or bijectivity of a map of coherent modules at `x̄` spreads to an
open subspace containing `x`, by applying the vanishing statement to the kernel and to the
cokernel, which are again coherent on the small étale site.

## Implementation notes

The locally Noetherian hypothesis of the cited lemma is nowhere used: the support of a module of
finite type is closed on any algebraic space, by Stacks 07TZ.  So the four results below are
strict generalisations of the four parts of the lemma.

The open neighbourhood is produced as an open *set of points*, and restriction to it is étale
pullback along the inclusion of the corresponding open subspace,
`AlgebraicGeometry.Space.restrictToOpenPoints`.

The vanishing statement is universe polymorphic in the module sections, but the four parts are
stated with the module sections in the universe `u` of the structure sheaf, because that is the
universe in which cokernels of `𝒪_X`-modules exist, in which étale restriction of modules is
right exact, and in which coherence on the site implies finite type on the site.

## References

* [Stacks Project, Tag 07UF](https://stacks.math.columbia.edu/tag/07UF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

open scoped ZeroObject

universe u v w m

namespace DCAG.SheafOfModules

section FiniteTypeBridge

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- Finitely many sections generating a sheaf of modules over an object `W`, in the sectionwise
sense of `PresheafOfModules.Generates`, generate its restriction to the slice at `W` in the
categorical sense of `SheafOfModules.HasFiniteGlobalGenerators`. -/
@[ega "0 5.1.1" "partial"]
theorem hasFiniteGlobalGenerators_of_generates (M : SheafOfModules.{w} R) {W : C} {n : ℕ}
    (s : Fin n → M.val.obj (op W)) (hs : PresheafOfModules.Generates J M.val s) :
    SheafOfModules.HasFiniteGlobalGenerators (M.over W) := by
  have h1 : HasSheafify (J.over W) AddCommGrpCat.{max u v w} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w, v, max u v} (J.over W)
  have h2 : (J.over W).WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v w,
      max u v, v} (J.over W)
  refine ⟨n, SheafOfModules.liftPow (R.over W) n, biproduct.ι _, ⟨biproduct.isColimit _⟩,
    SheafOfModules.powDesc (M.over W) (fun i ↦ SheafOfModules.sectionOver M (s i)), ?_⟩
  refine SheafOfModules.epi_powDesc _ _ ?_
  intro V x
  obtain ⟨T, hT, ht⟩ := hs V.left V.hom x
  refine ⟨(Sieve.overEquiv V).symm T, J.overEquiv_symm_mem_over V T hT, ?_⟩
  intro Z g hg
  obtain ⟨a, ha⟩ := ht Z.left g.left hg
  refine ⟨a, ?_⟩
  have hw : (g.left ≫ V.hom) = Z.hom := Over.w g
  change ∑ i, a i • M.val.map Z.hom.op (s i) = M.val.map g.left.op x
  rw [← hw]
  exact ha

/-- **From the sectionwise to the categorical form of Stacks 03DL(5).** A sheaf of modules
whose underlying presheaf of modules is of finite type for `J` is of finite type on the site in
the sense of `SheafOfModules.IsFiniteTypeOnSite`.

The sectionwise condition produces generators only on the members of one family covering the
final object; the categorical condition asks for generators on a covering of *every* object.
The passage is the sieve of objects of that family: an arrow of it has a map into a member of
the family, and generation by finitely many sections is stable under restriction along any
morphism of the site (`PresheafOfModules.Generates.restrict`). -/
theorem isFiniteTypeOnSite_of_presheaf_isFiniteType (M : SheafOfModules.{w} R)
    (h : PresheafOfModules.IsFiniteType J M.val) :
    SheafOfModules.IsFiniteTypeOnSite M := by
  obtain ⟨I, U, hcov, hgen⟩ := h.exists_generators
  refine ⟨fun Z ↦ ?_⟩
  refine ⟨Σ Y : C, {g : Y ⟶ Z // (Sieve.ofObjects U Z).arrows g}, fun p ↦ p.1,
    fun p ↦ p.2.1, ?_, ?_⟩
  · refine J.superset_covering ?_ (hcov Z)
    intro Y g hg
    exact Sieve.ofArrows_mk (fun p : Σ Y : C, {g : Y ⟶ Z // (Sieve.ofObjects U Z).arrows g} ↦ p.1)
      (fun p ↦ p.2.1) ⟨Y, g, hg⟩
  · rintro ⟨Y, g, hg⟩
    obtain ⟨i, ⟨a⟩⟩ := hg
    obtain ⟨n, s, hs⟩ := hgen i
    exact hasFiniteGlobalGenerators_of_generates M _ (hs.restrict a)

end FiniteTypeBridge

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The open subspace cut out by an open set of points -/

/-- The open subspace of an algebraic space cut out by an open set of its points, as an
algebraic space over `S`.  This is the open subspace of Stacks 03BZ attached to the open set. -/
noncomputable def openPointsSubspace (X : AlgebraicSpaces B S hS)
    (W : Set (points B S hS X.1)) (hW : IsOpen W) : AlgebraicSpaces B S hS :=
  ⟨(openSubspaceOfPoints B S hS X.1 W).toFunctor,
    (isOpenSubspace_openSubspaceOfPoints B S hS X.2 W hW).1⟩

/-- The inclusion of the open subspace cut out by an open set of points. -/
noncomputable def openPointsSubspaceHom (X : AlgebraicSpaces B S hS)
    (W : Set (points B S hS X.1)) (hW : IsOpen W) : openPointsSubspace B S hS X W hW ⟶ X :=
  ObjectProperty.homMk (openSubspaceOfPoints B S hS X.1 W).ι

/-! ### Set-valued stalks of modules at a geometric point -/

/-- The set-valued stalk at a geometric point of the abelian sheaf underlying an `𝒪_X`-module,
as a functor on the category of `𝒪_X`-modules. -/
noncomputable def moduleStalkSetFunctor (X : AlgebraicSpaces B S hS)
    (p : GeometricPoint B S hS X.1) :
    Modules.{u, m} B S hS X.1 X.2 ⥤ Type (max (u + 1) m) :=
  SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _ ⋙
    (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat.{m}) ⋙ stalkSetFunctor p

/-- **The set-valued stalk functor on `𝒪_X`-modules is left exact.**  Passing to the underlying
presheaf of abelian groups and then to sets preserves finite limits, and the set-valued stalk of
a presheaf at a geometric point preserves finite limits by Stacks 04K1, part (4). -/
theorem preservesFiniteLimits_moduleStalkSetFunctor (X : AlgebraicSpaces B S hS)
    (p : GeometricPoint B S hS X.1) :
    PreservesFiniteLimits (moduleStalkSetFunctor.{u, m} B S hS X p) := by
  let H : ((SmallEtale B S hS X.1)ᵒᵖ ⥤ Type m) ⥤ Type (max (u + 1) m) := stalkSetFunctor p
  have hH : PreservesFiniteLimits H :=
    presheafSetStalk_preservesFiniteLimits B S hS X.1 X.2 p
  let R := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O
  let A := SheafOfModules.forget.{m} R ⋙ PresheafOfModules.toPresheaf R.obj
  let G := (Functor.whiskeringRight (SmallEtale B S hS X.1)ᵒᵖ AddCommGrpCat.{m}
    (Type m)).obj (forget AddCommGrpCat.{m})
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ A (G ⋙ H) inferInstance
    (comp_preservesFiniteLimits G H)

/-- The set-valued stalk of the zero `𝒪_X`-module at a geometric point is a subsingleton: the
stalk functor is left exact, so it carries the zero module to a terminal set. -/
theorem subsingleton_moduleStalkSetFunctor_obj_zero (X : AlgebraicSpaces B S hS)
    (p : GeometricPoint B S hS X.1) :
    Subsingleton ((moduleStalkSetFunctor.{u, m} B S hS X p).obj 0) := by
  have := preservesFiniteLimits_moduleStalkSetFunctor.{u, m} B S hS X p
  have : Unique ((moduleStalkSetFunctor.{u, m} B S hS X p).obj 0) :=
    Types.isTerminalEquivUnique _
      ((isZero_zero _).isTerminal.isTerminalObj (moduleStalkSetFunctor.{u, m} B S hS X p) _)
  infer_instance

/-! ### Finite type from coherence -/

/-- An `𝒪_X`-module coherent on the small étale site is of finite type on that site, by
Stacks 03DL(8) and the passage from the sectionwise to the categorical form of Stacks
03DL(5). -/
theorem isFiniteTypeOnSite_of_isCoherentOnSite (X : AlgebraicSpaces B S hS)
    (M : Modules.{u, u} B S hS X.1 X.2) [SheafOfModules.IsCoherentOnSite M] :
    SheafOfModules.IsFiniteTypeOnSite M :=
  DCAG.SheafOfModules.isFiniteTypeOnSite_of_presheaf_isFiniteType M
    SheafOfModules.IsCoherentOnSite.isFiniteType

end AlgebraicGeometry.Space

end
