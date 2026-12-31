/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/MappingCone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.QuasiIsoRoof
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.Tags.StacksAttribute
import Preliminaries.CohomologyOfSheaves.PerfectComplexes.NestedRestriction
import Preliminaries.HomologicalAlgebra.Homology.QuasiIso

/-!
# Perfect complexes and mapping cones

Perfectness of complexes of modules on a ringed space is local, invariant under quasi-isomorphisms,
and stable under mapping cones. The statements are about complexes, not objects of a derived
category.

## Main results

* `AlgebraicGeometry.RingedSpace.isPerfectComplex_of_forall_exists`: a complex that near every point
  receives a quasi-isomorphism from a strictly perfect complex is perfect.
* `AlgebraicGeometry.RingedSpace.exists_local_strictlyPerfect_quasiIso`: quasi-isomorphisms
  `P ⟶ A ⟵ K|_U` with `P` strictly perfect give, near every point, a quasi-isomorphism from a
  strictly perfect complex to a restriction of `K`.
* `AlgebraicGeometry.RingedSpace.isPerfectComplex_iff_of_quasiIso`: perfectness is invariant under
  quasi-isomorphisms.
* `AlgebraicGeometry.RingedSpace.isPerfectComplex_mappingCone`: the mapping cone of a map of perfect
  complexes is perfect.
* `AlgebraicGeometry.RingedSpace.isPerfectComplex_of_forall_isPerfectComplex_restrict`: perfectness
  is local.

## References

* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08C8](https://stacks.math.columbia.edu/tag/08C8)
* [Stacks Project, Tag 08CN](https://stacks.math.columbia.edu/tag/08CN)
* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace CategoryTheory

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

/-- A quasi-isomorphism followed by an isomorphism is a quasi-isomorphism. -/
private theorem quasiIso_comp_iso_hom {A B D : CochainComplex C ℤ} {g : A ⟶ B} (hg : QuasiIso g)
    (e : B ≅ D) : QuasiIso (g ≫ e.hom) :=
  (quasiIso_iff_isIso_homologyMap _).2 fun j ↦ isIso_homologyMap_comp _ _ j
    ((quasiIso_iff_isIso_homologyMap g).1 hg j) (isIso_homologyMap_of_iso _ j)

/-- If `β ≫ φ` is homotopic to `ψ` and `φ`, `ψ` are quasi-isomorphisms, then so is `β`. -/
theorem quasiIso_left_of_homotopy_comp {P A B : CochainComplex C ℤ} {β : P ⟶ B} {φ : B ⟶ A}
    {ψ : P ⟶ A} (H : Homotopy (β ≫ φ) ψ) (hφ : QuasiIso φ) (hψ : QuasiIso ψ) : QuasiIso β :=
  (quasiIso_iff_isIso_homologyMap β).2 fun j ↦ isIso_homologyMap_of_homotopy H j
    ((quasiIso_iff_isIso_homologyMap φ).1 hφ j) ((quasiIso_iff_isIso_homologyMap ψ).1 hψ j)

/-- A square that commutes up to homotopy and has two opposite sides quasi-isomorphisms induces a
quasi-isomorphism of mapping cones. -/
theorem quasiIso_mapOfHomotopy {P E A B : CochainComplex C ℤ} {γ : P ⟶ E} {f : A ⟶ B}
    {α : P ⟶ A} {β : E ⟶ B} (H : Homotopy (γ ≫ β) (α ≫ f)) (hα : QuasiIso α)
    (hβ : QuasiIso β) : QuasiIso (CochainComplex.mappingCone.mapOfHomotopy H) :=
  (quasiIso_iff_isIso_homologyMap _).2 fun i ↦ by
    have := (quasiIso_iff_isIso_homologyMap α).1 hα i
    have := (quasiIso_iff_isIso_homologyMap β).1 hβ (i + 1)
    exact isIso_homologyMap_mappingCone_of_homotopy H i (IsIso.epi_of_iso _)
      ((quasiIso_iff_isIso_homologyMap β).1 hβ i)
      ((quasiIso_iff_isIso_homologyMap α).1 hα (i + 1)) (IsIso.mono_of_iso _)

end CategoryTheory

namespace AlgebraicGeometry.RingedSpace

universe u

variable {X : RingedSpace.{u, u}}

/-! ### Restriction and quasi-isomorphisms -/

/-- The restriction to an open subspace preserves quasi-isomorphisms. -/
theorem quasiIso_restrictComplexMap {A B : CochainComplex (OXMod.{u, u} X) ℤ} (g : A ⟶ B)
    (hg : QuasiIso g) (U : Opens X.carrier) : QuasiIso (restrictComplexMap g U) :=
  (quasiIso_iff_isIso_homologyMap _).2 fun j ↦
    isIso_homologyMap_restrictComplexMap g U j ((quasiIso_iff_isIso_homologyMap g).1 hg j)

/-- The restriction to a smaller open subspace preserves quasi-isomorphisms. -/
theorem quasiIso_restrictModulesOfLE_map {U V : Opens X.carrier} (h : V ≤ U)
    {A B : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ} (g : A ⟶ B)
    (hg : QuasiIso g) :
    QuasiIso (((restrictModulesOfLE X h).mapHomologicalComplex (ComplexShape.up ℤ)).map g) :=
  (quasiIso_iff_isIso_homologyMap _).2 fun j ↦
    isIso_homologyMap_mapHomologicalComplex _ g j ((quasiIso_iff_isIso_homologyMap g).1 hg j)

/-- If `A|_U` receives a quasi-isomorphism from a strictly perfect complex, then so does `A|_V` for
every open `V ≤ U`. -/
theorem exists_restricted_quasiIso {U V : Opens X.carrier} (h : V ≤ U)
    (A : CochainComplex (OXMod.{u, u} X) ℤ)
    (P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ)
    (hP : IsStrictlyPerfect P) (α : P ⟶ restrictComplex A U) (hα : QuasiIso α) :
    ∃ Q : CochainComplex (OXMod.{u, u} (X.restrict V.isOpenEmbedding)) ℤ,
      IsStrictlyPerfect Q ∧ ∃ β : Q ⟶ restrictComplex A V, QuasiIso β :=
  ⟨((restrictModulesOfLE X h).mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    isStrictlyPerfect_restrictModulesOfLE h hP,
    ((restrictModulesOfLE X h).mapHomologicalComplex (ComplexShape.up ℤ)).map α ≫
      (restrictComplexOfLEIso X h A).hom,
    quasiIso_comp_iso_hom (quasiIso_restrictModulesOfLE_map h α hα) _⟩

/-! ### Perfectness is local -/

/-- A perfect complex receives, near every point, a quasi-isomorphism from a strictly perfect
complex. -/
theorem IsPerfectComplex.exists_local {E : CochainComplex (OXMod.{u, u} X) ℤ}
    (h : IsPerfectComplex E) (x : X.carrier) :
    ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P ∧ ∃ f : P ⟶ restrictComplex E U, QuasiIso f := by
  obtain ⟨I, U, hU, hcov⟩ := h
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hU ▸ trivial : x ∈ iSup U)
  exact ⟨U i, hi, hcov i⟩

/-- A complex that near every point receives a quasi-isomorphism from a strictly perfect complex is
perfect. -/
theorem isPerfectComplex_of_forall_exists {E : CochainComplex (OXMod.{u, u} X) ℤ}
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P ∧ ∃ f : P ⟶ restrictComplex E U, QuasiIso f) :
    IsPerfectComplex E := by
  choose U hx hP using h
  exact ⟨X.carrier, U, top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩, hP⟩

/-- Let `α : P ⟶ A` and `f : K|_U ⟶ A` be quasi-isomorphisms with `P` strictly perfect. Then every
point of `U` has an open neighbourhood `W` such that `K|_W` receives a quasi-isomorphism from a
strictly perfect complex. The map `α` lifts through `f` up to homotopy near the point, by
`AlgebraicGeometry.RingedSpace.exists_local_lift_homotopy`. -/
theorem exists_local_strictlyPerfect_quasiIso {K : CochainComplex (OXMod.{u, u} X) ℤ}
    {U : Opens X.carrier} {A P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}
    (hP : IsStrictlyPerfect P) (α : P ⟶ A) (hα : QuasiIso α)
    (f : restrictComplex K U ⟶ A) (hf : QuasiIso f) (x : X.carrier) (hxU : x ∈ U) :
    ∃ W : Opens X.carrier, x ∈ W ∧
      ∃ P' : CochainComplex (OXMod.{u, u} (X.restrict W.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P' ∧ ∃ β : P' ⟶ restrictComplex K W, QuasiIso β := by
  obtain ⟨a, ha⟩ := StrictlyPerfect.IsStrictlyPerfect.exists_forall_lt_isZero hP
  obtain ⟨W, hWU, hxW, β, ⟨H⟩⟩ := exists_local_lift_homotopy_of_le α f a hP ha
    (fun j _ ↦ (quasiIso_iff_isIso_homologyMap f).1 hf j)
    (by have := (quasiIso_iff_isIso_homologyMap f).1 hf a; exact IsIso.epi_of_iso _) x hxU
  have hβ := quasiIso_left_of_homotopy_comp H (quasiIso_restrictModulesOfLE_map hWU f hf)
    (quasiIso_restrictModulesOfLE_map hWU α hα)
  exact ⟨W, hxW, _, isStrictlyPerfect_restrictModulesOfLE hWU hP,
    β ≫ (restrictComplexOfLEIso X hWU K).hom,
    quasiIso_comp_iso_hom hβ _⟩

/-! ### Invariance under quasi-isomorphisms -/

/-- The target of a quasi-isomorphism from a perfect complex is perfect. -/
theorem IsPerfectComplex.of_quasiIso {E F : CochainComplex (OXMod.{u, u} X) ℤ}
    (hE : IsPerfectComplex E) (s : E ⟶ F) (hs : QuasiIso s) : IsPerfectComplex F := by
  obtain ⟨I, U, hU, hcov⟩ := hE
  refine ⟨I, U, hU, fun i ↦ ?_⟩
  obtain ⟨P, hP, p, hp⟩ := hcov i
  exact ⟨P, hP, p ≫ restrictComplexMap s (U i),
    quasiIso_comp _ _ (hφ := hp) (hφ' := quasiIso_restrictComplexMap s hs (U i))⟩

/-- Let `s : E ⟶ F` be a quasi-isomorphism. Then `E` is perfect if and only if `F` is. -/
theorem isPerfectComplex_iff_of_quasiIso {E F : CochainComplex (OXMod.{u, u} X) ℤ} (s : E ⟶ F)
    (hs : QuasiIso s) : IsPerfectComplex E ↔ IsPerfectComplex F := by
  refine ⟨fun hE ↦ hE.of_quasiIso s hs, fun hF ↦ isPerfectComplex_of_forall_exists fun x ↦ ?_⟩
  obtain ⟨U, hxU, P, hP, p, hp⟩ := hF.exists_local x
  exact exists_local_strictlyPerfect_quasiIso hP p hp (restrictComplexMap s U)
    (quasiIso_restrictComplexMap s hs U) x hxU

/-- Let `E` and `F` be connected by a roof of quasi-isomorphisms. Then `E` is perfect if and only if
`F` is. -/
theorem isPerfectComplex_iff_of_quasiIsoRoof {E F : CochainComplex (OXMod.{u, u} X) ℤ}
    (h : CochainComplex.QuasiIsoRoof E F) : IsPerfectComplex E ↔ IsPerfectComplex F := by
  obtain ⟨G, f, s, hf, hs⟩ := CochainComplex.quasiIsoRoof_iff.1 h
  exact (isPerfectComplex_iff_of_quasiIso f hf).trans (isPerfectComplex_iff_of_quasiIso s hs).symm

/-- A complex that near every point is connected to a strictly perfect complex by a roof of
quasi-isomorphisms is perfect ([Stacks, Tag 08CN]). -/
theorem isPerfectComplex_of_local_roofs {E : CochainComplex (OXMod.{u, u} X) ℤ}
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
        IsStrictlyPerfect P ∧ CochainComplex.QuasiIsoRoof P (restrictComplex E U)) :
    IsPerfectComplex E := by
  refine isPerfectComplex_of_forall_exists fun x ↦ ?_
  obtain ⟨U, hxU, P, hP, hr⟩ := h x
  obtain ⟨G, α, s, hα, hs⟩ := CochainComplex.quasiIsoRoof_iff.1 hr
  exact exists_local_strictlyPerfect_quasiIso hP α hα s hs x hxU

/-! ### Mapping cones -/

/-- The mapping cone of a map of perfect complexes is perfect ([Stacks, Tag 08CR]). -/
theorem isPerfectComplex_mappingCone {A B : CochainComplex (OXMod.{u, u} X) ℤ} (f : A ⟶ B)
    (hA : IsPerfectComplex A) (hB : IsPerfectComplex B) :
    IsPerfectComplex (CochainComplex.mappingCone f) := by
  refine isPerfectComplex_of_forall_exists fun x ↦ ?_
  obtain ⟨U₁, hx₁, P₁, hP₁, p₁, hp₁⟩ := hA.exists_local x
  obtain ⟨U₂, hx₂, Q₁, hQ₁, q₁, hq₁⟩ := hB.exists_local x
  obtain ⟨P, hP, p, hp⟩ := exists_restricted_quasiIso inf_le_left A P₁ hP₁ p₁ hp₁
  obtain ⟨Q, hQ, q, hq⟩ := exists_restricted_quasiIso inf_le_right B Q₁ hQ₁ q₁ hq₁
  obtain ⟨a, ha⟩ := StrictlyPerfect.IsStrictlyPerfect.exists_forall_lt_isZero hP
  obtain ⟨W, hWU, hxW, γ, ⟨H⟩⟩ := exists_local_lift_homotopy_of_le
    (p ≫ restrictComplexMap f (U₁ ⊓ U₂)) q a hP ha
    (fun j _ ↦ (quasiIso_iff_isIso_homologyMap q).1 hq j)
    (by have := (quasiIso_iff_isIso_homologyMap q).1 hq a; exact IsIso.epi_of_iso _) x ⟨hx₁, hx₂⟩
  have H' := H.trans (Homotopy.ofEq (Functor.map_comp _ _ _))
  have hcone := quasiIso_mapOfHomotopy H' (quasiIso_restrictModulesOfLE_map hWU p hp)
    (quasiIso_restrictModulesOfLE_map hWU q hq)
  exact ⟨W, hxW, CochainComplex.mappingCone γ,
    isStrictlyPerfect_mappingCone γ (isStrictlyPerfect_restrictModulesOfLE hWU hP)
      (isStrictlyPerfect_restrictModulesOfLE hWU hQ),
    CochainComplex.mappingCone.mapOfHomotopy H' ≫ (mappingConeRestrictComplexOfLEIso X hWU f).hom,
    quasiIso_comp_iso_hom hcone _⟩

/-! ### Perfectness through opens of opens -/

/-- A complex with a perfect restriction to a neighbourhood of every point is perfect. -/
theorem isPerfectComplex_of_forall_isPerfectComplex_restrict
    {E : CochainComplex (OXMod.{u, u} X) ℤ}
    (h : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
      IsPerfectComplex (X := X.restrict U.isOpenEmbedding) (restrictComplex E U)) :
    IsPerfectComplex E := by
  refine isPerfectComplex_of_forall_exists fun x ↦ ?_
  obtain ⟨U, hxU, hU⟩ := h x
  obtain ⟨V, hxV, P, hP, f, hf⟩ := hU.exists_local ⟨x, hxU⟩
  obtain ⟨g, hg⟩ := exists_quasiIso_nestedComplex U V E f hf
  exact ⟨U.isOpenEmbedding.functor.obj V, ⟨⟨x, hxU⟩, hxV, rfl⟩, nestedComplex U V P,
    isStrictlyPerfect_nestedComplex U V hP, g, hg⟩

end AlgebraicGeometry.RingedSpace

end
