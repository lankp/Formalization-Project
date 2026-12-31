/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Locality/AbelianCohomologySheafOnSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Geometry.RingedSpace.SheafedSpace
public import Mathlib.Topology.Spectral.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import Preliminaries.DerivedCategories.RightDerivedCoEdge
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Cohomology sheaves of a complex of abelian sheaves are locally computed by sections

Let `K` be a cochain complex of abelian sheaves on a space `Y`.  A class in `Hⁿ(Γ(U, K))` gives the
zero section of the cohomology sheaf `Hⁿ(K)` over `U` if and only if it vanishes on the members of
an open cover of `U`.

## Main definitions

* `secAb U`, `resAb h`: sections of abelian sheaves over an open subset, and their restriction.

## Main results

* `isLocallySurjective_of_epi`: an epimorphism of abelian sheaves is locally surjective.
* `exists_map_eq_res_of_exact`: a section killed by the second map of an exact sequence of abelian
  sheaves comes, locally, from the first term.
* `map_homologyπ_eq_zero_iff`: a section of `Zⁿ K` gives the zero section of `Hⁿ K` if and only if
  it is locally a boundary.
* `homologyToMapHomology_eq_zero_iff`: the same for classes in `Hⁿ(Γ(U, K))`.

## References

* [Stacks Project, Tag 01E4](https://stacks.math.columbia.edu/tag/01E4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.RightDerivedCoEdge

universe u v w u₂

namespace DCAG.Cohomology.AbelianHigherDirectImage

section Functoriality

variable {B : Type u₂} [Category.{v} B] [Abelian B] {D : Type w} [Category.{u} D] [Abelian D]
  {Q Q' : B ⥤ D} [Q.Additive] [Q'.Additive] (β : Q ⟶ Q')

/-- **The comparison of cycles is natural in the functor.** -/
lemma mapCycles_comp_cyclesMap (C : CochainComplex B ℕ) (n : ℕ) :
    mapCycles Q C n ≫ HomologicalComplex.cyclesMap
        ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app C) n =
      β.app (C.cycles n) ≫ mapCycles Q' C n := by
  rw [← cancel_mono (((Q'.mapHomologicalComplex (ComplexShape.up ℕ)).obj C).iCycles n),
    Category.assoc, Category.assoc, HomologicalComplex.cyclesMap_i, mapCycles_i_assoc,
    mapCycles_i]
  exact β.naturality (C.iCycles n)

/-- The class in `Hⁿ (Q' C)` of the image under `β` of a cycle of `Q C` is the image under the
homology map of `β` of its class in `Hⁿ (Q C)`. -/
lemma mapCycles_comp_homologyπ_comp_homologyMap (C : CochainComplex B ℕ) (n : ℕ) :
    mapCycles Q C n ≫ ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj C).homologyπ n ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex β (ComplexShape.up ℕ)).app C) n =
    β.app (C.cycles n) ≫ mapCycles Q' C n ≫
      ((Q'.mapHomologicalComplex (ComplexShape.up ℕ)).obj C).homologyπ n := by
  rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    mapCycles_comp_cyclesMap, Category.assoc]

end Functoriality

/-- An isomorphism of abelian groups sends only `0` to `0`. -/
lemma eq_zero_iff_of_isIso {A A' : AddCommGrpCat.{w}} (g : A ⟶ A') [IsIso g] (x : ToType A) :
    g x = 0 ↔ x = 0 :=
  map_eq_zero_iff (ConcreteCategory.hom g) (ConcreteCategory.bijective_of_isIso g).1

section Boundaries

variable {B : Type u₂} [Category.{v} B] [Abelian B]

/-- **A cycle has vanishing homology class in the complex of sections exactly when it is a
boundary there**, for a left exact functor `Q`. -/
lemma homologyπ_mapCycles_eq_zero_iff (Q : B ⥤ AddCommGrpCat.{w}) [Q.Additive]
    [PreservesFiniteLimits Q] (C : CochainComplex B ℕ) (n : ℕ) (z : Q.obj (C.cycles n)) :
    ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj C).homologyπ n
        (mapCycles Q C n z) = 0 ↔
      ∃ t : Q.obj (C.X ((ComplexShape.up ℕ).prev n)),
        Q.map (C.toCycles ((ComplexShape.up ℕ).prev n) n) t = z := by
  let i := (ComplexShape.up ℕ).prev n
  let QC := (Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj C
  have hex : (ShortComplex.mk _ _ (QC.toCycles_comp_homologyπ i n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (QC.homologyIsCokernel i n rfl)
  have hcomp : Q.map (C.toCycles i n) ≫ mapCycles Q C n = QC.toCycles i n := by
    rw [← toCycles_comp_mapCyclesIso_inv Q C i n, Category.assoc,
      ← mapCyclesIso_hom Q C n, Iso.inv_hom_id, Category.comp_id]
  have hkey (t : Q.obj (C.X i)) : mapCycles Q C n (Q.map (C.toCycles i n) t) =
      QC.toCycles i n t := by
    rw [← ConcreteCategory.comp_apply, hcomp]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨t, ht⟩ := (ShortComplex.ab_exact_iff _).1 hex (mapCycles Q C n z) h
    exact ⟨t, (AddCommGrpCat.mono_iff_injective (mapCycles Q C n)).1 inferInstance
      ((hkey t).trans ht)⟩
  · rintro ⟨t, rfl⟩
    rw [hkey t, ← ConcreteCategory.comp_apply, QC.toCycles_comp_homologyπ i n]
    exact AddMonoidHom.zero_apply _

end Boundaries

section Space

/-- On an essentially small site, the maps inverted by sheafification of abelian presheaves are
exactly the locally bijective ones. -/
private theorem siteW {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [EssentiallySmall.{w} C] : J.WEqualsLocallyBijective AddCommGrpCat.{w} := by
  let : ((equivSmallModel.{w} C).inverse.inducedTopology J).WEqualsLocallyBijective
      AddCommGrpCat.{w} := inferInstance
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v, _, u, _, w} J

variable {Y : Type u} [TopologicalSpace Y]

/-- **The maps of abelian presheaves on a topological space inverted by sheafification are the
locally bijective ones**, in any coefficient universe containing that of the space. -/
theorem abelianSheafWEqualsLocallyBijective :
    (Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
  siteW _

/-- Sections of an abelian sheaf on `Y` over an open subset. -/
abbrev secAb (U : Opens Y) :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} :=
  (sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat.{w}).obj (op U)

/-- Restriction of sections of abelian sheaves along an inclusion of open subsets. -/
abbrev resAb {U V : Opens Y} (h : V ≤ U) : secAb.{u, w} U ⟶ secAb.{u, w} V :=
  (sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat.{w}).map (homOfLE h).op

/-- Restriction of sections commutes with a map of abelian sheaves, read on elements. -/
lemma resAb_naturality_apply {U V : Opens Y} (h : V ≤ U)
    {A A' : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{w}} (φ : A ⟶ A')
    (a : (secAb.{u, w} U).obj A) :
    (resAb.{u, w} h).app A' ((secAb.{u, w} U).map φ a) =
      (secAb.{u, w} V).map φ ((resAb.{u, w} h).app A a) := by
  rw [← ConcreteCategory.comp_apply, (resAb.{u, w} h).naturality φ,
    ConcreteCategory.comp_apply]

variable [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v}]

omit [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v}] in
/-- **Two sections of an abelian sheaf that agree locally agree.** -/
theorem eq_of_locally_eq
    {H : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v}} {U : Opens Y}
    (s t : (secAb.{u, max u v} U).obj H)
    (h : ∀ y ∈ U, ∃ (V : Opens Y) (hV : V ≤ U), y ∈ V ∧
      (resAb.{u, max u v} hV).app H s = (resAb.{u, max u v} hV).app H t) :
    s = t := by
  have hsep : Presieve.IsSeparated (Opens.grothendieckTopology Y)
      (H.obj ⋙ forget AddCommGrpCat.{max u v}) := by
    apply Presieve.IsSheaf.isSeparated
    rw [← isSheaf_iff_isSheaf_of_type]
    exact ((sheafCompose _ (forget AddCommGrpCat.{max u v})).obj H).property
  have hmem : Presheaf.equalizerSieve (F := H.obj) (X := op U) s t
      ∈ Opens.grothendieckTopology Y U := by
    intro y hy
    obtain ⟨V, hV, hyV, hst⟩ := h y hy
    exact ⟨V, homOfLE hV, hst, hyV⟩
  exact (hsep _ hmem).ext (fun _ _ hf ↦ hf)

/-- **An epimorphism of abelian sheaves on a topological space is locally surjective.** -/
theorem isLocallySurjective_of_epi
    {G H : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v}} (φ : G ⟶ H) [Epi φ] :
    Sheaf.IsLocallySurjective φ := by
  have := abelianSheafWEqualsLocallyBijective.{u, v} (Y := Y)
  exact (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{max u v} φ).mpr inferInstance

/-- **Local exactness on sections.** Let `S₁ ⟶ S₂ ⟶ S₃` be an exact sequence of abelian sheaves.
Each point of `U` has a neighbourhood on which a given section of `S₂` over `U` with image `0` in
`S₃` is the image of a section of `S₁`. -/
theorem exists_map_eq_res_of_exact
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v})} (hS : S.Exact)
    {U : Opens Y} (z : (secAb.{u, max u v} U).obj S.X₂) (hz : (secAb.{u, max u v} U).map S.g z = 0)
    {y : Y} (hy : y ∈ U) :
    ∃ (V : Opens Y) (hV : V ≤ U), y ∈ V ∧ ∃ t : (secAb.{u, max u v} V).obj S.X₁,
      (secAb.{u, max u v} V).map S.f t = (resAb.{u, max u v} hV).app S.X₂ z := by
  have hker := (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk S.iCycles S.g S.iCycles_g)
    S.cyclesIsKernel).map_of_mono_of_preservesKernel (secAb.{u, max u v} U)
      inferInstance inferInstance
  obtain ⟨c, rfl⟩ := (ShortComplex.ab_exact_iff _).1 hker z hz
  have := hS.epi_toCycles
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) S.toCycles.hom :=
    isLocallySurjective_of_epi.{u, v} S.toCycles
  have hmem : Presheaf.imageSieve S.toCycles.hom c ∈ Opens.grothendieckTopology Y U :=
    Presheaf.imageSieve_mem _ S.toCycles.hom (U := op U) c
  obtain ⟨V, g, hg, hyV⟩ := hmem y hy
  have h : (secAb.{u, max u v} V).map S.toCycles (Presheaf.localPreimage S.toCycles.hom c g hg) =
      (resAb.{u, max u v} g.le).app S.cycles c :=
    Presheaf.app_localPreimage S.toCycles.hom c g hg
  refine ⟨V, g.le, hyV, Presheaf.localPreimage S.toCycles.hom c g hg, ?_⟩
  refine .trans ?_ (resAb_naturality_apply.{u, max u v} g.le S.iCycles c).symm
  rw [← h, ← ConcreteCategory.comp_apply, ← Functor.map_comp, S.toCycles_i]

/-- **A section of the cycles of a complex of abelian sheaves induces the zero section of the
cohomology sheaf exactly when it is locally a boundary.** -/
theorem map_homologyπ_eq_zero_iff
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v}) ℕ)
    (n : ℕ) (U : Opens Y) (z : (secAb.{u, max u v} U).obj (K.cycles n)) :
    (secAb.{u, max u v} U).map (K.homologyπ n) z = 0 ↔
      ∀ y ∈ U, ∃ (V : Opens Y) (hV : V ≤ U), y ∈ V ∧
        ∃ t : (secAb.{u, max u v} V).obj (K.X ((ComplexShape.up ℕ).prev n)),
          (secAb.{u, max u v} V).map (K.toCycles ((ComplexShape.up ℕ).prev n) n) t =
            (resAb.{u, max u v} hV).app (K.cycles n) z := by
  refine ⟨fun hz y hy ↦ exists_map_eq_res_of_exact.{u, v} (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ _ n)) (K.homologyIsCokernel _ n rfl)) z hz hy,
    fun h ↦ eq_of_locally_eq.{u, v} _ 0 fun y hy ↦ ?_⟩
  obtain ⟨V, hV, hyV, t, ht⟩ := h y hy
  refine ⟨V, hV, hyV, ?_⟩
  rw [resAb_naturality_apply, ← ht, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    K.toCycles_comp_homologyπ, Functor.map_zero, map_zero]
  exact AddMonoidHom.zero_apply _

/-- The restriction to `V` of the class of a cycle `z` over `U` vanishes exactly when `z` is a
boundary over `V`. -/
private theorem homologyMap_resAb_homologyπ_eq_zero_iff
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v}) ℕ)
    (n : ℕ) {U V : Opens Y} (hV : V ≤ U) (z : (secAb.{u, max u v} U).obj (K.cycles n)) :
    HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex (resAb.{u, max u v} hV)
        (ComplexShape.up ℕ)).app K) n
      ((((secAb.{u, max u v} U).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ n
        (mapCycles (secAb.{u, max u v} U) K n z)) = 0 ↔
      ∃ t : (secAb.{u, max u v} V).obj (K.X ((ComplexShape.up ℕ).prev n)),
        (secAb.{u, max u v} V).map (K.toCycles ((ComplexShape.up ℕ).prev n) n) t =
          (resAb.{u, max u v} hV).app (K.cycles n) z := by
  rw [← homologyπ_mapCycles_eq_zero_iff (secAb.{u, max u v} V) K n]
  exact Eq.congr_left <| ConcreteCategory.congr_hom
    (mapCycles_comp_homologyπ_comp_homologyMap (resAb.{u, max u v} hV) K n) z

/-- **A cohomology class of the complex of sections induces the zero section of the cohomology
sheaf exactly when it vanishes on the members of an open cover.** -/
theorem homologyToMapHomology_eq_zero_iff
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v}) ℕ)
    (n : ℕ) (U : Opens Y)
    (ζ : (((secAb.{u, max u v} U).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology n) :
    homologyToMapHomology (secAb.{u, max u v} U) K n ζ = 0 ↔
      ∀ y ∈ U, ∃ (V : Opens Y) (hV : V ≤ U), y ∈ V ∧
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (resAb.{u, max u v} hV)
            (ComplexShape.up ℕ)).app K) n ζ = 0 := by
  obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
    ((((secAb.{u, max u v} U).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ
      n)).1 inferInstance ζ
  obtain ⟨z, rfl⟩ := (AddCommGrpCat.epi_iff_surjective
    (mapCycles (secAb.{u, max u v} U) K n)).1 inferInstance c
  have h : homologyToMapHomology (secAb.{u, max u v} U) K n
      ((((secAb.{u, max u v} U).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ n
        (mapCycles (secAb.{u, max u v} U) K n z)) =
          (secAb.{u, max u v} U).map (K.homologyπ n) z := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      mapCycles_comp_homologyπ_comp_homologyToMapHomology]
  rw [h, map_homologyπ_eq_zero_iff]
  exact forall₂_congr fun y _ ↦ exists₂_congr fun V hV ↦
    and_congr_right' (homologyMap_resAb_homologyπ_eq_zero_iff K n hV z).symm

end Space

end DCAG.Cohomology.AbelianHigherDirectImage

end
