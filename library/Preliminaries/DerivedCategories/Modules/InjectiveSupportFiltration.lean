/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Colimits
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorsTriangle
public import Preliminaries.DerivedCategories.PostnikovSystems
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.Order.Zorn
public import Preliminaries.DerivedCategories.Modules.ResidueFieldComplex
public import Preliminaries.DerivedCategories.Modules.SectionsWithSupport

/-!
# The filtration of a complex of injectives by supports

Let `R` be a Noetherian ring and `X` a complex of injective `R`-modules.  For a set `T` of primes,
the sections of `X` with support in `T` are a subcomplex of `X`.  The part of `X` at a prime `p` is
the quotient of the sections with support in the closure of `p` by those with support in the
closure of `p` without `p`; its terms are direct sums of copies of the injective hull of `R / p`.
If the parts of `X` at all primes lie in a localizing subcategory of `D(R)`, then so does `X`.

## Main definitions

* `DCAG.SubcomplexEnlargement.supportFamily X T`: the sections of `X` with support in `T`.
* `DCAG.SubcomplexEnlargement.primePart X p`: the part of `X` at `p`.

## Main results

* `DCAG.SubcomplexEnlargement.prop_Q_obj_of_primePart`: a complex of injective modules lies in a
  localizing subcategory if its parts at all primes do ([Nee92, Lemma 2.10]).

## References

* [Nee92] A. Neeman, *The chromatic tower for `D(R)`*, Topology 31 (1992), Section 2.

## Tags

derived category, localizing subcategory, support, injective module
-/

@[expose] public section

universe u w

open CategoryTheory Limits Pretriangulated DCAG.LocalCohomology

namespace DCAG.SubcomplexEnlargement

variable {R : Type u} [CommRing R] (X : CochainComplex (ModuleCat.{u} R) ℤ)

noncomputable section

/-- The sections with support in `T` of a complex of modules, as a subcomplex. -/
def supportFamily (T : Set (PrimeSpectrum R)) : SubcomplexFamily X :=
  ⟨fun i ↦ sectionsWithSupportIn R T (X.X i), fun i j x hx ↦
    (((sectionsWithSupportInFunctor.{u, u} R T).map (X.d i j)).hom ⟨x, hx⟩).2⟩

/-- An element of $X^i$ is a section with support in `T` if and only if `T` contains the closed set
defined by the annihilator of the element. -/
theorem mem_supportFamily {T : Set (PrimeSpectrum R)} {i : ℤ} {x : X.X i} :
    x ∈ (supportFamily X T).1 i ↔ PrimeSpectrum.zeroLocus (Ideal.torsionOf R _ x : Set R) ⊆ T :=
  mem_sectionsWithSupportIn_iff _ _ _ _

/-- The subcomplex of sections with support in `T` increases with `T`. -/
theorem supportFamily_mono : Monotone (supportFamily X) := fun _ _ h _ _ hx ↦
  (mem_supportFamily X).2 (((mem_supportFamily X).1 hx).trans h)

/-- Every element has support in the set of all primes. -/
theorem supportFamily_univ : supportFamily X Set.univ = .top X :=
  Subtype.ext (funext fun _ ↦ eq_top_iff.2 fun _ _ ↦
    (mem_supportFamily X).2 (Set.subset_univ _))

/-- The part at `p` of a complex: the sections with support in the closure of `p` modulo those with
support in the closure of `p` without `p`. -/
def primePart (p : PrimeSpectrum R) : CochainComplex (ModuleCat.{u} R) ℤ :=
  subquotient (supportFamily X (PrimeSpectrum.zeroLocus p.asIdeal \ {p}))
    (supportFamily X (PrimeSpectrum.zeroLocus p.asIdeal)) (supportFamily_mono X Set.sdiff_subset)

variable [IsNoetherianRing R] (hX : ∀ i, Injective (X.X i))

include hX in
/-- The part of a complex of injectives at `p` is the quotient of its sections with support in
`T ∪ {p}` by those with support in `T`, for `p` outside `T` such that `T` and `T ∪ {p}` are stable
under specialization. -/
theorem nonempty_primePart_iso {T : Set (PrimeSpectrum R)} {p : PrimeSpectrum R}
    (hT : StableUnderSpecialization T) (hpT : p ∉ T)
    (hT' : StableUnderSpecialization (insert p T)) :
    Nonempty (primePart X p ≅ subquotient (supportFamily X T) (supportFamily X (insert p T))
      (supportFamily_mono X (Set.subset_insert _ _))) := by
  have hV : PrimeSpectrum.zeroLocus p.asIdeal ⊆ insert p T := fun q hq ↦
    hT' ((PrimeSpectrum.le_iff_specializes p q).1 hq) (Set.mem_insert _ _)
  have hV' : PrimeSpectrum.zeroLocus p.asIdeal \ {p} ⊆ T := fun q hq ↦ (hV hq.1).resolve_left hq.2
  have := isIso_subquotientMap (supportFamily_mono X Set.sdiff_subset)
    (supportFamily_mono X (Set.subset_insert p T)) (supportFamily_mono X hV')
    (supportFamily_mono X hV) (fun i x hx hx' ↦ (mem_supportFamily X).2 fun q hq ↦
      ⟨(mem_supportFamily X).1 hx hq, fun h ↦ hpT (h ▸ (mem_supportFamily X).1 hx' hq)⟩)
    fun i x hx ↦
      have := hX i
      exists_mem_zeroLocus_sub_mem_sectionsWithSupportIn (X.X i) hT hpT hT' hx
  exact ⟨(asIso (subquotientMap (supportFamily_mono X Set.sdiff_subset)
    (supportFamily_mono X (Set.subset_insert p T)) (supportFamily_mono X hV')
    (supportFamily_mono X hV)) :)⟩

omit [IsNoetherianRing R] in
/-- The closure of `p` without `p` is stable under specialization. -/
theorem _root_.PrimeSpectrum.stableUnderSpecialization_zeroLocus_sdiff (p : PrimeSpectrum R) :
    StableUnderSpecialization (PrimeSpectrum.zeroLocus (p.asIdeal : Set R) \ {p}) := by
  refine fun q r hqr hq ↦
    ⟨(PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization hqr hq.1, ?_⟩
  rintro rfl
  exact hq.2 (le_antisymm ((PrimeSpectrum.le_iff_specializes _ _).2 hqr) hq.1)

omit [IsNoetherianRing R] in
/-- The closure of `p` is the closure without `p` together with `p`. -/
private theorem insert_zeroLocus_sdiff (p : PrimeSpectrum R) :
    insert p (PrimeSpectrum.zeroLocus (p.asIdeal : Set R) \ {p}) =
      PrimeSpectrum.zeroLocus p.asIdeal :=
  Set.insert_sdiff_self_of_mem ((PrimeSpectrum.mem_zeroLocus p _).2 fun _ h ↦ h)

/-- Every element of the part of a complex at `p` is annihilated by a power of `p`. -/
theorem exists_pow_smul_eq_zero_primePart (p : PrimeSpectrum R) (i : ℤ) (x : (primePart X p).X i) :
    ∃ n : ℕ, ∀ a ∈ p.asIdeal ^ n, a • x = 0 := by
  have hT := PrimeSpectrum.stableUnderSpecialization_zeroLocus_sdiff p
  have hT' := insert_zeroLocus_sdiff p
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨n, hn⟩ := exists_pow_smul_mem_sectionsWithSupportIn hT (fun h ↦ h.2 rfl)
    (x := x.1) (hT'.symm ▸ x.2)
  exact ⟨n, fun a ha ↦ (Submodule.Quotient.mk_eq_zero _).2 (hn a ha)⟩

include hX in
/-- An element outside `p` acts bijectively on the part at `p` of a complex of injectives. -/
theorem bijective_smul_primePart (p : PrimeSpectrum R) {s : R} (hs : s ∉ p.asIdeal) (i : ℤ) :
    Function.Bijective fun x : (primePart X p).X i ↦ s • x := by
  have hT' := insert_zeroLocus_sdiff p
  have hpT : p ∉ PrimeSpectrum.zeroLocus (p.asIdeal : Set R) \ {p} := fun h ↦ h.2 rfl
  refine ⟨(injective_iff_map_eq_zero (LinearMap.lsmul R ((primePart X p).X i) s)).2 fun x hx ↦ ?_,
    fun x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (mem_sectionsWithSupportIn_of_smul_mem hpT hs
      (hT'.symm ▸ x.2) ((Submodule.Quotient.mk_eq_zero (((supportFamily X _).1 i).submoduleOf _)).1
        hx))
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have := hX i
    obtain ⟨y, hy, hxy⟩ := exists_smul_sub_mem_sectionsWithSupportIn (X.X i)
      (hT'.symm ▸ (PrimeSpectrum.isClosed_zeroLocus _).stableUnderSpecialization) hpT hs
      (x := x.1) (hT'.symm ▸ x.2)
    have hy' : y ∈ (supportFamily X (PrimeSpectrum.zeroLocus p.asIdeal)).1 i := hT' ▸ hy
    exact ⟨Submodule.Quotient.mk ⟨y, hy'⟩, (Submodule.Quotient.eq (((supportFamily X
      (PrimeSpectrum.zeroLocus p.asIdeal \ {p})).1 i).submoduleOf ((supportFamily X
        (PrimeSpectrum.zeroLocus p.asIdeal)).1 i)) (x := s • (⟨y, hy'⟩ : (supportFamily X
          (PrimeSpectrum.zeroLocus p.asIdeal)).1 i)) (y := x)).2 hxy⟩

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R))) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms] [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)]

omit [IsNoetherianRing R] [∀ J : Type u, P.IsClosedUnderColimitsOfShape (Discrete J)] in
/-- The sections with empty support lie in every triangulated subcategory, being zero. -/
theorem prop_supportFamily_empty : P (DerivedCategory.Q.obj (supportFamily X ∅).toComplex) := by
  refine P.prop_of_isZero (DerivedCategory.Q.map_isZero ?_)
  refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun i ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
  have h := PrimeSpectrum.zeroLocus_empty_iff_eq_top.1
    (Set.subset_empty_iff.1 ((mem_supportFamily X).1 x.2))
  exact (one_smul R _).symm.trans ((Ideal.eq_top_iff_one _).1 h)

/-- The specialization stable sets `T` for which the sections of `X` with support in `T` lie in a
localizing subcategory are closed under unions of non-empty chains. -/
theorem prop_supportFamily_sUnion (c : Set (Set (PrimeSpectrum R)))
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    (h : ∀ T ∈ c, StableUnderSpecialization T ∧
      P (DerivedCategory.Q.obj (supportFamily X T).toComplex)) :
    P (DerivedCategory.Q.obj (supportFamily X (⋃₀ c)).toComplex) := by
  have := hne.to_subtype
  have : IsDirectedOrder c := ⟨fun S T ↦ (hc.total S.2 T.2).elim (fun h ↦ ⟨T, h, le_rfl⟩)
    fun h ↦ ⟨S, le_rfl, h⟩⟩
  refine prop_Q_obj_toComplex_of_directed P (fun T : c ↦ supportFamily X T.1)
    (fun _ _ h ↦ supportFamily_mono X h) _
    (fun T ↦ supportFamily_mono X (Set.subset_sUnion_of_mem T.2)) (fun i x hx ↦ ?_)
    fun T ↦ (h T.1 T.2).2
  exact exists_mem_sectionsWithSupportIn_of_iUnion (fun T : c ↦ T.1) (fun T ↦ (h T.1 T.2).1)
    (directed_of_isDirected_le fun _ _ h ↦ h) (Set.sUnion_eq_iUnion ▸ hx)

include hX in
/-- **[Nee92, Lemma 2.10]**: let `X` be a complex of injective modules over a Noetherian ring.  If
the parts of `X` at all primes lie in a localizing subcategory of `D(R)`, then so does `X`. -/
theorem prop_Q_obj_of_primePart (h : ∀ p, P (DerivedCategory.Q.obj (primePart X p))) :
    P (DerivedCategory.Q.obj X) := by
  let A : Set (Set (PrimeSpectrum R)) := {T | StableUnderSpecialization T ∧
    P (DerivedCategory.Q.obj (supportFamily X T).toComplex)}
  obtain ⟨T, hT⟩ := zorn_subset A fun c hcA hc ↦ by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, ⟨stableUnderSpecialization_empty, prop_supportFamily_empty X P⟩, by simp⟩
    · exact ⟨⋃₀ c, ⟨stableUnderSpecialization_sUnion c fun T hT ↦ (hcA hT).1,
        prop_supportFamily_sUnion X P c hc hne hcA⟩, fun T hT ↦ Set.subset_sUnion_of_mem hT⟩
  suffices hu : T = Set.univ by
    exact P.prop_of_iso (DerivedCategory.Q.mapIso (SubcomplexFamily.topIso X))
      (supportFamily_univ X ▸ hu ▸ hT.prop.2)
  by_contra hu
  have : WellFoundedGT (PrimeSpectrum R) := StrictMono.wellFoundedGT (f := PrimeSpectrum.asIdeal)
    fun _ _ h ↦ h
  obtain ⟨p, hpT, hp⟩ := wellFounded_gt.has_min Tᶜ ((Set.ne_univ_iff_exists_notMem T).1 hu)
  have hT' : StableUnderSpecialization (insert p T) := by
    rintro q r hqr (rfl | hq)
    · by_cases h : r ∈ T
      · exact Or.inr h
      · exact Or.inl
          (eq_of_le_of_not_lt ((PrimeSpectrum.le_iff_specializes _ _).2 hqr) (hp r h)).symm
    · exact Or.inr (hT.prop.1 hqr hq)
  obtain ⟨e⟩ := nonempty_primePart_iso X hX hT.prop.1 hpT hT'
  exact hpT (hT.le_of_ge ⟨hT', prop_Q_obj_toComplex_of_subquotient P _ _ _ hT.prop.2
    (P.prop_of_iso (DerivedCategory.Q.mapIso e) (h p))⟩ (Set.subset_insert _ _)
      (Set.mem_insert _ _))

include hX in
/-- The part at `p` of a complex of injectives lies in every localizing subcategory that contains
the residue field at `p`. -/
theorem prop_Q_obj_primePart (p : PrimeSpectrum R)
    (hκ : P ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of R p.asIdeal.ResidueField))) :
    P (DerivedCategory.Q.obj (primePart X p)) :=
  DerivedCategory.prop_Q_obj_of_exists_pow_smul_eq_zero P p.asIdeal hκ _
    (exists_pow_smul_eq_zero_primePart X p) fun _ hs i ↦ bijective_smul_primePart X hX p hs i

end

end DCAG.SubcomplexEnlargement
