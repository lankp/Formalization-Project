/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/GeneralizationsOfCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.VanishingFromSurjectiveRestrictions
public import Preliminaries.CohomologyOfSheaves.CompactSubset.ClosedMapIso
public import Preliminaries.CohomologyOfSheaves.CompactSubset.FlasqueSoft
public import Preliminaries.CohomologyOfSheaves.SpectralLimitVertex.VanishingFromCechAcyclicity
public import Preliminaries.Topology.Spectral.CompactOpenNeighborhood

/-!
# Cohomology of a quasi-compact subset stable under generalization of a spectral space

Let `X` be a spectral space, `K` a quasi-compact subset stable under generalization, and `F` a sheaf
of abelian groups on `X`. The canonical map

`colim_{K ⊆ U open} H^p(U, F) ⟶ H^p(K, F|_K)`

is an isomorphism in every degree. In particular this holds for the set of generalizations of the
points of a quasi-compact subset ([Stacks, Tag 0A3D]).

## Main results

* `DCAG.Topology.exists_ambientSection_eq_of_isStableCompact`: a section of `F|_S` over an open of
  `S` whose image in `X` is quasi-compact and stable under generalization comes from a section of
  `F` on an open neighbourhood of this image.
* `DCAG.Topology.surjective_subsetSectionsMap_of_isStableCompact`: the canonical map is surjective
  in degree zero.
* `DCAG.Topology.isZero_cohomologyPresheaf_pullback_of_injective_of_isStableCompact`:
  `H^p(K, I|_K) = 0` for `p > 0` and `I` injective.
* `DCAG.Topology.isIso_cohomologyOfClosedMap_of_isStableCompact`: the canonical map is an
  isomorphism.

## References

* [Stacks Project, Tag 0A3D](https://stacks.math.columbia.edu/tag/0A3D)
* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 0A31](https://stacks.math.columbia.edu/tag/0A31)
* [Stacks Project, Tag 0A36](https://stacks.math.columbia.edu/tag/0A36)
* [Stacks Project, Tag 01EW](https://stacks.math.columbia.edu/tag/01EW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat Abelian
open DCAG.Cohomology.FreeYoneda

namespace DCAG.Topology

universe v u

noncomputable section

/-! ### The quasi-compact open neighbourhoods of a stable-compact subset -/

namespace StableCompact

variable {X : Type u} [TopologicalSpace X] [SpectralSpace X]

/-- A quasi-compact subset stable under generalization is the intersection of its quasi-compact
open neighbourhoods. -/
theorem eq_iInter (K : Set X) (hK : SpectralSubset.IsStableCompact K) :
    K = ⋂ U : SpectralSubset.CompactOpenNeighborhood K, (U : Set X) := by
  have hKgen : K = SpectralSubset.generalizationsOf K := by
    ext x
    exact ⟨fun hx ↦ ⟨x, hx, specializes_refl x⟩, fun ⟨_, hy, hxy⟩ ↦ hK.2 hxy hy⟩
  exact hKgen.trans
    (SpectralSubset.generalizationsOf_eq_iInter_compactOpenNeighborhood K hK.1)

/-- Membership in a quasi-compact subset stable under generalization is membership in all of its
quasi-compact open neighbourhoods. -/
theorem mem_iff (K : Set X) (hK : SpectralSubset.IsStableCompact K) (x : X) :
    x ∈ K ↔ ∀ U : SpectralSubset.CompactOpenNeighborhood K, x ∈ (U : Set X) :=
  (Set.ext_iff.1 (eq_iInter K hK) x).trans Set.mem_iInter

/-- The quasi-compact open neighbourhoods of a subset of a spectral space are codirected. -/
theorem directed (K : Set X) :
    Directed (· ⊇ ·) fun U : SpectralSubset.CompactOpenNeighborhood K ↦ (U : Set X) := fun U V ↦
  (directed_of (· ≥ ·) U V).imp fun _ h ↦ ⟨h.1, h.2⟩

/-- Every open subset containing a quasi-compact subset stable under generalization already
contains one of its quasi-compact open neighbourhoods. -/
theorem exists_subset (K : Set X) (hK : SpectralSubset.IsStableCompact K) {A : Set X}
    (hA : IsOpen A) (hKA : K ⊆ A) :
    ∃ U : SpectralSubset.CompactOpenNeighborhood K, (U : Set X) ⊆ A :=
  SpectralSubset.exists_subset_of_subset_isOpen
    (fun U : SpectralSubset.CompactOpenNeighborhood K ↦ (U : Set X))
    (fun U ↦ ⟨U.2.1, U.2.2.1⟩)
    (fun U V ↦ (directed K U V).imp fun _ h ↦ Set.subset_inter h.1 h.2) K
    (eq_iInter K hK) A hA hKA

/-- If an open set contains the part of a quasi-compact subset `K` stable under generalization
lying in two quasi-compact opens `N₁` and `N₂`, then it already contains the part of one
quasi-compact open neighbourhood of `K` lying in `N₁` and `N₂`. -/
theorem exists_inter_subset (K : Set X) (hK : SpectralSubset.IsStableCompact K) {N₁ N₂ : Set X}
    (hN₁ : IsOpen N₁) (hc₁ : IsCompact N₁) (hN₂ : IsOpen N₂) (hc₂ : IsCompact N₂) {A : Set X}
    (hA : IsOpen A) (hKA : K ∩ N₁ ∩ N₂ ⊆ A) :
    ∃ U : SpectralSubset.CompactOpenNeighborhood K, (U : Set X) ∩ N₁ ∩ N₂ ⊆ A := by
  refine SpectralSubset.exists_subset_of_subset_isOpen
    (fun U : SpectralSubset.CompactOpenNeighborhood K ↦ (U : Set X) ∩ N₁ ∩ N₂)
    (fun U ↦ ⟨(U.2.1.inter hN₁).inter hN₂,
      QuasiSeparatedSpace.inter_isCompact _ _ (U.2.1.inter hN₁)
        (QuasiSeparatedSpace.inter_isCompact _ _ U.2.1 U.2.2.1 hN₁ hc₁) hN₂ hc₂⟩)
    (fun U V ↦ (directed K U V).imp fun _ h ↦ fun x hx ↦
      ⟨⟨⟨h.1 hx.1.1, hx.1.2⟩, hx.2⟩, ⟨⟨h.2 hx.1.1, hx.1.2⟩, hx.2⟩⟩)
    _ ?_ A hA hKA
  ext x
  simp only [Set.mem_iInter, Set.mem_inter_iff]
  refine ⟨fun hx U ↦ ⟨⟨(mem_iff K hK x).1 hx.1.1 U, hx.1.2⟩, hx.2⟩, fun hx ↦ ?_⟩
  exact ⟨⟨(mem_iff K hK x).2 fun U ↦ (hx U).1.1, (hx (Classical.arbitrary _)).1.2⟩,
    (hx (Classical.arbitrary _)).2⟩

end StableCompact

/-! ### Sections along a stable-compact subset -/

section Sections

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type v}
variable [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{v} C FC]
variable [HasColimits C] [HasLimits C] [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable {X : TopCat.{v}} [SpectralSpace X]

omit [SpectralSpace X] in
/-- The image in `X` of a quasi-compact open of a quasi-compact, generalization-stable subset is
again quasi-compact and stable under generalization. -/
theorem isStableCompact_image_of_isCompact {K : Set X}
    (hK : SpectralSubset.IsStableCompact K) {V : Opens (TopCat.of K)}
    (hV : IsCompact (V : Set (TopCat.of K))) :
    SpectralSubset.IsStableCompact (Subtype.val '' (V : Set (TopCat.of K))) := by
  obtain ⟨Ω, hΩ, hVΩ⟩ := isOpen_induced_iff.1 V.isOpen
  have himg : Subtype.val '' (V : Set (TopCat.of K)) = K ∩ Ω := by
    rw [← hVΩ]
    exact Subtype.image_preimage_coe K Ω
  refine ⟨hV.image continuous_subtype_val, ?_⟩
  rw [himg]
  exact fun x y hxy hy ↦ ⟨hK.2 hxy hy.1, hxy.mem_open hΩ hy.2⟩

/-- Let `K` be a quasi-compact subset stable under generalization of a spectral space, and `a i`
finitely many sections of a sheaf on quasi-compact opens `N i` whose germs agree at the points of
`K`. Then there is an open neighbourhood `M` of `K` such that the restrictions of the `a i` to the
`M ∩ N i` agree on the intersections. -/
theorem exists_neighborhood_isCompatible (F : X.Sheaf C) {K : Set X}
    (hK : SpectralSubset.IsStableCompact K) {ι : Type*} [Finite ι] (N : ι → Opens X)
    (hN : ∀ i, IsCompact (N i : Set X)) (a : ∀ i, ToType (F.presheaf.obj (op (N i))))
    (ha : ∀ i j w, w ∈ K → ∀ (hi : w ∈ N i) (hj : w ∈ N j),
      F.presheaf.germ (N i) w hi (a i) = F.presheaf.germ (N j) w hj (a j)) :
    ∃ M : Opens X, K ⊆ M ∧ TopCat.Presheaf.IsCompatible F.presheaf (fun i ↦ M ⊓ N i)
      fun i ↦ F.presheaf.map (homOfLE (inf_le_right : M ⊓ N i ≤ N i)).op (a i) := by
  have hpair (i j : ι) : ∃ (U : SpectralSubset.CompactOpenNeighborhood K) (A : Opens X)
      (f : A ⟶ N i) (g : A ⟶ N j), (U : Set X) ∩ N i ∩ N j ⊆ A ∧
        F.presheaf.map f.op (a i) = F.presheaf.map g.op (a j) := by
    obtain ⟨A, hKA, f, g, hA⟩ := exists_opens_restrict_eq_of_germ_eqOn F (a i) (a j)
      (T := K ∩ N i ∩ N j) (fun _ hx ↦ hx.1.2) (fun _ hx ↦ hx.2)
      fun w hw ↦ ha i j w hw.1.1 hw.1.2 hw.2
    obtain ⟨U, hU⟩ := StableCompact.exists_inter_subset K hK (N i).isOpen (hN i) (N j).isOpen
      (hN j) A.isOpen hKA
    exact ⟨U, A, f, g, hU, hA⟩
  choose U A f g hU hA using hpair
  obtain ⟨m, hm⟩ := (StableCompact.directed K).finite_le fun p : ι × ι ↦ U p.1 p.2
  refine ⟨⟨m, m.2.1⟩, fun w hw ↦ (StableCompact.mem_iff K hK w).1 hw m, fun i j ↦ ?_⟩
  have hD : (⟨m, m.2.1⟩ ⊓ N i) ⊓ (⟨m, m.2.1⟩ ⊓ N j) ≤ A i j := fun x hx ↦
    hU i j ⟨⟨hm (i, j) hx.1.1, hx.1.2⟩, hx.2.2⟩
  have hres {B D E G : Opens X} (f : B ⟶ E) (g : E ⟶ D) (f' : B ⟶ G) (g' : G ⟶ D)
      (x : ToType (F.presheaf.obj (op D))) : F.presheaf.map f.op (F.presheaf.map g.op x) =
        F.presheaf.map f'.op (F.presheaf.map g'.op x) :=
    (map_op_comp_apply F.presheaf f g (f ≫ g) x).trans
      (map_op_comp_apply F.presheaf f' g' (f ≫ g) x).symm
  exact (hres _ _ (homOfLE hD) (f i j) _).trans
    ((congrArg _ (hA i j)).trans (hres (homOfLE hD) (g i j) _ _ _))

/-- Let `K` be a quasi-compact subset stable under generalization of a spectral space, and `a i`
finitely many sections of a sheaf on quasi-compact opens `N i` that cover `K`, whose germs agree at
the points of `K`. Then there is a section on an open neighbourhood of `K` with these germs. -/
theorem exists_section_germ_eq_of_finite (F : X.Sheaf C) {K : Set X}
    (hK : SpectralSubset.IsStableCompact K) {ι : Type*} [Finite ι] (N : ι → Opens X)
    (hN : ∀ i, IsCompact (N i : Set X)) (hKN : ∀ w ∈ K, ∃ i, w ∈ N i)
    (a : ∀ i, ToType (F.presheaf.obj (op (N i))))
    (ha : ∀ i j w, w ∈ K → ∀ (hi : w ∈ N i) (hj : w ∈ N j),
      F.presheaf.germ (N i) w hi (a i) = F.presheaf.germ (N j) w hj (a j)) :
    ∃ (O : Opens X) (s : ToType (F.presheaf.obj (op O))), ∀ w ∈ K,
      ∃ (hw : w ∈ O) (i : ι) (hi : w ∈ N i),
        F.presheaf.germ O w hw s = F.presheaf.germ (N i) w hi (a i) := by
  obtain ⟨M, hKM, hM⟩ := exists_neighborhood_isCompatible F hK N hN a ha
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing (fun i ↦ M ⊓ N i) _ hM
  refine ⟨⨆ i, M ⊓ N i, s, fun w hw ↦ ?_⟩
  obtain ⟨i, hi⟩ := hKN w hw
  refine ⟨Opens.mem_iSup.2 ⟨i, hKM hw, hi⟩, i, hi, ?_⟩
  rw [← F.presheaf.germ_res_apply (Opens.leSupr (fun i ↦ M ⊓ N i) i) w ⟨hKM hw, hi⟩ s, hs i]
  exact F.presheaf.germ_res_apply (homOfLE (inf_le_right : M ⊓ N i ≤ N i)) w ⟨hKM hw, hi⟩ (a i)

/-- In a spectral space, the neighbourhood `N` of `exists_ambient_repr_of_subset` can be chosen
quasi-compact. -/
theorem exists_isCompact_ambient_repr_of_subset (F : X.Sheaf C) (S : Set X)
    {V : Opens (TopCat.of S)}
    (σ : ToType (((TopCat.Sheaf.pullback C (DCAG.subsetInclusion X S)).obj F).presheaf.obj
      (op V))) (z : TopCat.of S) (hz : z ∈ V) :
    ∃ (N : Opens X) (_ : IsCompact (N : Set X)) (_ : (z : X) ∈ N)
      (hNV : (Opens.map (DCAG.subsetInclusion X S)).obj N ≤ V)
      (a : ToType (F.presheaf.obj (op N))),
      ∀ (w : X) (hwS : w ∈ S) (hwN : w ∈ N),
        ambientStalkHom (DCAG.subsetInclusion X S) F ⟨w, hwS⟩ (F.presheaf.germ N w hwN a) =
          ((TopCat.Sheaf.pullback C (DCAG.subsetInclusion X S)).obj F).presheaf.germ V
            ⟨w, hwS⟩ (hNV hwN) σ := by
  obtain ⟨N₀, hzN₀, hN₀V, a₀, ha₀⟩ := exists_ambient_repr_of_subset F S σ z hz
  obtain ⟨P, ⟨hPo, hPc⟩, hzP, hPN⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hzN₀ N₀.isOpen
  have hPN' : (⟨P, hPo⟩ : Opens X) ≤ N₀ := hPN
  refine ⟨⟨P, hPo⟩, hPc, hzP, fun x hx ↦ hN₀V (hPN' hx),
    F.presheaf.map (homOfLE hPN').op a₀, fun w hwS hwP ↦ ?_⟩
  rw [F.presheaf.germ_res_apply (homOfLE hPN') w hwP a₀]
  exact ha₀ w hwS (hPN' hwP)

/-- Let `X` be a spectral space, `S ⊆ X` a subset and `V` an open of `S` whose image in `X`
is quasi-compact and stable under generalization. Then every section over `V` of the restriction
of a sheaf `F` on `X` to `S` is induced by a section of `F` on an open neighbourhood of that
image. -/
theorem exists_ambientSection_eq_of_isStableCompact (F : X.Sheaf C) (S : Set X)
    {V : Opens (TopCat.of S)}
    (hV : SpectralSubset.IsStableCompact (Subtype.val '' (V : Set (TopCat.of S))))
    (σ : ToType (((TopCat.Sheaf.pullback C (DCAG.subsetInclusion X S)).obj F).presheaf.obj
      (op V))) :
    ∃ (O : Opens X) (h : V ≤ (Opens.map (DCAG.subsetInclusion X S)).obj O)
      (s : ToType (F.presheaf.obj (op O))),
      ambientSection (DCAG.subsetInclusion X S) F h s = σ := by
  choose N hNc hzN hNV a ha using fun z : {z // z ∈ V} ↦
    exists_isCompact_ambient_repr_of_subset F S σ z.1 z.2
  obtain ⟨T, hT⟩ := hV.1.elim_finite_subcover (fun z ↦ (N z : Set X)) (fun z ↦ (N z).isOpen) <| by
    rintro _ ⟨z, hz, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨z, hz⟩, hzN ⟨z, hz⟩⟩
  obtain ⟨O, s, hs⟩ := exists_section_germ_eq_of_finite F hV (fun t : T ↦ N t.1) (fun t ↦ hNc t.1)
    (fun w hw ↦ by simpa using Set.mem_iUnion₂.1 (hT hw)) (fun t ↦ a t.1) <| by
      rintro p q _ ⟨z, -, rfl⟩ hp hq
      exact ambientStalkHom_injective (DCAG.subsetInclusion X S) F z
        ((ha p.1 z z.2 hp).trans (ha q.1 z z.2 hq).symm)
  have hVO : V ≤ (Opens.map (DCAG.subsetInclusion X S)).obj O := fun z hz ↦ (hs z ⟨z, hz, rfl⟩).1
  refine ⟨O, hVO, s, TopCat.Presheaf.section_ext ((TopCat.Sheaf.pullback C
    (DCAG.subsetInclusion X S)).obj F) V _ _ fun z hz ↦ ?_⟩
  obtain ⟨_, t, hzt, hgerm⟩ := hs z ⟨z, hz, rfl⟩
  exact (germ_ambientSection (DCAG.subsetInclusion X S) F hVO z hz s).trans
    ((congrArg (ambientStalkHom (DCAG.subsetInclusion X S) F z) hgerm).trans (ha t.1 z z.2 hzt))

/-- Along a quasi-compact subset `K` stable under generalization, every global section of the
restriction of `F` to `K` comes from a section of `F` on an open neighbourhood of `K`. -/
theorem surjective_subsetSectionsMap_of_isStableCompact (F : X.Sheaf C) {K : Set X}
    (hK : SpectralSubset.IsStableCompact K) :
    Function.Surjective (subsetSectionsMap F K) := by
  intro σ
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.1
  have htop := isStableCompact_image_of_isCompact hK (V := ⊤)
    (by rw [Opens.coe_top]; exact isCompact_univ)
  obtain ⟨O, h, s, hs⟩ := exists_ambientSection_eq_of_isStableCompact F K htop σ
  have hKO : K ⊆ (O : Set X) := fun w hw ↦ h (show (⟨w, hw⟩ : TopCat.of K) ∈ ⊤ from trivial)
  exact ⟨colimit.ι (neighborhoodSections F K) (op (⟨O, hKO⟩ : OpenNhdsSet K)) s,
    (subsetSectionsMap_ι F K (op (⟨O, hKO⟩ : OpenNhdsSet K)) s).trans hs⟩

end Sections

/-! ### Vanishing of the higher cohomology of the restriction of an injective sheaf -/

section Vanishing

variable {X : TopCat.{u}} [SpectralSpace X]

/-- The restriction of a flasque abelian sheaf to a quasi-compact, generalization-stable subset of
a spectral space has surjective restriction maps between quasi-compact opens. -/
theorem surjective_restriction_pullback_of_isFlasque (I : X.Sheaf AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque I] {K : Set X} (hK : SpectralSubset.IsStableCompact K)
    {V V₀ : Opens (TopCat.of K)} (hVV₀ : V ≤ V₀)
    (hV : IsCompact (V : Set (TopCat.of K))) :
    Function.Surjective (((TopCat.Sheaf.pullback AddCommGrpCat.{u}
      (DCAG.subsetInclusion X K)).obj I).presheaf.map (homOfLE hVV₀).op) := by
  intro σ
  obtain ⟨O, hO, s, hs⟩ :=
    exists_ambientSection_eq_of_isStableCompact I K (isStableCompact_image_of_isCompact hK hV) σ
  obtain ⟨s', hs'⟩ := (AddCommGrpCat.epi_iff_surjective _).1
    (TopCat.Presheaf.IsFlasque.epi (F := I.presheaf) (homOfLE (le_top : O ≤ ⊤)).op) s
  have htop : V₀ ≤ (Opens.map (DCAG.subsetInclusion X K)).obj ⊤ := fun _ _ ↦ trivial
  refine ⟨ambientSection (DCAG.subsetInclusion X K) I htop s', ?_⟩
  refine TopCat.Presheaf.section_ext ((TopCat.Sheaf.pullback AddCommGrpCat.{u}
    (DCAG.subsetInclusion X K)).obj I) V _ _ fun z hz ↦ ?_
  have h1 := ((TopCat.Sheaf.pullback AddCommGrpCat.{u}
      (DCAG.subsetInclusion X K)).obj I).presheaf.germ_res_apply (homOfLE hVV₀) z hz
      (ambientSection (DCAG.subsetInclusion X K) I htop s')
  have h2 := germ_ambientSection (DCAG.subsetInclusion X K) I htop z (hVV₀ hz) s'
  have h3 := germ_ambientSection (DCAG.subsetInclusion X K) I hO z hz s
  have key : I.presheaf.germ O (DCAG.subsetInclusion X K z) (hO hz) s =
      I.presheaf.germ (⊤ : Opens X) (DCAG.subsetInclusion X K z) trivial s' := by
    rw [← hs']
    exact I.presheaf.germ_res_apply (homOfLE (le_top : O ≤ ⊤)) _ (hO hz) s'
  rw [h1, h2, ← hs, h3]
  exact congrArg (ambientStalkHom (DCAG.subsetInclusion X K) I z) key.symm

/-- The positive-degree cohomology of the restriction of a flasque abelian sheaf to a
quasi-compact, generalization-stable subset of a spectral space vanishes. -/
theorem isZero_cohomologyPresheaf_pullback_of_isFlasque_of_isStableCompact
    (I : X.Sheaf AddCommGrpCat.{u})
    [TopCat.Sheaf.IsFlasque I] {K : Set X} (hK : SpectralSubset.IsStableCompact K)
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of K)) AddCommGrpCat.{u})]
    (p : ℕ) (hp : 0 < p) :
    IsZero ((((TopCat.Sheaf.pullback AddCommGrpCat.{u}
      (DCAG.subsetInclusion X K)).obj I).cohomologyPresheaf p).obj (op ⊤)) := by
  classical
  have hspec : SpectralSpace (TopCat.of K) := SpectralSubset.spectralSpace_of_isStableCompact K hK
  have hInter : QuasiSeparatedSpace (TopCat.of K : Type u) := inferInstance
  refine DCAG.Cohomology.AbelianBasis.isZero_H'_of_cechAcyclic inferInstance hInter _
    ?_ ⊤ (by rw [Opens.coe_top]; exact isCompact_univ) p hp
  intro Wc hWc n hn
  refine DCAG.Cohomology.RaviCech.isZero_cechCohomology_of_surjective_restrictions Wc.obj _
    Wc.carrier Wc.iSup_eq.symm ?_ n hn
  rintro V hVU ⟨S, hS, rfl⟩
  have hιfin : Finite Wc.ι := hWc.1
  have : Fintype Wc.ι := Fintype.ofFinite Wc.ι
  have : Finite (Finset Wc.ι) := inferInstance
  have hSfin : Finite (S : Type u) := Subtype.finite
  refine surjective_restriction_pullback_of_isFlasque I hK hVU ?_
  rw [Opens.coe_iSup]
  refine isCompact_iUnion fun sq ↦ ?_
  have heq : (⨅ k : ((sq : Finset Wc.ι) : Finset Wc.ι), Wc.obj k) =
      (sq : Finset Wc.ι).inf Wc.obj :=
    (DCAG.Cohomology.RaviCech.interF_eq_biInf Wc.obj _).trans (Finset.inf_eq_iInf _ _).symm
  rw [heq]
  exact DCAG.Cohomology.Vanishing.isCompact_coe_finsetInf Wc.obj hWc.2.2 (hS _ sq.2)

/-- The positive-degree cohomology of the restriction of an injective abelian sheaf to a
quasi-compact, generalization-stable subset of a spectral space vanishes. -/
theorem isZero_cohomologyPresheaf_pullback_of_injective_of_isStableCompact
    (I : X.Sheaf AddCommGrpCat.{u})
    [Injective I] {K : Set X} (hK : SpectralSubset.IsStableCompact K)
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of K)) AddCommGrpCat.{u})]
    (p : ℕ) (hp : 0 < p) :
    IsZero ((((TopCat.Sheaf.pullback AddCommGrpCat.{u}
      (DCAG.subsetInclusion X K)).obj I).cohomologyPresheaf p).obj (op ⊤)) :=
  have : TopCat.Sheaf.IsFlasque I := isFlasque_of_injective I
  isZero_cohomologyPresheaf_pullback_of_isFlasque_of_isStableCompact I hK p hp

end Vanishing

/-! ### The comparison map along the generalizations of a quasi-compact set -/

section Main

variable {X : TopCat.{u}} [SpectralSpace X] (K : Set X)
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology (TopCat.of K)) AddCommGrpCat.{u})]

/-- Along a quasi-compact subset `K` stable under generalization the comparison map
`colim_{K ⊆ U open} H⁰(U, F) ⟶ H⁰(K, F|_K)` is an isomorphism. -/
theorem isIso_cohomologyOfClosedMap_zero_of_isStableCompact
    (hK : SpectralSubset.IsStableCompact K)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    IsIso (cohomologyOfClosedMap K F 0) := by
  have hκ : Function.Bijective
      (HasColimit.isoOfNatIso (openNeighborhoodCohomologyZeroIso K F)).hom :=
    ConcreteCategory.bijective_of_isIso _
  have hσ : Function.Bijective (subsetSectionsMap F K) :=
    ⟨injective_subsetSectionsMap F K, surjective_subsetSectionsMap_of_isStableCompact F hK⟩
  have hρ := (extSectionsAddEquiv (⊤ : Opens (TopCat.of K))
    ((restrictionFunctor X K).obj F)).bijective
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun c c' hcc ↦ hκ.1 (hσ.1 ?_), fun t ↦ ?_⟩
  · exact ((extSectionsAddEquiv_cohomologyOfClosedMap_zero K F c).symm.trans
      (congrArg _ hcc)).trans (extSectionsAddEquiv_cohomologyOfClosedMap_zero K F c')
  · obtain ⟨w, hw⟩ := hσ.2 (extSectionsAddEquiv ⊤ ((restrictionFunctor X K).obj F) t)
    obtain ⟨c, hc⟩ := hκ.2 w
    exact ⟨c, hρ.1 ((extSectionsAddEquiv_cohomologyOfClosedMap_zero K F c).trans
      ((congrArg _ hc).trans hw))⟩

omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
/-- The positive-degree `Ext`-groups out of the free abelian sheaf on `K` into the restriction of
an injective abelian sheaf vanish, on elements. -/
theorem ext_eq_zero_of_injective_restriction_of_isStableCompact
    (hK : SpectralSubset.IsStableCompact K)
    (I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective I]
    (p : ℕ) (hp : 0 < p)
    (y : Ext.{u} ((freeYoneda (Opens.grothendieckTopology (TopCat.of K))).obj ⊤)
      ((restrictionFunctor X K).obj I) p) :
    y = 0 :=
  have hinj : Injective (C := TopCat.Sheaf AddCommGrpCat.{u} X) I := ‹Injective I›
  (AddCommGrpCat.subsingleton_of_isZero
    (isZero_cohomologyPresheaf_pullback_of_injective_of_isStableCompact I hK p hp)).elim y 0

variable (hK : SpectralSubset.IsStableCompact K) (p : ℕ)
  (ih : ∀ G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u},
    Function.Bijective (cohomologyOfClosedMap K G p))
  (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
  (hS : S.ShortExact) (hinj : Injective S.X₂)

include hK ih hS hinj in
/-- Let `K` be a quasi-compact subset stable under generalization and suppose the comparison map
along `K` is bijective in degree `p` for every abelian sheaf. Then for a short exact sequence
`S` with injective middle term, the comparison map of `S.X₁` is surjective in degree `p + 1`. -/
theorem surjective_cohomologyOfClosedMap_succ_of_isStableCompact :
    Function.Surjective (cohomologyOfClosedMap K S.X₁ (p + 1)) := by
  have := hinj
  have hLS : (S.map (restrictionFunctor X K)).ShortExact :=
    hS.map_of_exact (restrictionFunctor X K)
  intro y
  have hy0 : Ext.comp y (Ext.mk₀ (S.map (restrictionFunctor X K)).f) (add_zero (p + 1)) = 0 :=
    ext_eq_zero_of_injective_restriction_of_isStableCompact K hK S.X₂ (p + 1) p.succ_pos _
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁
    ((freeYoneda (Opens.grothendieckTopology (TopCat.of K))).obj ⊤) hLS y hy0 rfl
  obtain ⟨c, hc⟩ := (ih S.X₃).2 x₃
  obtain ⟨U, xU, rfl⟩ := exists_colimit_ι_ext K S.X₃ p c
  refine ⟨colimit.ι (openNeighborhoodCohomology K S.X₁ (p + 1)) U
    (Ext.comp xU hS.extClass rfl), ?_⟩
  refine (cohomologyOfClosedMap_ι_comp K hS.extClass p (p + 1) rfl U xU).trans ?_
  rw [hc, Ext.mapExactFunctor_extClass]
  exact hx₃

/-- Along a quasi-compact subset `K` stable under generalization the comparison map
`colim_{K ⊆ U open} H^p(U, F) ⟶ H^p(K, F|_K)` is bijective in every degree. -/
theorem bijective_cohomologyOfClosedMap_of_isStableCompact
    (hK : SpectralSubset.IsStableCompact K) (p : ℕ) :
    ∀ F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u},
      Function.Bijective (cohomologyOfClosedMap K F p) := by
  induction p with
  | zero =>
    intro F
    have := isIso_cohomologyOfClosedMap_zero_of_isStableCompact K hK F
    exact ConcreteCategory.bijective_of_isIso _
  | succ p ih =>
    intro F
    obtain ⟨S, hS, hinjF, rfl⟩ :
        ∃ (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}))
          (_ : S.ShortExact) (_ : Injective S.X₂), S.X₁ = F :=
      ⟨ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
          (cokernel.condition (Injective.ι F)),
        { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (Injective.ι F)) },
        Injective.injective_under F, rfl⟩
    exact ⟨injective_cohomologyOfClosedMap_succ K p ih S hS hinjF,
      surjective_cohomologyOfClosedMap_succ_of_isStableCompact K hK p ih S hS hinjF⟩

/-- Along a quasi-compact subset `K` stable under generalization the comparison map
`colim_{K ⊆ U open} H^p(U, F) ⟶ H^p(K, F|_K)` is an isomorphism in every degree. -/
theorem isIso_cohomologyOfClosedMap_of_isStableCompact
    (hK : SpectralSubset.IsStableCompact K)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (p : ℕ) :
    IsIso (cohomologyOfClosedMap K F p) :=
  (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_cohomologyOfClosedMap_of_isStableCompact K hK p F)

end Main

end

end DCAG.Topology

end
