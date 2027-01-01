/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/Coverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Preliminaries.SetTheory.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Topology.Sets.CompactOpenCovered

/-!
# Coverings of bounded size

## Main definitions

* `AlgebraicGeometry.IsFpqcCovering`: a family of morphisms is an fpqc covering.
* `FppfCovering`: an fppf covering.

## Main results

* `AlgebraicGeometry.Scheme.size_le_of_fpqc_factorsThrough`: let `f : X ⟶ Y`, and let `Y` have an
  fpqc covering whose members factor through `f`. Then `size Y ≤ size X`.
* `exists_fppf_refinement_schemeSize_le`: every fppf covering of `X` has a refinement by an fppf
  covering of size at most `size X`.

## References

* [Stacks Project, Tag 0AHK](https://stacks.math.columbia.edu/tag/0AHK)
* [Stacks Project, Tag 0AHL](https://stacks.math.columbia.edu/tag/0AHL)
-/

@[expose] public section

open CategoryTheory Cardinal TopologicalSpace

namespace Cardinal

/-- A finite product of cardinals that are at most an infinite cardinal `κ` is at most `κ`. -/
private lemma prod_fin_le {n : ℕ} {κ : Cardinal} (hκ : ℵ₀ ≤ κ) (f : Fin n → Cardinal)
    (hf : ∀ i, f i ≤ κ) : ∏ i : Fin n, f i ≤ κ :=
  calc ∏ i : Fin n, f i
      ≤ ∏ _i : Fin n, κ := Finset.prod_le_prod₀ (fun _ _ ↦ bot_le) fun i _ ↦ hf i
    _ = κ ^ n := by simp
    _ ≤ κ := power_nat_le hκ

end Cardinal

namespace AlgebraicGeometry

/-- A family of morphisms `g j : Y j ⟶ T` is an fpqc covering if every `g j` is flat and every
affine open of `T` is a finite union of images of affine opens of the `Y j` ([Stacks, Tag 03L7]).
-/
@[stacks 03L7 "condition (2), with affine opens"]
structure IsFpqcCovering {T : Scheme} {J : Type*} (Y : J → Scheme)
    (g : ∀ j, Y j ⟶ T) : Prop where
  /-- Each morphism in the family is flat. -/
  flat : ∀ j, Flat (g j)
  /-- Each affine open `U` of `T` is a finite union of images `g (a i) '' V i` of affine opens. -/
  covers : ∀ U : T.Opens, IsAffineOpen U →
    ∃ (n : ℕ) (a : Fin n → J) (V : ∀ i : Fin n, (Y (a i)).Opens),
      (∀ i, IsAffineOpen (V i)) ∧
      (∀ i, ((g (a i)) '' (V i : Set (Y (a i))) : Set T) ⊆ (U : Set T)) ∧
      ((U : Set T) =
        ⋃ i : Fin n, ((g (a i)) '' (V i : Set (Y (a i))) : Set T))

/-- A compact subset of an open `W` of a scheme is covered by finitely many affine opens contained
in `W`. -/
lemma exists_affineOpens_cover_of_isCompact (X : Scheme) (K : Set X)
    (hK : IsCompact K) (W : X.Opens) (hKW : K ⊆ (W : Set X)) :
    ∃ (m : ℕ) (A : Fin m → X.affineOpens),
      (∀ j, (A j).1 ≤ W) ∧ K ⊆ ⋃ j : Fin m, ((A j).1 : Set X) := by
  have hcov : K ⊆ ⋃ A ∈ {A : X.affineOpens | A.1 ≤ W}, (A.1 : Set X) := fun x hx ↦ by
    obtain ⟨s, ⟨A, hAaff, rfl⟩, hxs, hsW⟩ :=
      (Scheme.isBasis_affineOpens X).mem_nhds_iff.mp (W.isOpen.mem_nhds (hKW hx))
    exact Set.mem_biUnion (x := (⟨A, hAaff⟩ : X.affineOpens)) hsW hxs
  obtain ⟨B, hBW, hBfin, hBcov⟩ := hK.elim_finite_subcover_image (fun A _ ↦ A.1.isOpen) hcov
  set t := hBfin.toFinset
  refine ⟨t.card, fun i ↦ t.equivFin.symm i,
    fun j ↦ hBW (hBfin.mem_toFinset.mp (t.equivFin.symm j).2), fun x hx ↦ ?_⟩
  obtain ⟨A, hAB, hxA⟩ := Set.mem_iUnion₂.mp (hBcov hx)
  exact Set.mem_iUnion.mpr ⟨t.equivFin ⟨A, hBfin.mem_toFinset.mpr hAB⟩, by simpa using hxA⟩

/-- If `h ≫ f = g`, then `f (h v) = g v` for every point `v`. -/
private lemma base_apply_of_comp_eq {X Y Z : Scheme} {f : X ⟶ Y} {h : Z ⟶ X} {g : Z ⟶ Y}
    (hh : h ≫ f = g) (v : Z) : f.base (h.base v) = g.base v := by rw [← hh]; rfl

/-- Let `h j ≫ f = g j` for all `j`. If `g (a i)` maps `V i` into an open `U` of `Y` for all `i`,
then `h (a i)` maps `V i` into the preimage of `U`. -/
private lemma iUnion_image_subset_preimage {X Y : Scheme} (f : X ⟶ Y) {J : Type*}
    {Y' : J → Scheme} {g : ∀ j, Y' j ⟶ Y} {h : ∀ j, Y' j ⟶ X} (hh : ∀ j, h j ≫ f = g j)
    {n : ℕ} {a : Fin n → J} {V : ∀ i : Fin n, (Y' (a i)).Opens} {U : Y.Opens}
    (hVsub : ∀ i, ((g (a i)) '' (V i : Set (Y' (a i))) : Set Y) ⊆ (U : Set Y)) :
    (⋃ i : Fin n, ((h (a i)) '' (V i : Set (Y' (a i))) : Set X)) ⊆ (f ⁻¹ᵁ U : Set X) :=
  Set.iUnion_subset fun i x ⟨v, hv, hvx⟩ ↦ by
    rw [SetLike.mem_coe, Scheme.Hom.mem_preimage]
    have hbase : f.base x = (g (a i)).base v := by
      rw [← hvx]; exact base_apply_of_comp_eq (hh (a i)) v
    rw [hbase]
    exact hVsub i ⟨v, hv, rfl⟩

/-- The maps on stalks of a flat morphism of schemes are injective. -/
private lemma stalkMap_injective_of_flat {Y Z : Scheme} (g : Z ⟶ Y) (hg : Flat g) (v : Z) :
    Function.Injective (ConcreteCategory.hom (g.stalkMap v)) := by
  have : Flat g := hg
  have hflat : (g.stalkMap v).hom.Flat := Flat.stalkMap g v
  let := (g.stalkMap v).hom.toAlgebra
  have : IsLocalHom (algebraMap (↑(Y.presheaf.stalk (g.base v))) (↑(Z.presheaf.stalk v))) := by
    rw [RingHom.algebraMap_toAlgebra]
    infer_instance
  have : Module.Flat (↑(Y.presheaf.stalk (g.base v))) (↑(Z.presheaf.stalk v)) := hflat
  exact RingHom.FaithfullyFlat.injective Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- Let `f : X ⟶ Y`, and let `Y` have an fpqc covering whose members factor through `f`. For every
affine open `U` of `Y` there are finitely many affine opens of `X` in the preimage of `U` such
that every point of `U` is the image of a point of one of them at which the map on stalks is
injective. -/
private lemma exists_affineOpens_cover_fpqc {X Y : Scheme} (f : X ⟶ Y)
    {J : Type*} (Y' : J → Scheme) (g : ∀ j, Y' j ⟶ Y)
    (hcov : IsFpqcCovering Y' g)
    (h : ∀ j, Y' j ⟶ X) (hh : ∀ j, h j ≫ f = g j) (U : Y.affineOpens) :
    ∃ (m : ℕ) (A : Fin m → X.affineOpens), (∀ j, (A j).1 ≤ f ⁻¹ᵁ U.1) ∧
      ∀ y ∈ U.1, ∃ j, ∃ x ∈ (A j).1, f.base x = y ∧
        Function.Injective (ConcreteCategory.hom (f.stalkMap x)) := by
  obtain ⟨n, a, V, hVaff, hVsub, hVcover⟩ := hcov.covers U.1 U.2
  have hcompact : IsCompact (⋃ i : Fin n, (h (a i)) '' (V i : Set (Y' (a i)))) :=
    isCompact_iUnion fun i ↦ (hVaff i).isCompact.image (h (a i)).continuous
  obtain ⟨m, A, hAle, hAcov⟩ := exists_affineOpens_cover_of_isCompact X _ hcompact
    (f ⁻¹ᵁ U.1) (iUnion_image_subset_preimage f hh hVsub)
  refine ⟨m, A, hAle, fun y hy ↦ ?_⟩
  have hy_union : y ∈ ⋃ i : Fin n, ((g (a i)) '' (V i : Set (Y' (a i))) : Set Y) := by
    rw [← hVcover]; exact hy
  obtain ⟨i, v, hv, hvy⟩ := Set.mem_iUnion.mp hy_union
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hAcov (Set.mem_iUnion.mpr ⟨i, v, hv, rfl⟩))
  refine ⟨j, (h (a i)).base v, hxj, (base_apply_of_comp_eq (hh (a i)) v).trans hvy, ?_⟩
  have hcomp_inj : Function.Injective (ConcreteCategory.hom ((h (a i) ≫ f).stalkMap v)) := by
    rw [hh (a i)]; exact stalkMap_injective_of_flat (g (a i)) (hcov.flat (a i)) v
  rw [show (h (a i) ≫ f).stalkMap v = f.stalkMap ((h (a i)).base v) ≫ (h (a i)).stalkMap v from
    Scheme.Hom.stalkMap_comp (h (a i)) f v] at hcomp_inj
  exact (show Function.Injective (ConcreteCategory.hom ((h (a i)).stalkMap v) ∘
    ConcreteCategory.hom (f.stalkMap ((h (a i)).base v))) from hcomp_inj).of_comp

open Classical in
/-- Let `f : X ⟶ Y`, and let `Y` have an fpqc covering whose members factor through `f`. The
affine opens of `Y` are at most as many as the finite sets of affine opens of `X`. -/
private lemma mk_affineOpens_le_mk_finset_affineOpens {X Y : Scheme} (f : X ⟶ Y)
    {J : Type*} (Y' : J → Scheme) (g : ∀ j, Y' j ⟶ Y)
    (hcov : IsFpqcCovering Y' g)
    (h : ∀ j, Y' j ⟶ X) (hh : ∀ j, h j ≫ f = g j) :
    #Y.affineOpens ≤ #(Finset X.affineOpens) := by
  have aux : ∀ W : Y.affineOpens, ∃ S : Finset X.affineOpens,
      (∀ A ∈ S, (A.1 : Set X) ⊆ f.base ⁻¹' (W.1 : Set Y)) ∧
      (W.1 : Set Y) ⊆ f.base '' (⋃ A ∈ S, (A.1 : Set X)) := by
    intro W
    obtain ⟨m, A, hAle, hA⟩ := exists_affineOpens_cover_fpqc f Y' g hcov h hh W
    refine ⟨Finset.image A Finset.univ, ?_, fun y hy ↦ ?_⟩
    · intro B hB
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hB
      exact hAle j
    · obtain ⟨j, x, hx, rfl, -⟩ := hA y hy
      exact ⟨x, Set.mem_biUnion (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hx, rfl⟩
  -- The chosen finite set determines its affine open, because `f` maps it onto it.
  have key : ∀ W : Y.affineOpens,
      f.base '' (⋃ A ∈ (aux W).choose, (A.1 : Set X)) = (W.1 : Set Y) := fun W ↦ by
    obtain ⟨hmem, hsup⟩ := (aux W).choose_spec
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx ↦ ?_) hsup
    obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp hx
    exact hmem A hA hxA
  apply mk_le_of_injective (f := fun W ↦ (aux W).choose)
  intro U V hUV
  refine Subtype.ext (Opens.ext ?_)
  rw [← key U, ← key V, show (aux U).choose = (aux V).choose from hUV]

/-- Let `f : X ⟶ Y`, and let `Y` have an fpqc covering whose members factor through `f`. For every
affine open `U` of `Y` there are finitely many affine opens `W i` of `X` with
`#Γ(Y, U) ≤ ∏ i, #Γ(X, W i)`. -/
private lemma exists_affineOpens_mk_sections_le_prod {X Y : Scheme} (f : X ⟶ Y)
    {J : Type*} (Y' : J → Scheme) (g : ∀ j, Y' j ⟶ Y)
    (hcov : IsFpqcCovering Y' g)
    (h : ∀ j, Y' j ⟶ X) (hh : ∀ j, h j ≫ f = g j)
    (U : Y.affineOpens) :
    ∃ (n : ℕ) (W : Fin n → X.affineOpens),
      #Γ(Y, U.1) ≤ ∏ i : Fin n, #Γ(X, (W i).1) := by
  obtain ⟨M, W, hWle, hW⟩ := exists_affineOpens_cover_fpqc f Y' g hcov h hh U
  refine ⟨M, W, ?_⟩
  suffices hinj : Function.Injective
      (fun s : Γ(Y, U.1) ↦ fun j : Fin M ↦ (f.appLE U.1 (W j).1 (hWle j)) s) by
    calc #Γ(Y, U.1)
        ≤ #((j : Fin M) → Γ(X, (W j).1)) := mk_le_of_injective hinj
      _ = ∏ j : Fin M, #Γ(X, (W j).1) := by rw [mk_pi, prod_eq_of_fintype]; simp
  intro s t hst
  have hst' : ∀ j, (ConcreteCategory.hom (f.appLE U.1 (W j).1 (hWle j))) s =
      (ConcreteCategory.hom (f.appLE U.1 (W j).1 (hWle j))) t := fun j ↦ congr_fun hst j
  apply TopCat.Presheaf.section_ext Y.sheaf U.1
  intro y hy
  obtain ⟨j, x, hx_mem, rfl, hf_stalk_inj⟩ := hW y hy
  -- The germ at `x` of the restriction of a section along `f` is its germ pushed forward.
  have key : ∀ r : Γ(Y, U.1), (ConcreteCategory.hom (X.presheaf.germ (W j).1 x hx_mem))
        ((ConcreteCategory.hom (f.appLE U.1 (W j).1 (hWle j))) r) =
      (ConcreteCategory.hom (f.stalkMap x))
        ((ConcreteCategory.hom (Y.presheaf.germ U.1 (f.base x) hy)) r) := fun r ↦ by
    unfold Scheme.Hom.appLE
    simp only [CommRingCat.comp_apply]
    rw [TopCat.Presheaf.germ_res_apply, Scheme.Hom.germ_stalkMap_apply]
  apply hf_stalk_inj
  change (ConcreteCategory.hom (f.stalkMap x))
      ((ConcreteCategory.hom (Y.presheaf.germ U.1 (f.base x) hy)) s) =
    (ConcreteCategory.hom (f.stalkMap x))
      ((ConcreteCategory.hom (Y.presheaf.germ U.1 (f.base x) hy)) t)
  rw [← key s, ← key t, hst' j]

/-- Let `f : X ⟶ Y`, and let `Y` have an fpqc covering whose members factor through `f`. The rings
of sections over affine opens of `Y` have cardinality at most `size X`. -/
private lemma iSup_mk_sections_le_size {X Y : Scheme} (f : X ⟶ Y)
    {J : Type*} (Y' : J → Scheme) (g : ∀ j, Y' j ⟶ Y)
    (hcov : IsFpqcCovering Y' g)
    (h : ∀ j, Y' j ⟶ X) (hh : ∀ j, h j ≫ f = g j) :
    (⨆ U : Y.affineOpens, #Γ(Y, U.1)) ≤ X.size :=
  ciSup_le' fun U ↦ by
    obtain ⟨n, W, hle⟩ := exists_affineOpens_mk_sections_le_prod f Y' g hcov h hh U
    exact hle.trans (prod_fin_le X.aleph0_le_size _ fun i ↦ X.mk_sections_le_size (W i))

/-- Let `f : X ⟶ Y`, and let `Y` have an fpqc covering whose members factor through `f`. Then
`size Y ≤ size X`. -/
@[stacks 0AHK]
theorem Scheme.size_le_of_fpqc_factorsThrough {X Y : Scheme} (f : X ⟶ Y)
    {J : Type*} (Y' : J → Scheme) (g : ∀ j, Y' j ⟶ Y)
    (hcov : IsFpqcCovering Y' g)
    (hfac : ∀ j, ∃ h : Y' j ⟶ X, h ≫ f = g j) :
    Scheme.size Y ≤ Scheme.size X := by
  choose h hh using hfac
  refine max_le X.aleph0_le_size (max_le ?_ (iSup_mk_sections_le_size f Y' g hcov h hh))
  calc #Y.affineOpens
      ≤ #(Finset X.affineOpens) := mk_affineOpens_le_mk_finset_affineOpens f Y' g hcov h hh
    _ ≤ max ℵ₀ #X.affineOpens := Cardinal.mk_finset_le_max _
    _ ≤ X.size := max_le X.aleph0_le_size X.mk_affineOpens_le_size

end AlgebraicGeometry

open AlgebraicGeometry CategoryTheory.Limits

universe w v u

/-- An fppf covering of a scheme `T`: a jointly surjective family of morphisms to `T` that are
flat and locally of finite presentation ([Stacks, Tag 021M]). -/
@[stacks 021M]
structure FppfCovering (T : Scheme.{u}) where
  /-- The index type of the covering. -/
  ι : Type w
  /-- The schemes in the covering. -/
  X : ι → Scheme.{u}
  /-- The structure morphisms to `T`. -/
  f : ∀ i, X i ⟶ T
  /-- Each structure morphism is flat. -/
  flat : ∀ i, Flat (f i)
  /-- Each structure morphism is locally of finite presentation. -/
  lfp : ∀ i, LocallyOfFinitePresentation (f i)
  /-- The family is jointly surjective on the underlying points of `T`. -/
  jointly_surjective : ∀ t : T, ∃ i, ∃ x : X i, (f i).base x = t

/-- The covering `𝒲` refines `𝒞` if every member of `𝒲` factors over `T` through a member of `𝒞`. -/
def FppfCovering.IsRefinement {T : Scheme.{u}}
    (𝒲 : FppfCovering.{w} T) (𝒞 : FppfCovering.{v} T) : Prop :=
  ∀ j : 𝒲.ι, ∃ (i : 𝒞.ι) (g : 𝒲.X j ⟶ 𝒞.X i), g ≫ 𝒞.f i = 𝒲.f j

/-- Let `κ` be an infinite cardinal. A disjoint union of at most `κ` finite sets has cardinality
at most `κ`. -/
private lemma Cardinal.mk_sigma_fin_le {α : Type u} (n : α → ℕ) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hα : #α ≤ κ) :
    #(Σ a : α, Fin (n a)) ≤ κ := by
  rw [Cardinal.mk_sigma]
  refine (sum_le_sum _ (fun _ ↦ (ℵ₀ : Cardinal.{0})) fun _ ↦ mk_lt_aleph0.le).trans ?_
  rw [sum_const, lift_uzero, lift_aleph0]
  exact (mul_le_mul' hα hκ).trans_eq (Cardinal.mul_eq_self hκ)

namespace FppfCovering

variable {T : Scheme.{u}} (𝒞 : FppfCovering.{v} T)

/-- The morphisms of an fppf covering are open ([Stacks, Tag 01UA]). -/
lemma isOpenMap (i : 𝒞.ι) : IsOpenMap (𝒞.f i) := by
  have := 𝒞.flat i
  have := 𝒞.lfp i
  exact (𝒞.f i).isOpenMap

/-- Let `𝒞` be an fppf covering of `T`. Every affine open of `T` is a finite union of images of
affine opens of members of `𝒞`. -/
lemma exists_finite_affineOpens_cover (U : T.affineOpens) :
    ∃ (n : ℕ) (a : Fin n → 𝒞.ι) (V : ∀ k, (𝒞.X (a k)).Opens),
      (∀ k, IsAffineOpen (V k)) ∧
      ⋃ k, (𝒞.f (a k)) '' (V k : Set (𝒞.X (a k))) = (U.1 : Set T) := by
  have hcov : IsCompactOpenCovered (𝒞.f ·) (U.1 : Set T) :=
    .of_isOpenMap (fun i ↦ (𝒞.f i).continuous) 𝒞.isOpenMap
      (fun t _ ↦ 𝒞.jointly_surjective t)
      U.1.isOpen U.2.isCompact
  exact hcov.exists_mem_of_isBasis (fun i ↦ (𝒞.X i).isBasis_affineOpens)
    fun _ _ hW ↦ hW.isCompact

end FppfCovering

/-- Every fppf covering of a scheme `X` has a refinement by an fppf covering with at most `size X`
members, each of size at most `size X`. -/
lemma exists_small_refinement (X : Scheme.{u}) (𝒞 : FppfCovering.{v} X) :
    ∃ 𝒲 : FppfCovering.{u} X,
      𝒲.IsRefinement 𝒞 ∧
      Cardinal.mk 𝒲.ι ≤ Scheme.size X ∧
      ∀ j, Scheme.size (𝒲.X j) ≤ Scheme.size X := by
  choose n a V hVaff hVcov using 𝒞.exists_finite_affineOpens_cover
  refine ⟨{ ι := Σ U : X.affineOpens, Fin (n U)
            X := fun ⟨U, k⟩ ↦ (V U k).toScheme
            f := fun ⟨U, k⟩ ↦ (V U k).ι ≫ 𝒞.f (a U k)
            flat := fun ⟨U, k⟩ ↦ by have := 𝒞.flat (a U k); infer_instance
            lfp := fun ⟨U, k⟩ ↦ by have := 𝒞.lfp (a U k); infer_instance
            jointly_surjective := ?_ }, fun ⟨U, k⟩ ↦ ⟨a U k, (V U k).ι, rfl⟩, ?_, ?_⟩
  · intro t
    obtain ⟨W, hW, htW, -⟩ :=
      Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top t)
    have htU : t ∈ ⋃ k, (𝒞.f (a ⟨W, hW⟩ k)) '' (V ⟨W, hW⟩ k : Set (𝒞.X (a ⟨W, hW⟩ k))) := by
      rw [hVcov ⟨W, hW⟩]; exact htW
    obtain ⟨k, x, hxV, hxt⟩ := Set.mem_iUnion.mp htU
    exact ⟨⟨⟨W, hW⟩, k⟩, ⟨x, hxV⟩, hxt⟩
  · exact Cardinal.mk_sigma_fin_le n X.aleph0_le_size X.mk_affineOpens_le_size
  · rintro ⟨U, k⟩
    have := 𝒞.flat (a U k)
    have := 𝒞.lfp (a U k)
    have : IsAffine (V U k).toScheme := hVaff U k
    exact Scheme.size_le_of_locallyOfFiniteType ((V U k).ι ≫ 𝒞.f (a U k))

/-- Every fppf covering of a scheme `X` has a refinement by an fppf covering `𝒲`, indexed in the
universe of `X`, such that the coproduct of the members of `𝒲` has size at most `size X`. -/
@[stacks 0AHL]
theorem exists_fppf_refinement_schemeSize_le (X : Scheme.{u}) (𝒞 : FppfCovering.{v} X) :
    ∃ 𝒲 : FppfCovering.{u} X,
      𝒲.IsRefinement 𝒞 ∧ Scheme.size (∐ 𝒲.X) ≤ Scheme.size X := by
  obtain ⟨𝒲, href, hcard, hsize⟩ := exists_small_refinement X 𝒞
  exact ⟨𝒲, href,
    schemeSize_coproduct_le 𝒲.X (Scheme.size X) X.aleph0_le_size hcard hsize⟩
