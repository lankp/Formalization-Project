/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/SmallRepresentatives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements for presheaves, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.ModulesOnACategory.Subcomplexes
import Preliminaries.HomologicalAlgebra.ShortComplex.ModuleCatQuasiIso
import Preliminaries.Tags.StacksAttribute

/-!
# Small representatives in the derived category of modules on a category

Let `C` be a category with the chaotic topology and `O` a presheaf of rings on `C`. The size of an
object `K` of `D(O)` is the least number of sections of a complex that represents `K`. Every complex
that represents `K` has a quasi-isomorphic subcomplex whose size is bounded by that of `K` and a
cardinal that depends on `C` and `O` only.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.exists_small_quasiIso_subcomplex`: every complex
  that represents `K` has a quasi-isomorphic subcomplex of bounded size ([Stacks, Tag 0GYY]).

## References

* [Stacks Project, Tag 0GYY](https://stacks.math.columbia.edu/tag/0GYY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe w u v r

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{r}}
  {F G : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}

/-! ### Quasi-isomorphisms on sections -/

/-- The three terms of a morphism of complexes of presheaves of modules in degrees `i`, `j` and `k`,
over an object of `C`. -/
private abbrev sectionsMap (f : F ⟶ G) (i j k : ℤ) (X : Cᵒᵖ) :=
  (PresheafOfModules.evaluation O X).mapShortComplex.map
    ((HomologicalComplex.shortComplexFunctor' _ (ComplexShape.up ℤ) i j k).map f)

/-- A morphism of complexes of presheaves of modules is a quasi-isomorphism in degree `j` if and
only if it is one over every object. -/
private lemma quasiIsoAt_iff_sections (f : F ⟶ G) {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k) :
    QuasiIsoAt f j ↔ ∀ X, ShortComplex.QuasiIso (sectionsMap.{w} f i j k X) := by
  rw [quasiIsoAt_iff' f i j k (by simp [← hij]) (by simp [hjk]), ShortComplex.quasiIso_iff,
    ← isIso_iff_of_reflects_iso _ (PresheafOfModules.toPresheaf O), NatTrans.isIso_iff_isIso_app]
  refine forall_congr' fun X ↦ ?_
  rw [ShortComplex.quasiIso_iff, ← isIso_comp_right_iff _ (ShortComplex.mapHomologyIso _ _).hom,
    ShortComplex.mapHomologyIso_hom_naturality, isIso_comp_left_iff,
    ← isIso_iff_of_reflects_iso _ (forget₂ (ModuleCat (O.obj X)) AddCommGrpCat)]
  exact Iff.rfl

/-- A quasi-isomorphism reflects boundaries of sections. -/
private lemma exists_d_eq_of_quasiIso (f : F ⟶ G) [QuasiIso f] {i j k : ℤ} (hij : i + 1 = j)
    (hjk : j + 1 = k) {X : Cᵒᵖ} {x : (F.X j).obj X} (hx : (F.d j k).app X x = 0)
    {y : (G.X i).obj X} (hy : (G.d i j).app X y = (f.f j).app X x) :
    ∃ z, (F.d i j).app X z = x :=
  have := (quasiIsoAt_iff_sections.{w} f hij hjk).1 inferInstance X
  ShortComplex.exists_f_eq_of_quasiIso (sectionsMap.{w} f i j k X) hx hy

/-- Under a quasi-isomorphism every cycle over an object is the image of a cycle up to a
boundary. -/
private lemma exists_d_eq_sub_of_quasiIso (f : F ⟶ G) [QuasiIso f] {i j k : ℤ} (hij : i + 1 = j)
    (hjk : j + 1 = k) {X : Cᵒᵖ} {y : (G.X j).obj X} (hy : (G.d j k).app X y = 0) :
    ∃ x, (F.d j k).app X x = 0 ∧ ∃ z, (G.d i j).app X z = y - (f.f j).app X x :=
  have := (quasiIsoAt_iff_sections.{w} f hij hjk).1 inferInstance X
  ShortComplex.exists_f_eq_sub_of_quasiIso (sectionsMap.{w} f i j k X) hy

/-- A morphism of complexes that reflects boundaries of sections and under which every cycle is the
image of a cycle up to a boundary is a quasi-isomorphism. -/
private lemma quasiIso_of_forall_exists (f : F ⟶ G)
    (hinj : ∀ (i : ℤ) (X : Cᵒᵖ) (x : (F.X (i + 1)).obj X) (y : (G.X i).obj X),
      (G.d i (i + 1)).app X y = (f.f (i + 1)).app X x → ∃ z, (F.d i (i + 1)).app X z = x)
    (hsurj : ∀ (i : ℤ) (X : Cᵒᵖ) (y : (G.X (i + 1)).obj X),
      (G.d (i + 1) (i + 1 + 1)).app X y = 0 → ∃ x, (F.d (i + 1) (i + 1 + 1)).app X x = 0 ∧
        ∃ z, (G.d i (i + 1)).app X z = y - (f.f (i + 1)).app X x) :
    QuasiIso f := by
  refine ⟨fun j ↦ ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, i + 1 = j := ⟨j - 1, by simp⟩
  exact (quasiIsoAt_iff_sections.{w} f rfl rfl).2 fun X ↦
    ShortComplex.quasiIso_of_forall_exists _ (fun x _ y hy ↦ hinj i X x y hy)
      fun y hy ↦ hsurj i X y hy

/-! ### Representatives of the cohomology classes -/

/-- A cycle is annihilated by all differentials. -/
private lemma d_eq_zero_of_next {j k : ℤ} (hjk : j + 1 = k) {X : Cᵒᵖ} {x : (F.X j).obj X}
    (hx : (F.d j k).app X x = 0) (l : ℤ) : (F.d j l).app X x = 0 := by
  by_cases hl : j + 1 = l
  · obtain rfl : k = l := hjk.symm.trans hl
    exact hx
  · exact congr(($(F.shape j l hl)).app X x)

/-- Let `a : E ⟶ F` and `b : E ⟶ G` be morphisms of complexes, `b` a quasi-isomorphism. If two
cycles of `E` have the same image under `b` up to a boundary, then so they have under `a`. -/
private lemma exists_d_eq_sub_of_map {E : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    (a : E ⟶ F) (b : E ⟶ G) [QuasiIso b] {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k) {X : Cᵒᵖ}
    {x x' : (E.X j).obj X} (hx : (E.d j k).app X x = 0) (hx' : (E.d j k).app X x' = 0)
    {t : (G.X i).obj X} (ht : (G.d i j).app X t = (b.f j).app X x - (b.f j).app X x') :
    ∃ t', (F.d i j).app X t' = (a.f j).app X x - (a.f j).app X x' := by
  obtain ⟨c, hc⟩ := exists_d_eq_of_quasiIso.{w} b hij hjk (x := x - x')
    (by rw [map_sub, hx, hx', sub_zero]) (ht.trans (map_sub _ _ _).symm)
  refine ⟨(a.f i).app X c, ?_⟩
  rw [← map_sub, ← hc]
  exact congr(($(a.comm i j)).app X c)

/-- Let `F` and `G` represent the same object of `D(O)`. There is a family of cycles of `F`, indexed
by the sections of `G`, such that every cycle of `F` is a member of the family up to a boundary. -/
private lemma exists_cycle_family (e : DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj G) :
    ∃ s : ∀ (j : ℤ) (X : Cᵒᵖ), (G.X j).obj X → (F.X j).obj X,
      (∀ j k X z, (F.d j k).app X (s j X z) = 0) ∧
        ∀ (i j k : ℤ) (_ : i + 1 = j) (_ : j + 1 = k) (X : Cᵒᵖ) (y : (F.X j).obj X),
          (F.d j k).app X y = 0 → ∃ z t, (F.d i j).app X t = y - s j X z := by
  classical
  obtain ⟨E, a, ha, b, hab⟩ := DerivedCategory.right_fac e.hom
  have hb : IsIso (DerivedCategory.Q.map b) := by
    rw [← isIso_comp_left_iff (inv (DerivedCategory.Q.map a)), ← hab]
    infer_instance
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso] at ha hb
  let P (j : ℤ) (X : Cᵒᵖ) (z : (G.X j).obj X) (x : (E.X j).obj X) : Prop :=
    (∀ k, (E.d j k).app X x = 0) ∧ ∃ i, i + 1 = j ∧ ∃ t, (G.d i j).app X t = z - (b.f j).app X x
  have hs (j X z) : ∃ y : (F.X j).obj X, (∀ k, (F.d j k).app X y = 0) ∧
      ((∃ x, P j X z x) → ∃ x, P j X z x ∧ (a.f j).app X x = y) := by
    by_cases h : ∃ x, P j X z x
    · obtain ⟨x, hx⟩ := h
      exact ⟨(a.f j).app X x, fun k ↦ (congr(($(a.comm j k)).app X x)).trans
        ((congrArg ((a.f k).app X) (hx.1 k)).trans (map_zero _)), fun _ ↦ ⟨x, hx, rfl⟩⟩
    · exact ⟨0, fun k ↦ map_zero _, fun h' ↦ (h h').elim⟩
  choose s hs hs' using hs
  refine ⟨s, fun j k X z ↦ hs j X z k, fun i j k hij hjk X y hy ↦ ?_⟩
  obtain ⟨x, hx, t, ht⟩ := exists_d_eq_sub_of_quasiIso.{w} a hij hjk hy
  obtain ⟨x', ⟨hx', i', hi', t', ht'⟩, h⟩ := hs' j X ((b.f j).app X x)
    ⟨x, d_eq_zero_of_next.{w} hjk hx, i, hij, 0, by rw [map_zero, sub_self]⟩
  obtain rfl : i' = i := by lia
  obtain ⟨c, hc⟩ := exists_d_eq_sub_of_map.{w} a b hij hjk hx (hx' k) ht'
  exact ⟨_, t + c, by rw [map_add, ht, hc, ← h, sub_add_sub_cancel]⟩

/-! ### Small quasi-isomorphic subcomplexes -/

/-- The chosen preimages under the differential of `F` of the sections of `G`. -/
private def boundaryPreimages (g : G ⟶ F) (i : ℤ) (U : C) : Set ((F.X i).obj (op U)) :=
  {y | ∃ (x : (G.X (i + 1)).obj (op U))
    (h : ∃ y, (F.d i (i + 1)).app (op U) y = (g.f (i + 1)).app (op U) x), h.choose = y}

/-- There are at most as many chosen preimages as sections of `G`. -/
private lemma size_boundaryPreimages_le (g : G ⟶ F) :
    presheafSectionFamilySize.{w} (boundaryPreimages.{w} g) ≤ complexSectionSize.{w} O G := by
  refine Cardinal.mk_le_of_injective (f := fun p : Σ i : ℤ, Σ U : C,
    {y // y ∈ boundaryPreimages.{w} g i U} ↦
      (⟨p.1 + 1, p.2.1, p.2.2.2.choose⟩ : Σ i : ℤ, Σ U : C, (G.X i).obj (op U))) ?_
  rintro ⟨i, U, y, hy⟩ ⟨i', U', y', hy'⟩ h
  obtain ⟨hi, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := add_left_injective 1 hi
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  obtain ⟨h₁, h₂⟩ := hy.choose_spec
  obtain ⟨h₁', h₂'⟩ := hy'.choose_spec
  have hyy' : y = y' := by
    rw [← h₂, ← h₂']
    simp only [eq_of_heq h]
  subst hyy'
  rfl

/-- Let `H ⊆ F` be the union of `G₀ ⊆ G₁ ⊆ ⋯`, and let `Gₙ₊₁` contain the chosen preimages of the
sections of `Gₙ`. A section of `H` that is a boundary in `F` is one in `H`. -/
private lemma exists_d_eq_of_union {H : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    {G : ℕ → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ} (h : H ⟶ F) [Mono h]
    (γ : ∀ n, G n ⟶ F) (k : ∀ n, G n ⟶ H) (hk : ∀ n, k n ≫ h = γ n)
    (hmem : ∀ n i U, ∀ x ∈ boundaryPreimages.{w} (γ n) i U,
      ∃ y, ((γ (n + 1)).f i).app (op U) y = x)
    (hexh : ∀ (i : ℤ) (X : Cᵒᵖ) (x : (H.X i).obj X), ∃ n y, ((k n).f i).app X y = x)
    {i : ℤ} {X : Cᵒᵖ} {x : (H.X (i + 1)).obj X} {y : (F.X i).obj X}
    (hy : (F.d i (i + 1)).app X y = (h.f (i + 1)).app X x) :
    ∃ z, (H.d i (i + 1)).app X z = x := by
  obtain ⟨n, x', rfl⟩ := hexh _ X x
  have hx' : (h.f (i + 1)).app X (((k n).f (i + 1)).app X x') = ((γ n).f (i + 1)).app X x' :=
    congr((($(hk n)).f (i + 1)).app X x')
  have hy' : ∃ y, (F.d i (i + 1)).app X y = ((γ n).f (i + 1)).app X x' := ⟨y, hy.trans hx'⟩
  obtain ⟨z, hz⟩ := hmem n i X.unop _ ⟨x', hy', rfl⟩
  refine ⟨((k (n + 1)).f i).app X z, PresheafOfModules.injective_of_mono (h.f (i + 1)) X ?_⟩
  have hz' : (h.f i).app X (((k (n + 1)).f i).app X z) = hy'.choose :=
    (congr((($(hk (n + 1))).f i).app X z)).trans hz
  exact (congr(($(h.comm i (i + 1))).app X (((k (n + 1)).f i).app X z))).symm.trans
    ((congrArg ((F.d i (i + 1)).app X) hz').trans (hy'.choose_spec.trans hx'.symm))

variable (O) in
/-- There is a cardinal `κ`, depending on `C` and `O` only, such that every complex that represents
an object `K` of `D(O)` has a quasi-isomorphic subcomplex with at most `max κ |K|` sections. -/
@[stacks 0GYY]
theorem exists_small_quasiIso_subcomplex :
    ∃ κ : Cardinal.{max u v r w},
      ∀ (F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) (K : DMod.{w} O),
        Nonempty (DerivedCategory.Q.obj F ≅ K) →
          ∃ (H : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) (f : H ⟶ F),
            Mono f ∧ QuasiIso f ∧
              complexSectionSize.{w} O H ≤ max κ (derivedObjectSize.{w} O K) := by
  obtain ⟨κ₁, h₁⟩ := exists_subcomplex_containing_sections.{w} O
  obtain ⟨κ₂, h₂⟩ := exists_iterated_enlargement_containing_sections.{w} O
  refine ⟨max κ₁ (max Cardinal.aleph0 κ₂), fun F K ⟨e⟩ ↦ ?_⟩
  obtain ⟨G, ⟨e'⟩, hG⟩ := exists_representative_of_derivedObjectSize.{w} O K
  obtain ⟨s, hs, hs'⟩ := exists_cycle_family.{w} (e ≪≫ e'.symm)
  obtain ⟨S, g, hg, hgs, hS⟩ := h₁ F fun i U ↦ Set.range (s i (op U))
  have hsize : presheafSectionFamilySize.{w} (F := F) (fun i U ↦ Set.range (s i (op U))) ≤
      derivedObjectSize.{w} O K := by
    rw [← hG]
    refine Cardinal.mk_le_of_surjective (f := fun p : Σ i : ℤ, Σ U : C, (G.X i).obj (op U) ↦
      ⟨p.1, p.2.1, _, p.2.2, rfl⟩) ?_
    rintro ⟨i, U, _, z, rfl⟩
    exact ⟨⟨i, U, z⟩, rfl⟩
  obtain ⟨H, h, kS, G', γ, p, k, -, hmono, hkS, hH, -, hp, hk, hmem, hexh⟩ :=
    h₂ F (Λ := max (max κ₁ (max Cardinal.aleph0 κ₂)) (derivedObjectSize.{w} O K)) (by simp)
      (fun _ g ↦ boundaryPreimages.{w} g) (fun _ g hG ↦ (size_boundaryPreimages_le.{w} g).trans hG)
      S g hg (hS.trans (max_le (by simp) (hsize.trans (le_max_right _ _))))
  refine ⟨H, h, hmono, quasiIso_of_forall_exists.{w} h
    (fun i X x y hy ↦ exists_d_eq_of_union.{w} h γ k hk hmem hexh hy) (fun i X y hy ↦ ?_), hH⟩
  obtain ⟨z, t, ht⟩ := hs' i _ _ rfl rfl X y hy
  obtain ⟨x, hx⟩ := hgs (i + 1) X.unop _ ⟨z, rfl⟩
  have hx' : (h.f (i + 1)).app X ((kS.f (i + 1)).app X x) = s (i + 1) X z :=
    (congr((($hkS).f (i + 1)).app X x)).trans hx
  refine ⟨(kS.f (i + 1)).app X x, PresheafOfModules.injective_of_mono (h.f _) X ?_, t, by
    rw [ht, hx']⟩
  rw [map_zero, ← hs (i + 1) (i + 1 + 1) X z, ← hx']
  exact (congr(($(h.comm (i + 1) (i + 1 + 1))).app X ((kS.f (i + 1)).app X x))).symm

end DCAG.ModulesOnACategory.QuasiCoherentEquivalence

end
