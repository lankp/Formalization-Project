/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fpqc/Characterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.Tags.StacksAttribute

/-!
# Recognizing fpqc coverings

A family of flat morphisms `X i ⟶ T` is an fpqc covering if and only if every affine open of `T` is
the union of the images of finitely many quasi-compact opens of the `X i`. It suffices that this
holds for the members of one affine open covering of `T`.

## Main results

* `AlgebraicGeometry.mem_fpqcPrecoverage_iff_affine_finite_support`: the criterion for all affine
  opens.
* `AlgebraicGeometry.mem_fpqcPrecoverage_iff_exists_affine_open_cover`: the criterion for one affine
  open covering.

## References

* [Stacks Project, Tag 022C](https://stacks.math.columbia.edu/tag/022C)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace

universe u v

namespace AlgebraicGeometry

section Characterization

variable {T : Scheme.{u}} {I : Type v} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ T)

/-- A subset of `V` whose preimage under `g` is compact in the subtype `V` has compact
intersection with `V`. -/
private lemma isCompact_inter_preimage_of_isCompact_subtype {Y T : Type*} [TopologicalSpace Y]
    [TopologicalSpace T] (g : Y → T) (V : Set Y) (W : Set T)
    (h : IsCompact ((fun x : V ↦ g x.1) ⁻¹' W)) : IsCompact (V ∩ g ⁻¹' W) := by
  convert h.image continuous_subtype_val using 1
  ext x
  simp [and_comm]

private lemma compact_inter_preimage_of_affine
    {Y : Scheme.{u}} (g : Y ⟶ T) (U : T.Opens) (V : Y.Opens) (W : T.Opens)
    (hU : IsAffineOpen U)
    (hV : IsCompact (V : Set Y)) (hVU : V ≤ g ⁻¹ᵁ U)
    (hW : IsCompact (W : Set T)) (hWU : W ≤ U) :
    IsCompact ((V : Set Y) ∩ g ⁻¹' (W : Set T)) := by
  let r := g.resLE U V hVU
  let W' : U.toScheme.Opens := U.ι ⁻¹ᵁ W
  have hW' : IsCompact (W' : Set U.toScheme) := by
    have himage : (fun x : U.toScheme ↦ x.1) ''
        ((fun x : U.toScheme ↦ x.1) ⁻¹' (W : Set T)) = (W : Set T) := by
      rw [Set.image_preimage_eq_inter_range]
      exact Set.inter_eq_left.mpr fun x hx ↦ ⟨⟨x, hWU hx⟩, rfl⟩
    exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (himage.symm ▸ hW)
  let : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hV
  let : IsAffine U.toScheme := hU
  let : QuasiSeparatedSpace U.toScheme := inferInstance
  have hqr : QuasiCompact r := inferInstance
  have hK : IsCompact (r ⁻¹ᵁ W' : Set V.toScheme) :=
    QuasiCompact.isCompact_preimage _ W'.2 hW'
  exact isCompact_inter_preimage_of_isCompact_subtype g V W
    (by
      have : (fun x : V ↦ g x.1) ⁻¹' (W : Set T) = (r ⁻¹ᵁ W' : Set V.toScheme) := by
        ext y
        exact (congrArg (· ∈ W) (Scheme.Hom.coe_resLE_apply (f := g) hVU y)).symm.to_iff
      exact this ▸ hK)

/-- Intersecting the opens `V j` with the preimage of `W` cuts the union of their images down
to `W`, provided `W` is contained in that union. -/
private lemma iUnion_image_inf_preimage_eq {ι : Type*} {X : ι → Scheme.{u}} (f : ∀ j, X j ⟶ T)
    (V : ∀ j, (X j).Opens) (W : T.Opens) (h : (W : Set T) ⊆ ⋃ j, f j '' (V j : Set (X j))) :
    ⋃ j, f j '' ((V j ⊓ f j ⁻¹ᵁ W : (X j).Opens) : Set (X j)) = (W : Set T) := by
  simp only [Opens.coe_inf, Scheme.Hom.coe_preimage, Set.image_inter_preimage]
  rw [← Set.iUnion_inter]
  exact Set.inter_eq_right.mpr h

private theorem mem_fpqcPrecoverage_iff_isCompactOpenCovered_aux {T : Scheme} {I : Type v}
    {X : I → Scheme} {f : (i : I) → X i ⟶ T} :
    Presieve.ofArrows X f ∈ Scheme.qcPrecoverage.coverings T ∧
        Presieve.ofArrows X f ∈ (Scheme.precoverage @Flat).coverings T →
      (∀ (i : I), Flat (f i)) ∧
        ∀ (U : T.Opens), IsAffineOpen U → IsCompactOpenCovered (fun (i : I) ↦ ⇑(f i)) ↑U := by
  rintro ⟨hqc, hflat⟩
  have hflat' := (Scheme.ofArrows_mem_precoverage_iff @Flat).mp hflat
  refine ⟨hflat'.2, ?_⟩
  rw [Scheme.qcPrecoverage, Scheme.qcCoverFamily,
    PreZeroHypercoverFamily.mem_precoverage_iff] at hqc
  obtain ⟨E, hE, hEq⟩ := hqc
  intro U hU
  have hE' := (Scheme.quasiCompactCover_iff T E).mp hE
  have hle : E.presieve₀ ≤ Presieve.ofArrows X f := by rw [← hEq]
  have hfac : ∀ j : E.I₀, ∃ i : I, ∃ g : E.X j ⟶ X i, E.f j = g ≫ f i := by
    intro j
    let hmem : Presieve.ofArrows X f (E.f j) := hle _ _ (E.presieve₀_f j)
    let i := hmem.idx
    let g : E.X j ⟶ X i := eqToHom hmem.obj_idx.symm
    refine ⟨i, g, ?_⟩
    simpa [i, g] using hmem.eq_eqToHom_comp_hom_idx
  choose a g hg using hfac
  have hEcov : IsCompactOpenCovered (fun j ↦ (E.f j).base) (U : Set T) :=
    QuasiCompactCover.isCompactOpenCovered_of_isAffineOpen hU
  exact IsCompactOpenCovered.of_comp (g := fun j ↦ (E.f j).base) (a := a)
    (fun j ↦ g j) (fun j ↦ by fun_prop)
    (fun j ↦ by
      funext x
      change (E.f j) x = (f (a j)) ((g j) x)
      exact congrArg (fun q : E.X j ⟶ T ↦ q x) (hg j))
    (fun i ↦ (f i).continuous) U.2 hEcov

/-- A family is an fpqc covering if and only if its members are flat and every affine open of `T` is
the union of the images of finitely many quasi-compact opens. -/
lemma mem_fpqcPrecoverage_iff_isCompactOpenCovered :
    Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T ↔
      ((∀ i, Flat (f i)) ∧
        ∀ U : T.Opens, IsAffineOpen U →
          IsCompactOpenCovered (fun i ↦ (f i).base) (U : Set T)) := by
  rw [Scheme.fpqcPrecoverage]
  change (Presieve.ofArrows X f ∈ Scheme.qcPrecoverage T ∧
      Presieve.ofArrows X f ∈ Scheme.precoverage @Flat T) ↔ _
  constructor
  · exact mem_fpqcPrecoverage_iff_isCompactOpenCovered_aux
  · rintro ⟨hflat, hcov⟩
    let E : PreZeroHypercover.{v} T := ⟨I, X, f⟩
    have hE : QuasiCompactCover E := ⟨fun {U} hU ↦ by simpa [E] using hcov U hU⟩
    have hqc : Presieve.ofArrows X f ∈ Scheme.qcPrecoverage T := by
      change E.presieve₀ ∈ Scheme.qcPrecoverage T
      rw [Scheme.presieve₀_mem_qcPrecoverage_iff]
      exact hE
    have hsurj : ∀ x : T, ∃ i, x ∈ Set.range (f i) := by
      intro x
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        T.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      obtain ⟨s, hs, W, hW, hcover⟩ := hcov U hU
      have hxU' : x ∈ ⋃ i, ⋃ hi : i ∈ s, (f i) '' (W i hi : Set (X i)) := by
        rw [hcover]
        exact hxU
      simp only [Set.mem_iUnion, Set.mem_image] at hxU'
      obtain ⟨i, hi, y, hy, hxy⟩ := hxU'
      exact ⟨i, y, hxy⟩
    exact ⟨hqc, (Scheme.ofArrows_mem_precoverage_iff @Flat).mpr ⟨hsurj, hflat⟩⟩

private theorem mem_fpqcPrecoverage_iff_affine_finite_support_aux {T : Scheme} {I : Type v}
    {X : I → Scheme} {f : (i : I) → X i ⟶ T} :
    ((∀ (i : I), Flat (f i)) ∧
        ∀ (U : T.Opens),
          IsAffineOpen U → IsCompactOpenCovered (fun (i : I) ↦ ⇑(f i)) (↑U : Set ↥T)) →
      (∀ (i : I), Flat (f i)) ∧
        ∀ (U : T.Opens),
          IsAffineOpen U →
            ∃ (V : (i : I) → (X i).Opens),
              (∀ (i : I), IsCompact (↑(V i) : Set ↥(X i))) ∧
                {i : I | V i ≠ ⊥}.Finite ∧
                  ⋃ (i : I), ⇑(f i) '' (↑(V i) : Set ↥(X i)) = (↑U : Set ↥T) := by
  rintro ⟨hflat, hcov⟩
  refine ⟨hflat, fun U hU ↦ ?_⟩
  obtain ⟨s, hs, W, hW, hcover⟩ := hcov U hU
  classical
  let V (i : I) : (X i).Opens := if hi : i ∈ s then W i hi else ⊥
  have hVcompact (i : I) : IsCompact (V i : Set (X i)) := by
    dsimp [V]
    split_ifs with hi
    exacts [hW i hi, isCompact_empty]
  have hVfinite : ({i | V i ≠ ⊥} : Set I).Finite :=
    hs.subset fun i hi ↦ by_contra fun hnot ↦ hi (by simp [V, hnot])
  have hEq : (⋃ i, (f i) '' (V i : Set (X i))) =
      ⋃ i, ⋃ hi : i ∈ s, (f i) '' (W i hi : Set (X i)) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, y, hy, hxy⟩
      by_cases hi : i ∈ s
      · exact ⟨i, hi, y, by simpa [V, hi] using hy, hxy⟩
      · simp [V, hi] at hy
    · rintro ⟨i, hi, y, hy, hxy⟩
      exact ⟨i, y, by simpa [V, hi] using hy, hxy⟩
  exact ⟨V, hVcompact, hVfinite, hEq.trans hcover⟩

/-- A family is an fpqc covering if and only if its members are flat and every affine open of `T` is
the union of the images of quasi-compact opens `V i`, all but finitely many of them empty. -/
lemma mem_fpqcPrecoverage_iff_affine_finite_support :
    Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T ↔
      ((∀ i, Flat (f i)) ∧
        (∀ U : T.Opens, IsAffineOpen U →
            ∃ V : ∀ i, (X i).Opens,
              ((∀ i, IsCompact (V i : Set (X i))) ∧
                ({i | V i ≠ ⊥} : Set I).Finite ∧
                ⋃ i, f i '' (V i : Set (X i)) = (U : Set T)))) := by
  rw [mem_fpqcPrecoverage_iff_isCompactOpenCovered]
  constructor
  · exact mem_fpqcPrecoverage_iff_affine_finite_support_aux
  · rintro ⟨hflat, hU⟩
    refine ⟨hflat, fun U hUaff ↦ ?_⟩
    obtain ⟨V, hV, hs, hcover⟩ := hU U hUaff
    classical
    have hs' : {i | V i ≠ ⊥}.Finite := hs
    let s : Set I := {i | V i ≠ ⊥}
    let : Finite s := hs'.to_subtype
    have hEq : (⋃ j : s, (f j.1) '' (V j.1 : Set (X j.1))) =
        ⋃ i, (f i) '' (V i : Set (X i)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨j, y, hy, hxy⟩
        exact ⟨j.1, y, hy, hxy⟩
      · rintro ⟨i, y, hy, hxy⟩
        by_cases hi : i ∈ s
        · exact ⟨⟨i, hi⟩, y, hy, hxy⟩
        · have hbot : V i = ⊥ := by simpa [s] using hi
          simp [hbot] at hy
    exact IsCompactOpenCovered.of_finite (fun j : s ↦ j.1) (fun j ↦ V j.1)
      (fun j ↦ hV j.1) (hEq.trans hcover)

open Classical in
private theorem mem_fpqcPrecoverage_iff_exists_affine_open_cover_aux1 {T : Scheme} {I : Type v}
    {X : I → Scheme} {f : (i : I) → X i ⟶ T} {A : Type u} {U : A → T.Opens}
    (hUa : ∀ (a : A), IsAffineOpen (U a)) {n : A → ℕ} {i : (a : A) → Fin (n a) → I}
    {V : (a : A) → (j : Fin (n a)) → (X (i a j)).Opens}
    (hV : ∀ (a : A) (j : Fin (n a)), IsCompact (↑(V a j) : Set ↥(X (i a j)))) (hUa_eq : ∀ (a : A),
      ⋃ (j : Fin (n a)), ⇑(f (i a j)) '' (↑(V a j) : Set ↥(X (i a j))) = (↑(U a) : Set ↥T)) {a : A}
    {W' : T.Opens} (hWa : W' ≤ U a) (hW'compact : IsCompact (W' : Set T)) {j : Fin (n a)} :
    let V' : (j : Fin (n a)) → (X (i a j)).Opens := fun (j : Fin (n a)) ↦ V a j ⊓ f (i a j) ⁻¹ᵁ W'
    IsCompact (↑(V' j) : Set ↥(X (i a j))) := by
  intro V'
  classical
  change IsCompact ((V a j : Set (X (i a j))) ∩
    (f (i a j)) ⁻¹' (W' : Set T))
  exact compact_inter_preimage_of_affine (f (i a j)) (U a) (V a j) W'
    (hUa a) (hV a j) (by
      change (V a j : Set (X (i a j))) ⊆ (f (i a j)) ⁻¹' (U a : Set T)
      intro x hx
      have himg : (f (i a j)) '' (V a j : Set (X (i a j))) ⊆ (U a : Set T) := by
        rw [← hUa_eq a]
        exact Set.subset_iUnion_of_subset j Set.Subset.rfl
      exact himg ⟨x, hx, rfl⟩)
    hW'compact hWa

private theorem mem_fpqcPrecoverage_iff_exists_affine_open_cover_aux2 {T : Scheme} {I : Type v}
    {X : I → Scheme} {f : (i : I) → X i ⟶ T} :
    ((∀ (i : I), Flat (f i)) ∧
        ∃ (A : Type u) (U : A → T.Opens),
          (∀ (a : A), IsAffineOpen (U a)) ∧
            ⋃ (a : A), (↑(U a) : Set ↥T) = Set.univ ∧
              ∀ (a : A),
                ∃ (n : ℕ) (i : Fin n → I) (V : (j : Fin n) → (X (i j)).Opens),
                  (∀ (j : Fin n), IsCompact (↑(V j) : Set ↥(X (i j)))) ∧
                    ⋃ (j : Fin n), ⇑(f (i j)) '' (↑(V j) : Set ↥(X (i j))) =
                      (↑(U a) : Set ↥T)) →
      (∀ (i : I), Flat (f i)) ∧
        ∀ (U : T.Opens),
          IsAffineOpen U → IsCompactOpenCovered (fun (i : I) ↦ ⇑(f i)) (↑U : Set ↥T) := by
  rintro ⟨hflat, A, U, hUa, hcover, hfinite⟩
  refine ⟨hflat, fun W hW ↦ ?_⟩
  classical
  choose n i V hV hUa_eq using hfinite
  let J := Σ a : A, {W' : T.Opens // IsAffineOpen W' ∧ W' ≤ W ∧ W' ≤ U a}
  let localOpen (p : J) : T.Opens := p.2.1
  have hJcovers (x : T) (hx : x ∈ W) : ∃ p : J, x ∈ localOpen p := by
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hcover x)
    obtain ⟨W', hW', hxW', hW'sub⟩ := exists_isAffineOpen_mem_and_subset
      (show x ∈ W ⊓ U a from ⟨hx, hxa⟩)
    refine ⟨⟨a, ⟨W', hW', hW'sub.trans inf_le_left, hW'sub.trans inf_le_right⟩⟩, hxW'⟩
  obtain ⟨s, hsJ, hsFin, hfiniteCover⟩ :=
    hW.isCompact.elim_finite_subcover_image (b := Set.univ)
      (c := fun p ↦ (localOpen p : Set T)) (fun p _ ↦ (localOpen p).2)
      (fun x hx ↦ Set.mem_iUnion.mpr <| (hJcovers x hx).imp fun _ h ↦
        Set.mem_iUnion.mpr ⟨trivial, h⟩)
  let : Finite s := hsFin.to_subtype
  have hlocal (p : s) : IsCompactOpenCovered (fun k ↦ (f k).base) (localOpen p.1 : Set T) := by
    rcases p.1 with ⟨a, ⟨W', hW'aff, hWsub, hWa⟩⟩
    let V' (j : Fin (n a)) : (X (i a j)).Opens := V a j ⊓ (f (i a j)) ⁻¹ᵁ W'
    have hV'compact (j : Fin (n a)) : IsCompact (V' j : Set (X (i a j))) :=
      mem_fpqcPrecoverage_iff_exists_affine_open_cover_aux1 hUa hV hUa_eq hWa
        hW'aff.isCompact
    exact IsCompactOpenCovered.of_finite (i a) V' hV'compact
      (iUnion_image_inf_preimage_eq (fun j ↦ f (i a j)) (V a) W' (hUa_eq a ▸ hWa))
  have hWcover : (⋃ p : s, (localOpen p.1 : Set T)) = (W : Set T) :=
    (Set.iUnion_subtype _ _).trans <| Set.Subset.antisymm
      (Set.iUnion_subset fun p ↦ Set.iUnion_subset fun hp ↦ p.2.2.2.1) hfiniteCover
  exact IsCompactOpenCovered.of_iUnion_eq_of_finite (fun p : s ↦ (localOpen p.1 : Set T))
    hWcover hlocal

/-- A family is an fpqc covering if and only if its members are flat and `T` has an affine open
covering each member of which is the union of the images of finitely many quasi-compact opens. -/
lemma mem_fpqcPrecoverage_iff_exists_affine_open_cover :
    Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage T ↔
      ((∀ i, Flat (f i)) ∧
        ∃ (A : Type u) (U : A → T.Opens),
          ((∀ a, IsAffineOpen (U a)) ∧
            (⋃ a, (U a : Set T)) = Set.univ ∧
            ∀ a, ∃ (n : ℕ) (i : Fin n → I) (V : ∀ j, (X (i j)).Opens),
              ((∀ j, IsCompact (V j : Set (X (i j)))) ∧
                ⋃ j, f (i j) '' (V j : Set (X (i j))) = (U a : Set T)))) := by
  rw [mem_fpqcPrecoverage_iff_isCompactOpenCovered]
  constructor
  · rintro ⟨hflat, hcov⟩
    refine ⟨hflat, T.affineOpens, fun a ↦ a.1, ?_, ?_, ?_⟩
    · exact fun a ↦ a.2
    · refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨W, hW, hxW, -⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : T.Opens) from Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨⟨W, hW⟩, hxW⟩
    · intro a
      obtain ⟨n, i, V, hV, hEq⟩ :=
        (hcov a.1 a.2).exists_mem_of_isBasis (fun j ↦ (X j).isBasis_affineOpens)
          (fun j W hW ↦ hW.isCompact)
      exact ⟨n, i, V, fun j ↦ hV j |>.isCompact, hEq⟩
  · exact mem_fpqcPrecoverage_iff_exists_affine_open_cover_aux2

end Characterization

end AlgebraicGeometry
