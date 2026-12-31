/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtensionAffineCover/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Sum
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Numerators

/-!
# Nonvanishing opens of an ample module form a basis

Let `Y` be a scheme and `M` an invertible module.

## Main results

* `DCAG.SheafOfModules.Invertible.exists_sections_eval_eq_smul_of_affineCover`: let global sections
  `σ i` of one power of `M` have affine nonvanishing loci that cover `Y`. Every function on the
  locus of `σ i₀` is a quotient of global sections of a power of `M` ([Stacks, Tag 01PW]).
* `DCAG.SheafOfModules.Invertible.exists_affineCover_of_isAmple`: an ample module has such sections.
* `DCAG.SheafOfModules.Invertible.exists_sections_mem_nonvanishingOpen_le_of_isAmple`: the affine
  nonvanishing loci of global sections of positive powers of an ample module form a basis of the
  topology ([Stacks, Tag 01Q3]).

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [EGA I, second edition, Section 6.8]
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk)

universe u

namespace DCAG.SheafOfModules.Invertible

variable {Y : Scheme.{u}} (M : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible Y.toRingedSpace.presheaf
    (structureSheafRing Y.toRingedSpace).property M]

local notation "Mpow[" n "]" => tensorPowerModule' M ((n : ℕ) : ℤ)

local notation "NV[" n ", " s "]" =>
  DCAG.SheafOfModules.nonvanishingOpen (X := Y.toRingedSpace)
    (tensorPowerModule' M ((n : ℕ) : ℤ)) s

local notation "res[" h ", " x "]" => Y.presheaf.map (Quiver.Hom.op (homOfLE h)) x

/-- Let `w` be nonvanishing on `T` and `h` a function on `T` with `h • w = a` there. The basic open
of `h` is the intersection of `T` with the nonvanishing locus of `a`. -/
private theorem basicOpen_eq_inf_nonvanishingOpen_of_eval_smul_eq {n : ℕ}
    (T : Opens Y.toRingedSpace.carrier) (a w : Mpow[n].sections) (hT : T ≤ NV[n, w])
    (h : Y.presheaf.obj (op T)) (hh : h • w.eval (op T) = a.eval (op T)) :
    Y.basicOpen h = NV[n, a] ⊓ T := by
  have key := AlgebraicGeometry.Scheme.Modules.basicOpen_eq_inf_nonvanishingOpen_of_smul_eq
    (M := Mpow[n]) T (a.eval (op ⊤)) (w.eval (op ⊤))
    (by rw [sectionsOfTop_eval_top_self]; exact hT) h
    (by rw [sectionsOfTop_eval_top_self, sectionsOfTop_eval_top_self]; exact hh)
  rwa [sectionsOfTop_eval_top_self] at key

/-- The restriction to a smaller open of `r • m`, for a function `r` on `V` and a global section `m`
of a module. -/
theorem map_smul_eval {F : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)}
    {V W : Opens Y.toRingedSpace.carrier} (h : W ≤ V) (r : Y.presheaf.obj (op V))
    (m : F.sections) :
    F.val.map (homOfLE h).op (r • m.eval (op V)) = res[h, r] • m.eval (op W) :=
  (PresheafOfModules.map_smul ..).trans
    (congrArg (res[h, r] • ·) (PresheafOfModules.sections_property m (homOfLE h).op))

/-- Let `s i` and `w` be global sections of a module `F` and `y i` functions on the members `T i` of
an open cover such that the sections `y i • s i` agree on intersections and are `c • w` on
`U ⊓ T i`. Then `c • w` is the restriction of a global section to `U`. -/
theorem exists_eval_eq_smul_of_cover
    {F : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)} {ι : Type u}
    {T : ι → Opens Y.toRingedSpace.carrier} (hcov : (⨆ i, T i) = ⊤)
    {U : Opens Y.toRingedSpace.carrier} (y : ∀ i, Y.presheaf.obj (op (T i))) (s : ι → F.sections)
    (w : F.sections) (c : Y.presheaf.obj (op U))
    (hy : ∀ i j, res[(inf_le_left : T i ⊓ T j ≤ T i), y i] • (s i).eval (op (T i ⊓ T j)) =
      res[(inf_le_right : T i ⊓ T j ≤ T j), y j] • (s j).eval (op (T i ⊓ T j)))
    (hU : ∀ i, res[(inf_le_right : U ⊓ T i ≤ T i), y i] • (s i).eval (op (U ⊓ T i)) =
      res[(inf_le_left : U ⊓ T i ≤ U), c] • w.eval (op (U ⊓ T i))) :
    ∃ a : F.sections, a.eval (op U) = c • w.eval (op U) := by
  let G : TopCat.Sheaf AddCommGrpCat.{u} Y.toRingedSpace.carrier :=
    ⟨F.val.presheaf, SheafOfModules.isSheaf F⟩
  obtain ⟨t, ht, -⟩ := G.existsUnique_gluing' T ⊤ (fun _ ↦ homOfLE le_top) hcov.ge
    (fun i ↦ y i • (s i).eval (op (T i)))
    (fun i j ↦ (map_smul_eval (inf_le_left : T i ⊓ T j ≤ T i) (y i) (s i)).trans
      ((hy i j).trans (map_smul_eval (inf_le_right : T i ⊓ T j ≤ T j) (y j) (s j)).symm))
  refine ⟨DCAG.SheafOfModules.sectionsOfTop F t, G.eq_of_locally_eq' (fun i ↦ U ⊓ T i) U
    (fun _ ↦ homOfLE inf_le_left) (by rw [← inf_iSup_eq, hcov, inf_top_eq]) _ _ fun i ↦ ?_⟩
  refine (PresheafOfModules.sections_property _ (homOfLE (inf_le_left : U ⊓ T i ≤ U)).op).trans ?_
  refine (PresheafOfModules.sections_property _
    (homOfLE (inf_le_right : U ⊓ T i ≤ T i)).op).symm.trans ?_
  exact (congrArg (F.val.map (homOfLE (inf_le_right : U ⊓ T i ≤ T i)).op) (ht i)).trans
    ((map_smul_eval (inf_le_right : U ⊓ T i ≤ T i) (y i) (s i)).trans
      ((hU i).trans (map_smul_eval (inf_le_left : U ⊓ T i ≤ U) c w).symm))

/-- If `g • w = a` on `V`, then so on every smaller open. -/
private theorem map_smul_eval_eq {F : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)}
    {V W : Opens Y.toRingedSpace.carrier} (h : W ≤ V) (a w : F.sections)
    (g : Y.presheaf.obj (op V)) (hg : g • w.eval (op V) = a.eval (op V)) :
    res[h, g] • w.eval (op W) = a.eval (op W) :=
  (map_smul_eval h g w).symm.trans ((congrArg (F.val.map (homOfLE h).op) hg).trans
    (PresheafOfModules.sections_property a (homOfLE h).op))

/-- If `g • w = a` on `T`, then `g ^ k • w ^ k = a ^ k` on every smaller open. -/
private theorem eval_sectionPow'_eq_of_smul_eq {n : ℕ} {T V : Opens Y.toRingedSpace.carrier}
    (hV : V ≤ T) (a w : Mpow[n].sections) (g : Y.presheaf.obj (op T))
    (hg : g • w.eval (op T) = a.eval (op T)) (k : ℕ) :
    (sectionPow' M a k).eval (op V) = res[hV, g] ^ k • (sectionPow' M w k).eval (op V) :=
  sectionPow'_eval_eq_of_smul_eq M a w V _ (map_smul_eval_eq hV a w g hg) k

/-- Let `σ i` be finitely many global sections of `M^{⊗ N}`, for `N ≥ 1`, whose nonvanishing loci `T
i` are affine and cover `Y`. For every function `c` on `T i₀` there are global sections `a` and `w`
of a positive power of `M` such that `w` is nonvanishing on `T i₀` and `a = c • w` there ([Stacks,
Tag 01PW]). -/
theorem exists_sections_eval_eq_smul_of_affineCover
    {ι : Type u} [Finite ι] (N : ℕ) (hN : 1 ≤ N)
    (σ : ι → Mpow[N].sections)
    (T : ι → Opens Y.toRingedSpace.carrier)
    (hT : ∀ i, T i = NV[N, σ i])
    (haff : ∀ i, IsAffineOpen (T i))
    (hcov : (⨆ i, T i) = ⊤)
    (i₀ : ι) (c : Y.presheaf.obj (op (T i₀))) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ a w : Mpow[m].sections,
      T i₀ ≤ NV[m, w] ∧
      a.eval (op (T i₀)) = c • w.eval (op (T i₀)) := by
  have hle : ∀ i, T i ≤ NV[N, σ i] := fun i ↦ (hT i).le
  choose g hg using fun i j ↦ (DCAG.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen
    (X := Y.toRingedSpace) Mpow[N] (σ i) (T i) (hle i)).surjective ((σ j).eval (op (T i)))
  have hbo : ∀ i j, Y.basicOpen (g i j) = T j ⊓ T i := fun i j ↦ by
    rw [basicOpen_eq_inf_nonvanishingOpen_of_eval_smul_eq M (T i) (σ j) (σ i) (hle i) (g i j)
      (hg i j), ← hT j]
  have hres : ∀ i j (V : Opens Y.toRingedSpace.carrier) (hV : V ≤ T i),
      res[hV, g i j] • (σ i).eval (op V) = (σ j).eval (op V) := fun i j V hV ↦
    map_smul_eval_eq hV _ _ _ (hg i j)
  have hw : ∀ i j, res[(inf_le_left : T i ⊓ T j ≤ T i), g i i₀] =
      res[(inf_le_right : T i ⊓ T j ≤ T j), g j i₀] *
        res[(inf_le_left : T i ⊓ T j ≤ T i), g i j] := fun i j ↦ by
    refine (DCAG.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen
      (X := Y.toRingedSpace) Mpow[N] (σ i) _ (inf_le_left.trans (hle i))).injective ?_
    simp only [mul_smul, hres]
  obtain ⟨K, y, hyU, hyV⟩ := Scheme.exists_numerators haff (fun i j ↦ by
    rw [← hbo j i]
    exact ((haff j).basicOpen (g j i)).isCompact) (fun i ↦ g i i₀) (fun i ↦ hbo i i₀) _ hw c
  obtain ⟨a, ha⟩ := exists_eval_eq_smul_of_cover hcov y (fun i ↦ sectionPow' M (σ i) (K + 1))
    (sectionPow' M (σ i₀) (K + 1)) c
    (fun i j ↦ by
      rw [eval_sectionPow'_eq_of_smul_eq M inf_le_left _ _ _ (hg i j), smul_smul, hyV i j])
    (fun i ↦ by
      rw [eval_sectionPow'_eq_of_smul_eq M inf_le_right _ _ _ (hg i i₀), smul_smul, hyU i])
  refine ⟨N * (K + 1), Nat.mul_pos hN K.succ_pos, a, _, fun x hx ↦ ?_, ha⟩
  exact (nonvanishingLocus_sectionPow' M (σ i₀) (K + 1) K.succ_pos).ge (hle i₀ hx)

/-! ### Ample modules -/

/-- Transport of a global section along an equality of exponents preserves its nonvanishing locus.
-/
theorem nonvanishingLocus_sectionsCongr {m k : ℕ} (h : m = k) (ss : Mpow[m].sections) :
    DCAG.SheafOfModules.nonvanishingLocus Mpow[k]
        (sectionsCongr Y.toRingedSpace.presheaf (structureSheafRing Y.toRingedSpace).property M
          h ss)
      = DCAG.SheafOfModules.nonvanishingLocus Mpow[m] ss :=
  DCAG.SheafOfModules.nonvanishingLocus_sectionsMap
    (e := eqToIso (congrArg (fun j : ℕ ↦ Mpow[j]) h)) (s := ss)

/-- For an ample module there are finitely many global sections of one positive power whose
nonvanishing loci are affine and cover the scheme. -/
theorem exists_affineCover_of_isAmple
    (hL : AlgebraicGeometry.Scheme.Modules.IsAmple Y M) :
    ∃ (t : Finset Y) (N : ℕ) (_ : 1 ≤ N) (σ : {x : Y // x ∈ t} → Mpow[N].sections),
      (∀ i, IsAffineOpen (NV[N, σ i])) ∧ (⨆ i, NV[N, σ i]) = ⊤ := by
  classical
  choose nn hnn ss hmem haff using hL.2
  have hcs : CompactSpace Y := hL.1
  obtain ⟨t, ht⟩ := hcs.isCompact_univ.elim_finite_subcover
    (fun x : Y ↦ ((NV[nn x, ss x] : Opens Y.toRingedSpace.carrier) : Set Y))
    (fun x ↦ (NV[nn x, ss x]).isOpen) fun x _ ↦ Set.mem_iUnion.2 ⟨x, hmem x⟩
  have hNpos : 0 < ∏ x ∈ t, nn x := Finset.prod_pos fun x _ ↦ hnn x
  have hdvd : ∀ (i : {x : Y // x ∈ t}), nn i.1 ∣ ∏ x ∈ t, nn x := fun i ↦
    Finset.dvd_prod_of_mem _ i.2
  have hq : ∀ (i : {x : Y // x ∈ t}), 1 ≤ (∏ x ∈ t, nn x) / nn i.1 := fun i ↦
    (Nat.one_le_div_iff (hnn i.1)).2 (Nat.le_of_dvd hNpos (hdvd i))
  have hloc : ∀ i : {x : Y // x ∈ t},
      NV[∏ x ∈ t, nn x, sectionsCongr Y.toRingedSpace.presheaf
          (structureSheafRing Y.toRingedSpace).property M (Nat.mul_div_cancel' (hdvd i))
          (sectionPow' M (ss i.1) ((∏ x ∈ t, nn x) / nn i.1))]
        = NV[nn i.1, ss i.1] := fun i ↦
    Opens.ext ((nonvanishingLocus_sectionsCongr M _ _).trans
      (nonvanishingLocus_sectionPow' M (ss i.1) _ (hq i)))
  refine ⟨t, ∏ x ∈ t, nn x, hNpos, fun i ↦
    sectionsCongr Y.toRingedSpace.presheaf (structureSheafRing Y.toRingedSpace).property M
      (Nat.mul_div_cancel' (hdvd i)) (sectionPow' M (ss i.1) ((∏ x ∈ t, nn x) / nn i.1)), ?_, ?_⟩
  · intro i
    rw [hloc]
    exact haff i.1
  · refine Opens.ext (Set.eq_univ_of_univ_subset ?_)
    refine le_trans ht ?_
    rw [Opens.coe_iSup]
    refine Set.iUnion₂_subset fun x hx ↦ ?_
    refine le_trans (le_of_eq ?_) (Set.subset_iUnion _ (⟨x, hx⟩ : {x : Y // x ∈ t}))
    exact congrArg _ (hloc ⟨x, hx⟩).symm

/-- Every neighbourhood of a point of a scheme with an ample module contains an affine nonvanishing
locus, which contains the point, of a global section of a positive power of the module ([Stacks, Tag
01Q3]). -/
@[stacks 01Q3 "(1) implies (3) and (4)",
  ega "II 4.5.2" "(a') => (a)",
  sga "6 II 2.2.3" "(i), single L"]
theorem exists_sections_mem_nonvanishingOpen_le_of_isAmple
    (hL : AlgebraicGeometry.Scheme.Modules.IsAmple Y M)
    (W : Y.Opens) (x : Y) (hx : x ∈ W) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (gg : Mpow[m].sections),
      x ∈ NV[m, gg] ∧ NV[m, gg] ≤ W ∧ IsAffineOpen NV[m, gg] := by
  obtain ⟨t, N, hN, σ, haff, hcov⟩ := exists_affineCover_of_isAmple M hL
  have hxtop : x ∈ (⨆ i, NV[N, σ i]) := by rw [hcov]; trivial
  obtain ⟨i₀, hxi₀⟩ := Opens.mem_iSup.mp hxtop
  obtain ⟨h, hhW, hxh⟩ := (haff i₀).exists_basicOpen_le (⟨x, hx⟩ : W) hxi₀
  obtain ⟨m, hm, a, w, hwle, haw⟩ := exists_sections_eval_eq_smul_of_affineCover M N hN σ
    (fun i ↦ NV[N, σ i]) (fun _ ↦ rfl) haff hcov i₀ h
  have hbo : Y.basicOpen h = NV[m, a] ⊓ NV[N, σ i₀] := by
    exact basicOpen_eq_inf_nonvanishingOpen_of_eval_smul_eq M _ a w hwle h haw.symm
  have hloc : NV[m + N, sectionMul' M a (σ i₀)] = Y.basicOpen h := by
    refine Opens.ext ?_
    rw [hbo]
    exact nonvanishingLocus_sectionMul' M a (σ i₀)
  exact ⟨m + N, le_trans hm (Nat.le_add_right _ _), sectionMul' M a (σ i₀),
    by rw [hloc]; exact hxh, by rw [hloc]; exact hhW,
    by rw [hloc]; exact (haff i₀).basicOpen h⟩
end DCAG.SheafOfModules.Invertible
