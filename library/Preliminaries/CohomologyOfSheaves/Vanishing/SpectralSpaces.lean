/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Vanishing/SpectralSpaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.PID
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveAbelianSheaves
public import Preliminaries.CohomologyOfSheaves.CompactSubset.GeneralizationsOfCohomology
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.ModuleCohomologyDeltaFunctor
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.Locality.AbelianCohomologySheafOnSections
public import Preliminaries.CohomologyOfSheaves.Vanishing.AboveTheDimension
public import Preliminaries.CohomologyOfSheaves.Vanishing.NoetherianSpaces
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Topology.Bases.QuasiCompactOpens

/-!
# Vanishing of cohomology above the dimension

Let `X` be a spectral space of Krull dimension at most `d` and `F` an abelian sheaf on `X`. Then
`H^q(X, F) = 0` for `q > d`. Grothendieck's vanishing theorem for Noetherian spaces follows.

## Main results

* `DCAG.CohomologyVanishing.subsingleton_sheafH_above_topologicalKrullDim`: the vanishing for
  spectral spaces.
* `DCAG.CohomologyVanishing.surjective_cohomologyPresheaf_map_top_of_topologicalKrullDim_le`: the
  restriction `H^d(X, F) ⟶ H^d(U, F)` to a quasi-compact open is surjective.
* `DCAG.CohomologyVanishing.subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le`:
  Grothendieck's vanishing theorem.

## References

* [Stacks Project, Tag 0A3G](https://stacks.math.columbia.edu/tag/0A3G)
* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
* [Stacks Project, Tag 0A31](https://stacks.math.columbia.edu/tag/0A31)
* [Stacks Project, Tag 0AP0](https://stacks.math.columbia.edu/tag/0AP0)
* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace DCAG.CohomologyVanishing

variable {X : Type u} [TopologicalSpace X] [SpectralSpace X]

/-- Let `U` be a quasi-compact open of a spectral space `X`. The points of `U` that specialize to a
point outside `U` form a quasi-compact subset stable under generalization. -/
theorem isStableCompact_specGen_compl_sdiff (U : Opens X) (hU : IsCompact (U : Set X)) :
    SpectralSubset.IsStableCompact (SpectralSubset.generalizationsOf (U : Set X)ᶜ \ (U : Set X)ᶜ) :=
        by
  have hE : Topology.IsConstructible ((U : Set X)ᶜ) := (hU.isConstructible U.isOpen).compl
  refine ⟨?_, ?_⟩
  · have : SpectralSpace ↥(SpectralSubset.generalizationsOf (U : Set X)ᶜ \ (U : Set X)ᶜ) :=
      SpectralSubset.spectralSpace_generalizationsOf_sdiff hE
    exact isCompact_iff_compactSpace.mpr inferInstance
  · intro x y hxy hx
    refine ⟨SpectralSubset.stableUnderGeneralization_generalizationsOf _ hxy hx.1, ?_⟩
    have hxU : x ∈ U := by simpa using hx.2
    simpa using hxy.mem_open U.isOpen hxU

/-- If the Krull dimension of a space is not `⊥` and less than a natural number, it is a natural
number. -/
private theorem exists_nat_eq_topologicalKrullDim_of_lt {Y : Type u} [TopologicalSpace Y] {n : ℕ}
    (hbot : topologicalKrullDim Y ≠ ⊥) (h : topologicalKrullDim Y < (n : WithBot ℕ∞)) :
    ∃ e : ℕ, topologicalKrullDim Y = (e : WithBot ℕ∞) := by
  generalize topologicalKrullDim Y = a at *
  induction a using WithBot.recBotCoe with
  | bot => exact absurd rfl hbot
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact absurd h (not_lt_of_ge (by exact_mod_cast le_top))
    | coe e => exact ⟨e, rfl⟩

/-- If the Krull dimension of a space is less than `d`, it is at most `d - 1`. -/
private theorem topologicalKrullDim_le_pred {Y : Type u} [TopologicalSpace Y] {d : ℕ}
    (h : topologicalKrullDim Y < (d : WithBot ℕ∞)) :
    topologicalKrullDim Y ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
  by_cases hbot : topologicalKrullDim Y = ⊥
  · rw [hbot]; exact bot_le
  obtain ⟨e, he⟩ := exists_nat_eq_topologicalKrullDim_of_lt hbot h
  rw [he] at h ⊢
  exact_mod_cast Nat.le_pred_of_lt (by exact_mod_cast h)

/-- The Krull dimension of a nonempty space of dimension at most `d` is a natural number `e ≤ d`. -/
private theorem exists_nat_eq_topologicalKrullDim {Y : Type u} [TopologicalSpace Y] [Nonempty Y]
    {d : ℕ} (hdim : topologicalKrullDim Y ≤ (d : WithBot ℕ∞)) :
    ∃ e : ℕ, topologicalKrullDim Y = (e : WithBot ℕ∞) ∧ e ≤ d := by
  have hbot : topologicalKrullDim Y ≠ ⊥ := fun h ↦
    not_isEmpty_of_nonempty Y ((topologicalKrullDim_eq_bot_iff_isEmpty Y).mp h)
  obtain ⟨e, he⟩ := exists_nat_eq_topologicalKrullDim_of_lt (n := d + 1) hbot
    (hdim.trans_lt (by exact_mod_cast Nat.lt_succ_self d))
  rw [he] at hdim
  exact ⟨e, he, by exact_mod_cast hdim⟩

/-- The cohomology of an abelian sheaf on the empty space is zero in positive degrees. -/
theorem subsingleton_sheafH_of_isEmpty {Y : Type u} [TopologicalSpace Y] [IsEmpty Y]
    [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})]
    (G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) (q : ℕ) (hq : 0 < q) :
    Subsingleton (Sheaf.H.{u, u, u, u} G q) :=
  cohomology_subsingleton_of_isProfiniteStacks
    ((isProfiniteStacks_iff_compact_t2_totallyDisconnected Y).2
      ⟨inferInstance, inferInstance, inferInstance⟩) G q hq

/-- Let `K` be a quasi-compact subset of a spectral space, stable under generalization, such that
the cohomology of `F|_K` in degree `d` is zero. Then every class of degree `d` over an open
neighbourhood of `K` is zero on a smaller open neighbourhood of `K`. -/
private theorem exists_openNhd_map_eq_zero
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (K : Set X)
    (hK : SpectralSubset.IsStableCompact K) (d : ℕ)
    (hvanish : Subsingleton
      ((((DCAG.Topology.restrictionFunctor (TopCat.of X) K).obj F).cohomologyPresheaf d).obj
        (op (⊤ : Opens (TopCat.of K)))))
    (U : Opens X) (hKU : K ⊆ (U : Set X))
    (ξ : (F.cohomologyPresheaf d).obj (op U)) :
    ∃ (O : Opens X) (_ : K ⊆ (O : Set X)) (hOU : O ≤ U),
      (F.cohomologyPresheaf d).map (homOfLE hOU).op ξ = 0 := by
  have := DCAG.Topology.isIso_cohomologyOfClosedMap_of_isStableCompact
    (X := TopCat.of X) K hK F d
  have := hvanish
  have hzero : colimit.ι (DCAG.Topology.openNeighborhoodCohomology (X := TopCat.of X) K F d)
        (op ⟨U, hKU⟩) ξ =
      colimit.ι (DCAG.Topology.openNeighborhoodCohomology (X := TopCat.of X) K F d)
        (op ⟨U, hKU⟩) 0 :=
    (ConcreteCategory.bijective_of_isIso
      (DCAG.Topology.cohomologyOfClosedMap (X := TopCat.of X) K F d)).1 (Subsingleton.elim _ _)
  obtain ⟨W, f, g, hfg⟩ :=
    DCAG.Topology.exists_map_eq_of_colimit_ι_eq (X := TopCat.of X) K F d
      (U := op ⟨U, hKU⟩) (V := op ⟨U, hKU⟩) ξ 0 hzero
  have hfhom : W.unop.obj ⟶ U :=
    (DCAG.Topology.openNhdsSetInclusion (X := TopCat.of X) K).map f.unop
  refine ⟨W.unop.obj, W.unop.property, leOfHom hfhom, ?_⟩
  rw [show homOfLE (leOfHom hfhom) =
    (DCAG.Topology.openNhdsSetInclusion (X := TopCat.of X) K).map f.unop from
      Subsingleton.elim _ _]
  exact hfg.trans (map_zero _)

/-- The step of the induction on the dimension: if the cohomology of every spectral space of
dimension at most `d - 1` is zero in degrees above `d - 1`, then every abelian sheaf on a spectral
space of dimension `d ≥ 1` has the property `IsCohomologyTransport` in degree `d`. -/
private theorem isCohomologyTransport_of_topologicalKrullDim_eq
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (d : ℕ) (hd : 0 < d)
    (hdim : topologicalKrullDim X = (d : WithBot ℕ∞))
    (hlow : ∀ (Y : Type u) [TopologicalSpace Y] [SpectralSpace Y]
      (_hs : HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
      (_he : HasExt.{u} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}))
      (G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) (q : ℕ),
      topologicalKrullDim Y ≤ ((d - 1 : ℕ) : WithBot ℕ∞) → (d - 1 : ℕ) < q →
        Subsingleton (Sheaf.H.{u, u, u, u} G q)) :
    IsCohomologyTransport.{u} F d := by
  intro U hU ξ
  set K : Set X := SpectralSubset.generalizationsOf (U : Set X)ᶜ \ (U : Set X)ᶜ
  have hE : Topology.IsConstructible ((U : Set X)ᶜ) := (hU.isConstructible U.isOpen).compl
  have hK : SpectralSubset.IsStableCompact K := isStableCompact_specGen_compl_sdiff U hU
  have hKU : K ⊆ (U : Set X) := fun _ hx ↦ by simpa using hx.2
  have hKspec : SpectralSpace ↥K := SpectralSubset.spectralSpace_generalizationsOf_sdiff hE
  have hKdim : topologicalKrullDim ↥K ≤ ((d - 1 : ℕ) : WithBot ℕ∞) :=
    topologicalKrullDim_le_pred
      (topologicalKrullDim_specGen_sdiff_lt d hdim ((U : Set X)ᶜ) hE)
  let heK : HasExt.{u}
      (Sheaf (Opens.grothendieckTopology (TopCat.of K)) AddCommGrpCat.{u}) :=
    hasExt_of_enoughInjectives _
  have hvanish : Subsingleton
      ((((DCAG.Topology.restrictionFunctor (TopCat.of X) K).obj F).cohomologyPresheaf d).obj
        (op (⊤ : Opens (TopCat.of K)))) :=
    (DCAG.Cohomology.TerminalCohomology.subsingleton_H_iff_subsingleton_H'_top
      ((DCAG.Topology.restrictionFunctor (TopCat.of X) K).obj F) d).1
      (hlow ↥K inferInstance heK _ d hKdim (by lia))
  obtain ⟨W, hKW, hWU, hξW⟩ := exists_openNhd_map_eq_zero F K hK d hvanish U hKU ξ
  obtain ⟨O, hO⟩ := DCAG.Topology.StableCompact.exists_subset (X := TopCat.of X) K hK
    W.isOpen hKW
  obtain ⟨V, hVc, hsup, hinf⟩ := exists_isCompact_sup_eq_top_inf_le U ⟨(O : Set X), O.2.1⟩ hU
    O.2.2.1 O.2.2.2
  refine ⟨V, hVc, ?_, ?_⟩
  · intro x hx
    exact (show x ∈ U ⊔ V by rw [hsup]; trivial).resolve_left hx
  · exact map_homOfLE_eq_zero_of_le (F.cohomologyPresheaf d) hWU (fun x hx ↦ hO (hinf hx)) _ hξW

/-- The statement of `subsingleton_sheafH_above_topologicalKrullDim` in the form for the induction
on `d`. -/
private theorem subsingleton_sheafH_of_topologicalKrullDim_le :
    ∀ (d : ℕ) (Y : Type u) [TopologicalSpace Y] [SpectralSpace Y]
      (_hs : HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
      (_he : HasExt.{u} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}))
      (G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) (q : ℕ),
      topologicalKrullDim Y ≤ (d : WithBot ℕ∞) → d < q →
        Subsingleton (Sheaf.H.{u, u, u, u} G q) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Y _ _ hs he G q hdim hq
    have := hs
    have := he
    by_cases hempty : IsEmpty Y
    · have := hempty
      exact subsingleton_sheafH_of_isEmpty G q (by lia)
    have hne : Nonempty Y := not_isEmpty_iff.mp hempty
    obtain ⟨e, hdimE, hed⟩ := exists_nat_eq_topologicalKrullDim hdim
    rcases Nat.eq_zero_or_pos e with he0 | hepos
    · subst he0
      exact cohomology_subsingleton_of_topologicalKrullDim_eq_zero G q
        (by exact_mod_cast hdimE) (by lia)
    · have hlow : ∀ (Z : Type u) [TopologicalSpace Z] [SpectralSpace Z]
          (_hs : HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u})
          (_he : HasExt.{u} (Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}))
          (H : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}) (r : ℕ),
          topologicalKrullDim Z ≤ ((e - 1 : ℕ) : WithBot ℕ∞) → (e - 1 : ℕ) < r →
            Subsingleton (Sheaf.H.{u, u, u, u} H r) := by
        intro Z _ _ hsZ heZ H r hZ hr
        exact ih (e - 1) (by lia) Z hsZ heZ H r hZ hr
      exact subsingleton_sheafH_of_isCohomologyTransport G e
        (isCohomologyTransport_of_topologicalKrullDim_eq G e hepos hdimE hlow) q (by lia)

/-- Let `Y` be a spectral space of Krull dimension at most `d` and `G` an abelian sheaf on `Y`. Then
`H^q(Y, G) = 0` for every `q > d`. -/
@[stacks 0A3G "vanishing"]
theorem subsingleton_sheafH_above_topologicalKrullDim {Y : Type u} [TopologicalSpace Y]
    [SpectralSpace Y]
    [HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})]
    (G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) (d q : ℕ)
    (hdim : topologicalKrullDim Y ≤ (d : WithBot ℕ∞)) (hq : d < q) :
    Subsingleton (Sheaf.H.{u, u, u, u} G q) :=
  subsingleton_sheafH_of_topologicalKrullDim_le d Y inferInstance inferInstance G q hdim hq

/-- Every abelian sheaf on a spectral space of Krull dimension zero has the property
`IsCohomologyTransport` in degree zero. -/
private theorem isCohomologyTransport_of_topologicalKrullDim_eq_zero
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hdim : topologicalKrullDim X = ((0 : ℕ) : WithBot ℕ∞)) :
    IsCohomologyTransport.{u} F 0 := by
  obtain ⟨-, hT2, -⟩ := (isProfiniteStacks_iff_compact_t2_totallyDisconnected X).1
    (isProfiniteStacks_of_topologicalKrullDim_eq_zero (by exact_mod_cast hdim))
  have := hT2
  intro U hU ξ
  have hUclosed : IsClosed (U : Set X) := hU.isClosed
  refine ⟨⟨(U : Set X)ᶜ, hUclosed.isOpen_compl⟩,
    (isClosed_compl_iff.2 U.isOpen).isCompact, subset_rfl, ?_⟩
  have hbot : U ⊓ (⟨(U : Set X)ᶜ, hUclosed.isOpen_compl⟩ : Opens X) = ⊥ := by
    ext x; simp
  have hsub : Subsingleton ((F.cohomologyPresheaf 0).obj
      (op (U ⊓ (⟨(U : Set X)ᶜ, hUclosed.isOpen_compl⟩ : Opens X)))) := by
    rw [hbot]
    exact cohomologyPresheaf_bot_subsingleton F 0
  exact @Subsingleton.elim _ hsub _ _

/-- Let `X` be a spectral space of Krull dimension at most `d` and `F` an abelian sheaf on `X`. The
restriction `H^d(X, F) ⟶ H^d(U, F)` is surjective for every quasi-compact open `U`. -/
@[stacks 0A3G "surjectivity"]
theorem surjective_cohomologyPresheaf_map_top_of_topologicalKrullDim_le
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (d : ℕ)
    (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) (U : Opens X)
    (hU : IsCompact (U : Set X)) :
    Function.Surjective
      ((F.cohomologyPresheaf d).map (homOfLE (show U ≤ ⊤ from le_top)).op) := by
  by_cases hempty : IsEmpty X
  · have hUbot : U = ⊥ := by ext x; exact hempty.elim x
    have hsub : Subsingleton ((F.cohomologyPresheaf d).obj (op U)) := by
      rw [hUbot]
      exact cohomologyPresheaf_bot_subsingleton F d
    exact fun ξ ↦ ⟨0, @Subsingleton.elim _ hsub _ _⟩
  · have hne : Nonempty X := not_isEmpty_iff.mp hempty
    obtain ⟨e, hdimE, hed⟩ := exists_nat_eq_topologicalKrullDim hdim
    have htr : IsCohomologyTransport.{u} F e := by
      rcases Nat.eq_zero_or_pos e with he0 | hepos
      · subst he0
        exact isCohomologyTransport_of_topologicalKrullDim_eq_zero F hdimE
      · refine isCohomologyTransport_of_topologicalKrullDim_eq F e hepos hdimE ?_
        intro Y _ _ hsY heY G q hY hq
        exact subsingleton_sheafH_of_topologicalKrullDim_le (e - 1) Y hsY heY G q hY hq
    rcases eq_or_lt_of_le hed with rfl | hlt
    · exact surjective_cohomologyPresheaf_map_top_of_isCohomologyTransport F e htr U hU
    · have hsub := cohomology_subsingleton_of_isCohomologyTransport F e htr d hlt U hU
      exact fun ξ ↦ ⟨0, @Subsingleton.elim _ hsub _ _⟩

/-- Grothendieck's vanishing theorem: let `X` be a Noetherian topological space of Krull dimension
at most `d` and `F` an abelian sheaf on `X`. Then `H^p(X, F) = 0` for every `p > d`. -/
@[stacks 02UZ]
theorem subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le
    {X : Type u} [TopologicalSpace X] [NoetherianSpace X]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    {d p : ℕ} (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) (hp : d < p)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    Subsingleton (Sheaf.H.{u, u, u, u} F p) := by
  have hspec : SpectralSpace (Soberification X) := spectralSpace_soberification
  let hsheafify : HasSheafify (Opens.grothendieckTopology (Soberification X))
      AddCommGrpCat.{u} :=
    hasSheafify_of_opensOrderIso (soberificationOpensOrderIso (X := X))
      (isDenseSubsite_of_opensOrderIso (soberificationOpensOrderIso (X := X)).symm)
  have hext : HasExt.{u}
      (Sheaf (Opens.grothendieckTopology (Soberification X)) AddCommGrpCat.{u}) :=
    hasExt_of_enoughInjectives _
  exact subsingleton_sheafCohomology_of_soberification (fun G ↦
    subsingleton_sheafH_above_topologicalKrullDim G d p
      (topologicalKrullDim_soberification.le.trans hdim) hp) F

end DCAG.CohomologyVanishing

end
