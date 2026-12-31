/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/EtaleFiniteFreeDomination.lean
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/FiniteFreeDomination.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood
public import SchemeTheory.MoreOnMorphisms.Topologies.Etale.FiniteFreeDomination
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria

/-!
# Zariski and finite locally free refinements of an fppf covering

An fppf covering `{S_i ⟶ S}` is refined by a family built in four steps: a Zariski open covering `S
= ⋃ U_j`, surjective finite locally free `W_j ⟶ U_j`, Zariski open coverings `W_j = ⋃_k W_{j,k}`,
and surjective finite locally free `T_{j,k} ⟶ W_{j,k}`. The covering is assumed to have a refinement
by morphisms that are locally quasi-finite; `DCAG.Topologies.Fppf.hasLocallyQuasiFiniteRefinement`
gives it.

## Main definitions

* `AlgebraicGeometry.HasLocallyQuasiFiniteRefinement`: the covering has a locally quasi-finite
  refinement.
* `AlgebraicGeometry.EtaleFiniteLocallyFreeDominates`: it has a refinement by étale morphisms after
  surjective finite locally free ones.

## Main results

* `DCAG.Topologies.Fppf.etaleFiniteLocallyFreeDominates_of_hasLocallyQuasiFiniteRefinement`: the
  first implies the second.
* `DCAG.Topologies.Fppf.exists_openCover_finiteLocallyFree_refinement_of_locallyQuasiFinite`: the
  refinement in four steps.

## References

* [Stacks Project, Tag 05WN](https://stacks.math.columbia.edu/tag/05WN)
* [Stacks Project, Tag 0DET](https://stacks.math.columbia.edu/tag/0DET)
* [Stacks Project, Tag 0572](https://stacks.math.columbia.edu/tag/0572)
* [Stacks Project, Tag 02LK](https://stacks.math.columbia.edu/tag/02LK)
* [Stacks Project, Tag 02LI](https://stacks.math.columbia.edu/tag/02LI)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

/-- The covering `𝒮` has a refinement `𝒲` whose members are surjective and finite locally free over
the members of an étale covering `𝒱`. -/
def EtaleFiniteLocallyFreeDominates {S : Scheme.{u}} (𝒮 : S.Cover.{v} Scheme.fppfPrecoverage) :
    Prop :=
  ∃ (𝒱 : S.Cover.{u} Scheme.etalePrecoverage) (𝒲 : S.Cover.{u} Scheme.fppfPrecoverage),
    Nonempty (𝒲.toPreZeroHypercover.Hom 𝒮.toPreZeroHypercover) ∧
      ∃ (e : 𝒲.I₀ ≃ 𝒱.I₀) (g : ∀ a, 𝒲.X a ⟶ 𝒱.X (e a)),
        (∀ a, g a ≫ 𝒱.f (e a) = 𝒲.f a) ∧ (∀ a, Surjective (g a)) ∧
          ∀ a, DCAG.Morphisms.IsFiniteLocallyFree (g a)

/-- The covering `𝒰` has a refinement whose members are locally quasi-finite over `S`. -/
def HasLocallyQuasiFiniteRefinement {S : Scheme.{u}}
    (𝒰 : S.Cover.{v} Scheme.fppfPrecoverage) : Prop :=
  ∃ 𝒱 : S.Cover.{u} Scheme.fppfPrecoverage,
    Nonempty (𝒱.toPreZeroHypercover.Hom 𝒰.toPreZeroHypercover) ∧
      ∀ j, LocallyOfFiniteType (𝒱.f j) ∧ LocallyQuasiFinite (𝒱.f j)

end AlgebraicGeometry

namespace DCAG.Topologies.Fppf

private lemma eqToHom_comp_family {I : Type*} {S : Scheme.{u}} (X : I → Scheme.{u})
    (f : ∀ i, X i ⟶ S) {i j : I} (h : i = j) : eqToHom (congrArg X h) ≫ f j = f i := by
  cases h
  simp

/-- An open covering with its index set in a larger universe. -/
private def liftOpenCover {S : Scheme.{u}} (𝒰 : S.OpenCover.{u}) : S.OpenCover.{max u v} where
  I₀ := ULift.{max u v} 𝒰.I₀
  X j := 𝒰.X j.down
  f j := 𝒰.f j.down
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun j ↦ 𝒰.map_prop j.down⟩
    obtain ⟨j, y, hy⟩ := 𝒰.exists_eq x
    exact ⟨ULift.up j, y, hy⟩

/-- Let the family of the composites `(𝒲 j).X k ⟶ W j ⟶ 𝒰.X j ⟶ S` refine `𝒱`, and let `e` be a
bijection from `I` to the index set of `𝒱`. Each composite factors through the member `e a` of `𝒱`
for some `a`. -/
private theorem exists_hom_comp_eq_of_bind_hom {S : Scheme.{u}} (𝒰 : S.OpenCover.{u})
    {W : 𝒰.I₀ → Scheme.{u}} (g : ∀ j, W j ⟶ 𝒰.X j) (𝒲 : ∀ j, (W j).OpenCover.{u})
    (𝒱 : PreZeroHypercover.{u} S)
    (r : (𝒰.toPreZeroHypercover.bind fun i ↦
      (𝒲 i).toPreZeroHypercover.pushforward (g i)).Hom 𝒱) {I : Type*} (e : I ≃ 𝒱.I₀)
    (j : 𝒰.I₀) (k : (𝒲 j).I₀) :
    ∃ (a : I) (rho : (𝒲 j).X k ⟶ 𝒱.X (e a)), rho ≫ 𝒱.f (e a) = (𝒲 j).f k ≫ g j ≫ 𝒰.f j := by
  let E := 𝒰.toPreZeroHypercover.bind fun i ↦ (𝒲 i).toPreZeroHypercover.pushforward (g i)
  let idx : ∀ j, (𝒲 j).I₀ → E.I₀ := fun j k ↦ ⟨j, k⟩
  have hX : ∀ j k, E.X (idx j k) = (𝒲 j).X k := fun _ _ ↦ rfl
  let a : I := e.symm (r.s₀ (idx j k))
  have ha : e a = r.s₀ (idx j k) := e.apply_symm_apply _
  have hE : eqToHom (hX j k).symm ≫ E.f (idx j k) = (𝒲 j).f k ≫ g j ≫ 𝒰.f j := by
    cases hX j k
    simp only [E, idx, PreZeroHypercover.bind_f, PreZeroHypercover.pushforward_f]
    cat_disch
  refine ⟨a, eqToHom (hX j k).symm ≫ r.h₀ (idx j k) ≫ eqToHom (congrArg 𝒱.X ha.symm), ?_⟩
  rw [← hE, ← r.w₀ (idx j k)]
  simp [eqToHom_comp_family 𝒱.X 𝒱.f ha.symm]

/-- The composites `T j k ⟶ (𝒲 j).X k ⟶ W j ⟶ 𝒰.X j ⟶ S` form an fppf covering, if
`T j k ⟶ (𝒲 j).X k` and `W j ⟶ 𝒰.X j` are surjective and finite locally free and `𝒰` and the `𝒲 j`
are open coverings. -/
private theorem ofArrows_comp_mem_fppfPrecoverage {S : Scheme.{u}} (𝒰 : S.OpenCover.{v})
    {W : 𝒰.I₀ → Scheme.{u}} (g : ∀ j, W j ⟶ 𝒰.X j) (𝒲 : ∀ j, (W j).OpenCover.{v})
    {T : ∀ j, (𝒲 j).I₀ → Scheme.{u}} (h : ∀ j k, T j k ⟶ (𝒲 j).X k)
    (hg : ∀ j, Surjective (g j) ∧ DCAG.Morphisms.IsFiniteLocallyFree (g j))
    (hh : ∀ j k, Surjective (h j k) ∧ DCAG.Morphisms.IsFiniteLocallyFree (h j k)) :
    Presieve.ofArrows (fun jk : Σ j, (𝒲 j).I₀ ↦ T jk.1 jk.2)
        (fun jk ↦ h jk.1 jk.2 ≫ (𝒲 jk.1).f jk.2 ≫ g jk.1 ≫ 𝒰.f jk.1) ∈
      Scheme.fppfPrecoverage S := by
  change _ ∈ Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) S
  rw [Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨fun x ↦ ?_, fun jk ↦ ?_⟩
  · obtain ⟨j, y, hy⟩ := 𝒰.exists_eq x
    have := (hg j).1
    obtain ⟨y₁, hy₁⟩ := (g j).surjective y
    obtain ⟨k, z, hz⟩ := (𝒲 j).exists_eq y₁
    have := (hh j k).1
    obtain ⟨z₁, hz₁⟩ := (h j k).surjective z
    refine ⟨⟨j, k⟩, z₁, ?_⟩
    simp only [Scheme.Hom.comp_apply]
    rw [hz₁, hz, hy₁, hy]
  · have := (hh jk.1 jk.2).2
    have := (hg jk.1).2
    have := DCAG.Morphisms.IsFiniteLocallyFree.flat (h jk.1 jk.2)
    have := DCAG.Morphisms.IsFiniteLocallyFree.locallyOfFinitePresentation (h jk.1 jk.2)
    have := DCAG.Morphisms.IsFiniteLocallyFree.flat (g jk.1)
    have := DCAG.Morphisms.IsFiniteLocallyFree.locallyOfFinitePresentation (g jk.1)
    exact ⟨inferInstance, inferInstance⟩

/-- **Stacks 05WN** for a covering that is dominated by an étale covering and surjective finite
locally free morphisms. -/
theorem exists_openCover_finiteLocallyFree_refinement_of_etaleDominates
    (S : Scheme.{u}) (𝒮 : S.Cover.{v} Scheme.fppfPrecoverage)
    (hdet : EtaleFiniteLocallyFreeDominates 𝒮) :
    ∃ (𝒰 : S.OpenCover.{max u v})
      (W : 𝒰.I₀ → Scheme.{u})
      (g : ∀ j, W j ⟶ 𝒰.X j)
      (𝒲 : ∀ j, (W j).OpenCover.{max u v})
      (T : ∀ j, (𝒲 j).I₀ → Scheme.{u})
      (h : ∀ j k, T j k ⟶ (𝒲 j).X k),
      (∀ j, Surjective (g j) ∧ DCAG.Morphisms.IsFiniteLocallyFree (g j)) ∧
      (∀ j k, Surjective (h j k) ∧ DCAG.Morphisms.IsFiniteLocallyFree (h j k)) ∧
      Presieve.ofArrows
          (fun jk : Σ j, (𝒲 j).I₀ ↦ T jk.1 jk.2)
          (fun jk ↦ h jk.1 jk.2 ≫ (𝒲 jk.1).f jk.2 ≫ g jk.1 ≫ 𝒰.f jk.1) ∈
        Scheme.fppfPrecoverage S ∧
      ∀ j k, ∃ i, ∃ l : T j k ⟶ 𝒮.X i,
        l ≫ 𝒮.f i = h j k ≫ (𝒲 j).f k ≫ g j ≫ 𝒰.f j := by
  obtain ⟨𝒱, 𝒵, ⟨href⟩, e, q, hqcomm, hqsurj, hqflf⟩ := hdet
  obtain ⟨𝒰, W, g, hgflf, hgsurj, 𝒲, ⟨r⟩⟩ :=
    DCAG.Topologies.Etale.exists_zariski_finiteLocallyFree_refinement
      𝒱.toPreZeroHypercover 𝒱.mem₀
  choose a rho hρ using exists_hom_comp_eq_of_bind_hom 𝒰 g 𝒲 𝒱.toPreZeroHypercover r e
  let 𝒰' : S.OpenCover.{max u v} := liftOpenCover 𝒰
  let W' : 𝒰'.I₀ → Scheme.{u} := fun j ↦ W j.down
  let g' : ∀ j, W' j ⟶ 𝒰'.X j := fun j ↦ g j.down
  let 𝒲' : ∀ j, (W' j).OpenCover.{max u v} := fun j ↦ liftOpenCover (𝒲 j.down)
  let T : ∀ j, (𝒲 j).I₀ → Scheme.{u} := fun j k ↦ pullback (rho j k) (q (a j k))
  let h : ∀ j k, T j k ⟶ (𝒲 j).X k := fun j k ↦ pullback.fst (rho j k) (q (a j k))
  let T' : ∀ j, (𝒲' j).I₀ → Scheme.{u} := fun j k ↦ T j.down k.down
  let h' : ∀ j k, T' j k ⟶ (𝒲' j).X k := fun j k ↦ h j.down k.down
  have hh (j : 𝒰'.I₀) (k : (𝒲' j).I₀) :
      Surjective (h' j k) ∧ DCAG.Morphisms.IsFiniteLocallyFree (h' j k) :=
    ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback _ _).flip (hqsurj (a j.down k.down)),
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback _ _).flip (hqflf (a j.down k.down))⟩
  have hg (j : 𝒰'.I₀) : Surjective (g' j) ∧ DCAG.Morphisms.IsFiniteLocallyFree (g' j) :=
    ⟨hgsurj j.down, hgflf j.down⟩
  refine ⟨𝒰', W', g', 𝒲', T', h', hg, hh, ofArrows_comp_mem_fppfPrecoverage 𝒰' g' 𝒲' h' hg hh, ?_⟩
  rintro ⟨j⟩ ⟨k⟩
  refine ⟨href.s₀ (a j k), pullback.snd (rho j k) (q (a j k)) ≫ href.h₀ (a j k), ?_⟩
  rw [Category.assoc, href.w₀, ← hqcomm, ← Category.assoc, ← pullback.condition, Category.assoc,
    hρ]
  rfl

/-- Let `f : Z ⟶ S` be flat, locally of finite presentation and locally quasi-finite. For each point
`x` of `Z` there is an étale `V ⟶ S` with `f x` in its image and a surjective finite locally free
`W ⟶ V` such that `W ⟶ S` factors through `f`; by **Stacks 02LK** an open part of a base change of
`f` is finite over an étale neighbourhood of `f x`. -/
private theorem exists_etale_finiteLocallyFree_at {Z S : Scheme.{u}} (f : Z ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (hf : LocallyOfFiniteType f ∧ LocallyQuasiFinite f) (x : Z) :
    ∃ (V W : Scheme.{u}) (φ : V ⟶ S) (g : W ⟶ V) (l : W ⟶ Z), Etale φ ∧ f x ∈ Set.range φ ∧
      Surjective g ∧ DCAG.Morphisms.IsFiniteLocallyFree g ∧ l ≫ f = g ≫ φ := by
  have hqf : quasiFiniteAt f x := (forall_quasiFiniteAt_iff f).2 hf x
  let n : DCAG.Flatness.FiniteNeighborhoodAt f x :=
    DCAG.Flatness.finiteNeighborhoodAt f x (((quasiFiniteAt_tfae f x).out 1 2).mp hqf)
  let q := n.neighborhood.toBase
  let p : n.openSubscheme.toScheme ⟶ n.neighborhood.scheme :=
    n.openSubscheme.ι ≫ pullback.snd f q
  have hpflf : DCAG.Morphisms.IsFiniteLocallyFree p :=
    (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).2
      ⟨n.spec.1, inferInstance, inferInstance⟩
  have : UniversallyOpen p := UniversallyOpen.of_flat p
  let O : n.neighborhood.scheme.Opens := ⟨Set.range p.base, p.isOpenMap.isOpen_range⟩
  obtain ⟨v, hv⟩ : ∃ v, p v = n.neighborhood.point := n.spec.2.1.exists
  refine ⟨O, pullback p O.ι, O.ι ≫ q, pullback.snd p O.ι,
    pullback.fst p O.ι ≫ n.openSubscheme.ι ≫ pullback.fst f q, inferInstance,
    ⟨⟨n.neighborhood.point, v, hv⟩, n.neighborhood.map_point⟩, ?_,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) hpflf,
    ?_⟩
  · rw [AlgebraicGeometry.surjective_iff]
    intro y
    obtain ⟨z, hz⟩ : O.ι.base y ∈ Set.range p.base := y.2
    obtain ⟨w, -, hw⟩ :=
      Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback p O.ι) z y hz
    exact ⟨w, hw⟩
  · have h : pullback.fst p O.ι ≫ p = pullback.snd p O.ι ≫ O.ι := pullback.condition
    simp only [Category.assoc]
    rw [pullback.condition (f := f) (g := q), ← reassoc_of% h]
    simp only [p, Category.assoc]

/-- A finite locally free morphism followed by an étale one is flat and locally of finite
presentation. -/
private theorem flat_inf_locallyOfFinitePresentation_comp {W V S : Scheme.{u}} {g : W ⟶ V}
    {φ : V ⟶ S} (hg : DCAG.Morphisms.IsFiniteLocallyFree g) (hφ : Etale φ) :
    (@Flat ⊓ @LocallyOfFinitePresentation) (g ≫ φ) := by
  obtain ⟨-, _, _⟩ :=
    (DCAG.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation g).mp hg
  exact ⟨inferInstance, inferInstance⟩

/-- **Stacks 0DET** for a covering with a locally quasi-finite refinement. The étale covering is
indexed by the points of the refinement: at each of them **Stacks 02LK** gives an étale
neighbourhood over which an open part of the refinement is finite. -/
theorem etaleFiniteLocallyFreeDominates_of_hasLocallyQuasiFiniteRefinement {S : Scheme.{u}}
    (𝒰 : S.Cover.{v} Scheme.fppfPrecoverage) (h𝒰 : HasLocallyQuasiFiniteRefinement 𝒰) :
    EtaleFiniteLocallyFreeDominates 𝒰 := by
  obtain ⟨𝒵, ⟨r⟩, hprops⟩ := h𝒰
  have hmap (k : 𝒵.I₀) : Flat (𝒵.f k) ∧ LocallyOfFinitePresentation (𝒵.f k) := by
    change (@Flat ⊓ @LocallyOfFinitePresentation) (𝒵.f k)
    exact 𝒵.map_prop k
  have : Scheme.JointlySurjective Scheme.fppfPrecoverage := by
    change Scheme.JointlySurjective (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation))
    infer_instance
  let I : Type u := Σ j, 𝒵.X j
  choose V W φ g l hφ hx hgsurj hgflf hl using fun a : I ↦
    have := (hmap a.1).1
    have := (hmap a.1).2
    exists_etale_finiteLocallyFree_at (𝒵.f a.1) (hprops a.1) a.2
  have hcoverV (s : S) : ∃ (a : I) (y : V a), φ a y = s := by
    obtain ⟨k, x, rfl⟩ := 𝒵.exists_eq s
    exact ⟨⟨k, x⟩, hx ⟨k, x⟩⟩
  let 𝒱 : S.Cover.{u} Scheme.etalePrecoverage :=
    Scheme.Cover.mkOfCovers (P := @Etale) I V φ hcoverV hφ
  let 𝒲 : S.Cover.{u} Scheme.fppfPrecoverage :=
    Scheme.Cover.mkOfCovers (P := @Flat ⊓ @LocallyOfFinitePresentation) I W (fun a ↦ g a ≫ φ a)
      (fun s ↦ by
        obtain ⟨a, y, hy⟩ := hcoverV s
        obtain ⟨z, hz⟩ := (AlgebraicGeometry.surjective_iff _).1 (hgsurj a) y
        exact ⟨a, z, by simpa [hz] using hy⟩)
      (map_prop := fun a ↦ flat_inf_locallyOfFinitePresentation_comp (hgflf a) (hφ a))
  refine ⟨𝒱, 𝒲, ⟨?_⟩, Equiv.refl I, g, fun a ↦ rfl, hgsurj, hgflf⟩
  exact { s₀ := fun a ↦ r.s₀ a.1
          h₀ := fun a ↦ l a ≫ r.h₀ a.1
          w₀ := fun a ↦
            ((Category.assoc _ _ _).trans (congrArg (l a ≫ ·) (r.w₀ a.1))).trans (hl a) }

/-- **Stacks 05WN** for a covering with a locally quasi-finite refinement. -/
theorem exists_openCover_finiteLocallyFree_refinement_of_locallyQuasiFinite
    (S : Scheme.{u}) (𝒮 : S.Cover.{v} Scheme.fppfPrecoverage)
    (h𝒮 : HasLocallyQuasiFiniteRefinement 𝒮) :
    ∃ (𝒰 : S.OpenCover.{max u v})
      (W : 𝒰.I₀ → Scheme.{u})
      (g : ∀ j, W j ⟶ 𝒰.X j)
      (𝒲 : ∀ j, (W j).OpenCover.{max u v})
      (T : ∀ j, (𝒲 j).I₀ → Scheme.{u})
      (h : ∀ j k, T j k ⟶ (𝒲 j).X k),
      (∀ j, Surjective (g j) ∧ DCAG.Morphisms.IsFiniteLocallyFree (g j)) ∧
      (∀ j k, Surjective (h j k) ∧ DCAG.Morphisms.IsFiniteLocallyFree (h j k)) ∧
      Presieve.ofArrows
          (fun jk : Σ j, (𝒲 j).I₀ ↦ T jk.1 jk.2)
          (fun jk ↦ h jk.1 jk.2 ≫ (𝒲 jk.1).f jk.2 ≫ g jk.1 ≫ 𝒰.f jk.1) ∈
        Scheme.fppfPrecoverage S ∧
      ∀ j k, ∃ i, ∃ l : T j k ⟶ 𝒮.X i,
        l ≫ 𝒮.f i = h j k ≫ (𝒲 j).f k ≫ g j ≫ 𝒰.f j :=
  exists_openCover_finiteLocallyFree_refinement_of_etaleDominates S 𝒮
    (etaleFiniteLocallyFreeDominates_of_hasLocallyQuasiFiniteRefinement 𝒮 h𝒮)

end DCAG.Topologies.Fppf
