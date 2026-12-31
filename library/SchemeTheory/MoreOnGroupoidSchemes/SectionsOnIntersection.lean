/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/SectionsOnIntersection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.Limits.DescendOpens
public import Preliminaries.SheavesOnSpaces.Limits.GermPullbackComparison
public import Preliminaries.SheavesOnSpaces.Limits.PullbackSections
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import Preliminaries.Topology.Spectral.QuasiCompactOpenInter

/-!
# Sections on an intersection of quasi-compact opens

## Main definitions

* `AlgebraicGeometry.sectionsOnSubset`: the set `Γ(E, F)` of global sections of the inverse image of
  a sheaf of sets `F` on a subset `E`.

## Main results

* `AlgebraicGeometry.colimit_sections_equiv_sections_iInter`: `Γ(E, F) = colim Γ(U i, F)` for the
  intersection `E` of a directed family of quasi-compact opens `U i` of a quasi-separated scheme.

## References

* [Stacks Project, Tag 0APH](https://stacks.math.columbia.edu/tag/0APH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

open DCAG.GermPullbackComparison

/-- The index set of a family of opens, ordered by reverse inclusion. -/
structure intersectionIndex {X I : Type u} [TopologicalSpace X] (U : I → Opens X) where
  /-- The index of the corresponding member of the family. -/
  val : I

/-- A family of opens is ordered by reverse inclusion: one index lies below another exactly when
the second open is contained in the first. -/
instance {X I : Type u} [TopologicalSpace X] (U : I → Opens X) :
    Preorder (intersectionIndex U) where
  le i j := U j.val ≤ U i.val
  le_refl _ := le_rfl
  le_trans _ _ _ hij hjk := hjk.trans hij

/-- A nonempty family of opens has a nonempty reverse-inclusion index. -/
instance {X I : Type u} [TopologicalSpace X] (U : I → Opens X) [Nonempty I] :
    Nonempty (intersectionIndex U) :=
  Nonempty.map (intersectionIndex.mk (U := U)) inferInstance

/-- The diagram of the sets `Γ(U i, F)`. -/
def sectionsDiagram {X I : Type u} [TopologicalSpace X]
    (F : (TopCat.of X).Sheaf (Type u)) (U : I → Opens X) :
    Functor (intersectionIndex U) (Type u) where
  obj i := F.obj.obj (op (U i.val))
  map f := F.obj.map (homOfLE f.le).op
  map_id _ := F.obj.map_id _
  map_comp _ _ := F.obj.map_comp _ _

/-- The set `Γ(E, F)` of global sections of the inverse image of `F` on a subset `E`. -/
noncomputable def sectionsOnSubset {X : Type u} [TopologicalSpace X] (E : Set X)
    (F : (TopCat.of X).Sheaf (Type u)) :=
  ((TopCat.Sheaf.pullback (Type u) (DCAG.subsetInclusion (TopCat.of X) E)).obj F).obj.obj (op ⊤)

/-- The restriction `Γ(U i, F) ⟶ Γ(E, F)`, for `E ⊆ U i`. -/
noncomputable def stageToSubset {X I : Type u} [TopologicalSpace X]
    (F : (TopCat.of X).Sheaf (Type u)) (U : I → Opens X)
    (E : Set X) (hE : ∀ i, E ⊆ U i) (i : intersectionIndex U) :
    (sectionsDiagram F U).obj i → sectionsOnSubset E F := fun s ↦
  TopCat.Presheaf.restrict
      (F := ((TopCat.Sheaf.pullback (Type u) (DCAG.subsetInclusion (TopCat.of X) E)).obj F).obj)
    (((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u)
        (DCAG.subsetInclusion (TopCat.of X) E)).unit.app F).hom.app
      (op (U i.val)) s) (homOfLE fun x _ ↦ hE i.val x.2)

/-- The index category of a nonempty directed family is filtered. -/
lemma filtered_intersectionIndex {X I : Type u} [TopologicalSpace X]
    [Nonempty I] (U : I → Opens X)
    (hdir : ∀ i j, (∃ k, (U k : Set X) ⊆ U i ∩ U j)) :
    IsFiltered (intersectionIndex U) := by
  let : IsDirectedOrder (intersectionIndex U) := ⟨fun i j ↦ by
    obtain ⟨k, hk⟩ := hdir i.val j.val
    exact ⟨⟨k⟩, hk.trans Set.inter_subset_left, hk.trans Set.inter_subset_right⟩⟩
  infer_instance

/-- Restriction from `U i` to `U j` and then to `E` is restriction to `E`. -/
private lemma stageToSubset_naturality {X I : Type u} [TopologicalSpace X]
    (F : (TopCat.of X).Sheaf (Type u)) (U : I → Opens X)
    (E : Set X) (hE : ∀ i, E ⊆ U i)
    {i j : intersectionIndex U} (f : i ⟶ j)
    (s : (sectionsDiagram F U).obj i) :
    stageToSubset F U E hE j ((sectionsDiagram F U).map f s) =
      stageToSubset F U E hE i s := by
  let G := ((TopCat.Sheaf.pullback (Type u) (DCAG.subsetInclusion (TopCat.of X) E)).obj F).obj
  let η := ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u)
    (DCAG.subsetInclusion (TopCat.of X) E)).unit.app F).hom
  let a : (op (U i.val) : (Opens X)ᵒᵖ) ⟶ op (U j.val) := (homOfLE f.le).op
  let Vi : Opens E := (Opens.map (DCAG.subsetInclusion (TopCat.of X) E)).obj (U i.val)
  let Vj : Opens E := (Opens.map (DCAG.subsetInclusion (TopCat.of X) E)).obj (U j.val)
  let aE : (op Vi : (Opens E)ᵒᵖ) ⟶ op Vj :=
    (homOfLE (by intro x hx; exact f.le hx)).op
  let bj : (op Vj : (Opens E)ᵒᵖ) ⟶ op ⊤ :=
    (homOfLE (by intro x hx; exact hE j.val x.2)).op
  let bi : (op Vi : (Opens E)ᵒᵖ) ⟶ op ⊤ :=
    (homOfLE (by intro x hx; exact hE i.val x.2)).op
  have hn := η.naturality a
  change G.map bj (η.app (op (U j.val)) (F.obj.map a s)) =
    G.map bi (η.app (op (U i.val)) s)
  have hn' : η.app (op (U j.val)) (F.obj.map a s) =
      G.map aE (η.app (op (U i.val)) s) :=
    congrArg (fun h ↦ h s) hn
  rw [hn', show bi = aE ≫ bj from Subsingleton.elim _ _]
  exact (ConcreteCategory.congr_hom (G.map_comp aE bj) _).symm

/-- The cocone of the restrictions `Γ(U i, F) ⟶ Γ(E, F)`. -/
private noncomputable def sectionsCocone {X I : Type u} [TopologicalSpace X]
    (F : (TopCat.of X).Sheaf (Type u)) (U : I → Opens X)
    (E : Set X) (hE : ∀ i, E ⊆ U i) : Cocone (sectionsDiagram F U) where
  pt := sectionsOnSubset E F
  ι :=
    { app := fun i ↦ ↾stageToSubset F U E hE i
      naturality := fun _ _ f ↦ by
        ext s
        exact stageToSubset_naturality F U E hE f s }

/-- The map `colim Γ(U i, F) ⟶ Γ(E, F)`. -/
private noncomputable def canonicalMap {X I : Type u} [TopologicalSpace X]
    (F : (TopCat.of X).Sheaf (Type u)) (U : I → Opens X)
    (E : Set X) (hE : ∀ i, E ⊆ U i) :
    colimit (sectionsDiagram F U) ⟶ sectionsOnSubset E F :=
  colimit.desc _ (sectionsCocone F U E hE)

/-- `canonicalMap` on the image of `Γ(U i, F)`. -/
private lemma canonicalMap_ι {X I : Type u} [TopologicalSpace X]
    (F : (TopCat.of X).Sheaf (Type u)) (U : I → Opens X)
    (E : Set X) (hE : ∀ i, E ⊆ U i)
    (i : intersectionIndex U) (s : (sectionsDiagram F U).obj i) :
    canonicalMap F U E hE (colimit.ι (sectionsDiagram F U) i s) =
      stageToSubset F U E hE i s :=
  ConcreteCategory.congr_hom (colimit.ι_desc (sectionsCocone F U E hE) i) s

/-- The intersection of a family is contained in each member. -/
private lemma subset_of_eq_iInter {X I : Type u} [TopologicalSpace X] {U : I → Opens X}
    {E : Set X} (hE : E = ⋂ i, (U i : Set X)) (i : I) : E ⊆ U i :=
  hE ▸ Set.iInter_subset (fun i ↦ (U i : Set X)) i

/-- In a spectral space, an open that contains the intersection of a directed family of
quasi-compact opens contains a member of the family. -/
private lemma exists_opens_le_of_iInter_subset_of_spectralSpace {X I : Type u}
    [TopologicalSpace X] [SpectralSpace X] [Nonempty I]
    (U : I → Opens X) (hqc : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j)
    (E : Set X) (hE : E = ⋂ i, (U i : Set X))
    (V : Opens X) (hEV : E ⊆ V) : ∃ i, U i ≤ V :=
  SpectralSubset.exists_subset_of_subset_isOpen (fun i ↦ (U i : Set X))
    (fun i ↦ ⟨(U i).isOpen, hqc i⟩) hdir E hE V V.isOpen hEV

/-- In a spectral space, the intersection of a directed family of quasi-compact opens is
quasi-compact. -/
private lemma isCompact_iInter_opens_of_spectralSpace {X I : Type u}
    [TopologicalSpace X] [SpectralSpace X] [Nonempty I]
    (U : I → Opens X) (hqc : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j)
    (E : Set X) (hE : E = ⋂ i, (U i : Set X)) : IsCompact E :=
  (SpectralSubset.isStableCompact_of_isDirectedInterCompactOpen E
    ⟨I, inferInstance, (fun i ↦ (U i : Set X)),
      (fun i ↦ ⟨(U i).isOpen, hqc i⟩), hE, hdir⟩).1

/-- A quasi-compact open of a quasi-separated scheme is a spectral space. -/
lemma spectralSpace_of_isCompact {X : AlgebraicGeometry.Scheme.{u}}
    [QuasiSeparatedSpace X] (U : Opens X) (hU : IsCompact (U : Set X)) :
    SpectralSpace U := by
  let : CompactSpace U := isCompact_iff_compactSpace.mp hU
  let : QuasiSeparatedSpace U := U.isOpenEmbedding'.quasiSeparatedSpace
  exact SpectralSpace.mk

/-- In a quasi-separated space, the trace of a quasi-compact open on a quasi-compact open is
quasi-compact. -/
private lemma isCompact_preimage_val {X : Type u} [TopologicalSpace X]
    [QuasiSeparatedSpace X] (U : Opens X) (hU : IsCompact (U : Set X)) (A : Set X)
    (hAo : IsOpen A) (hA : IsCompact A) : IsCompact (Subtype.val ⁻¹' A : Set U) := by
  apply U.isOpenEmbedding'.isEmbedding.isCompact_iff.mpr
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
  exact QuasiSeparatedSpace.inter_isCompact _ _ hAo hA U.isOpen hU

/-- The trace of an open `V` on an open `U₀`. -/
private def opensPreimageVal {X : Type u} [TopologicalSpace X] (U₀ V : Opens X) : Opens U₀ :=
  (Opens.map (TopCat.ofHom ⟨(Subtype.val : U₀ → X), continuous_subtype_val⟩)).obj V

/-- The traces of a directed family of quasi-compact opens on a member form a directed family of
quasi-compact opens, whose intersection is the trace of the intersection. -/
private lemma restrict_family_to_stage {X I : Type u} [TopologicalSpace X]
    [QuasiSeparatedSpace X] (U : I → Opens X) (hqc : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j) (E : Set X)
    (hE : E = ⋂ i, (U i : Set X)) (i₀ : I) :
    (∀ i, IsCompact (opensPreimageVal (U i₀) (U i) : Set (U i₀))) ∧
      (∀ i j, ∃ k, (opensPreimageVal (U i₀) (U k) : Set (U i₀)) ⊆
        opensPreimageVal (U i₀) (U i) ∩ opensPreimageVal (U i₀) (U j)) ∧
      (Subtype.val ⁻¹' E : Set (U i₀)) = ⋂ i, (opensPreimageVal (U i₀) (U i) : Set (U i₀)) := by
  refine ⟨fun i ↦ isCompact_preimage_val (U i₀) (hqc i₀) (U i) (U i).isOpen (hqc i),
    fun i j ↦ ?_, by rw [hE, Set.preimage_iInter]; rfl⟩
  obtain ⟨k, hk⟩ := hdir i j
  exact ⟨k, fun x hx ↦ hk hx⟩

/-- Let `E` be the intersection of a nonempty directed family of quasi-compact opens `U i` of a
quasi-separated scheme. Then every open that contains `E` contains some `U i`. -/
lemma exists_opens_le_of_iInter_subset {X : AlgebraicGeometry.Scheme.{u}} {I : Type u}
    [QuasiSeparatedSpace X] [Nonempty I]
    (U : I → Opens X) (hqc : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j)
    (E : Set X) (hE : E = ⋂ i, (U i : Set X))
    (V : Opens X) (hEV : E ⊆ V) : ∃ i, U i ≤ V := by
  classical
  let i₀ : I := Classical.choice inferInstance
  let U₀ : Opens X := U i₀
  let : SpectralSpace U₀ := spectralSpace_of_isCompact U₀ (hqc i₀)
  obtain ⟨hqc', hdir', hE'⟩ := restrict_family_to_stage U hqc hdir E hE i₀
  let U' : I → Opens U₀ := fun i ↦ opensPreimageVal U₀ (U i)
  let E' : Set U₀ := Subtype.val ⁻¹' E
  let V' : Opens U₀ := opensPreimageVal U₀ V
  have hEV' : E' ⊆ V' := fun x hx ↦ hEV hx
  obtain ⟨i, hi⟩ := exists_opens_le_of_iInter_subset_of_spectralSpace U' hqc' hdir' E' hE' V' hEV'
  obtain ⟨k, hk⟩ := hdir i i₀
  exact ⟨k, fun x hx ↦ hi (show (⟨x, (hk hx).2⟩ : U₀) ∈ U' i from (hk hx).1)⟩

/-- Let `E` be the intersection of a nonempty directed family of quasi-compact opens `U i` of a
quasi-separated scheme. Then `E` is quasi-compact. -/
private lemma isCompact_iInter_opens {X : AlgebraicGeometry.Scheme.{u}} {I : Type u}
    [QuasiSeparatedSpace X] [Nonempty I]
    (U : I → Opens X) (hqc : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j)
    (E : Set X) (hE : E = ⋂ i, (U i : Set X)) : IsCompact E := by
  classical
  let i₀ : I := Classical.choice inferInstance
  let U₀ : Opens X := U i₀
  let : SpectralSpace U₀ := spectralSpace_of_isCompact U₀ (hqc i₀)
  obtain ⟨hqc', hdir', hE'⟩ := restrict_family_to_stage U hqc hdir E hE i₀
  let U' : I → Opens U₀ := fun i ↦ opensPreimageVal U₀ (U i)
  let E' : Set U₀ := Subtype.val ⁻¹' E
  have hcompact : IsCompact E' := isCompact_iInter_opens_of_spectralSpace U' hqc' hdir' E' hE'
  have hEsub : E ⊆ U₀ := subset_of_eq_iInter hE i₀
  have himage : Subtype.val '' E' = E := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hEsub hx⟩, hx, rfl⟩
  rw [← himage]
  exact hcompact.image continuous_subtype_val

/-- `pullbackToGerm` carries the canonical map from a stage to the family of germs of the given
section. -/
private lemma pullbackToGerm_stageToSubset {X I : Type u} [TopologicalSpace X]
    (F : (TopCat.of X).Sheaf (Type u)) (U : I → Opens X)
    (E : Set X) (hE : ∀ i, E ⊆ U i) (i : intersectionIndex U)
    (s : (sectionsDiagram F U).obj i) :
    (pullbackToGerm (DCAG.subsetInclusion (TopCat.of X) E) F).hom.app (op ⊤)
      (stageToSubset F U E hE i s) =
      GermPullback.ofSection (g := ConcreteCategory.hom (DCAG.subsetInclusion (TopCat.of X) E))
        (W := ⊤) (V := U i.val) (fun z ↦ hE i.val z.1.2) s := by
  let g := DCAG.subsetInclusion (TopCat.of X) E
  let W := (Opens.map g).obj (U i.val)
  let a : (⊤ : Opens E) ⟶ W := homOfLE fun z _ ↦ hE i.val z.2
  let H := (TopCat.Sheaf.pullback (Type u) g).obj F
  let G := GermPullback.sheaf (ConcreteCategory.hom g) F.presheaf
  let m := (pullbackToGerm g F).hom
  let t := ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).unit.app F).hom.app
    (op (U i.val)) s
  have hn := m.naturality a.op
  have hp : m.app (op ⊤) (H.presheaf.map a.op t) =
      G.presheaf.map a.op (m.app (op W) t) :=
    congrArg (fun f ↦ f t) hn
  have hm : m.app (op W) t = GermPullback.ofSection (g := ConcreteCategory.hom g)
      (W := W) (V := U i.val) (fun z ↦ z.2) s :=
    pullbackToGerm_unit g F (U i.val) s
  change m.app (op ⊤) (H.presheaf.map a.op t) = _
  rw [hp, hm]
  exact GermPullback.ext fun _ ↦ rfl

/-- The points at which two sections have the same germ form an open. -/
private lemma isOpen_germ_agree_two {X : Type u} [TopologicalSpace X]
    (F : (TopCat.of X).Presheaf (Type u)) (U V : Opens X)
    (s : F.obj (op U)) (t : F.obj (op V)) :
    IsOpen {x : X | ∃ (hxU : x ∈ U) (hxV : x ∈ V),
      F.germ U x hxU s = F.germ V x hxV t} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨hxU, hxV, he⟩ := hx
  obtain ⟨W, hxW, iU, iV, hw⟩ := F.germ_eq x hxU hxV s t he
  refine ⟨W, ?_, W.isOpen, hxW⟩
  intro y hy
  refine ⟨iU.le hy, iV.le hy, ?_⟩
  rw [← F.germ_res_apply iU y hy s, ← F.germ_res_apply iV y hy t, hw]

/-- A family of compatible germs on `E` is locally the family of germs of a section on an open of
`X`. -/
private lemma germPullback_local_section {X : Type u} [TopologicalSpace X]
    (F : (TopCat.of X).Presheaf (Type u)) (E : Set X)
    (σ : (GermPullback.sheaf
      (ConcreteCategory.hom (DCAG.subsetInclusion (TopCat.of X) E)) F).presheaf.obj
      (op ⊤)) (x : E) :
    ∃ (V : Opens X) (_ : x.1 ∈ V) (s : F.obj (op V)),
      ∀ (y : E) (hy : y.1 ∈ V),
        σ.1 (⟨y, trivial⟩ : (⊤ : Opens E)) =
          (⟨y.1, F.germ V y.1 hy s⟩ : GermPullback.Germs F) := by
  obtain ⟨W, hxW, i, V, hV, s, hs⟩ :=
    GermPullback.exists_repr σ (show x ∈ (⊤ : Opens E) from trivial)
  obtain ⟨B, hBo, hB⟩ := isOpen_induced_iff.mp W.isOpen
  let A : Opens X := ⟨B ∩ V, hBo.inter V.isOpen⟩
  have hAV : A ≤ V := Set.inter_subset_right
  have hxB : x.1 ∈ B := show x ∈ (Subtype.val ⁻¹' B : Set E) from hB.symm ▸ hxW
  have hxA : x.1 ∈ A := ⟨hxB, hV ⟨x, hxW⟩⟩
  refine ⟨A, hxA, F.map (homOfLE hAV).op s, ?_⟩
  intro y hyA
  have hyW : y ∈ W := by
    change y ∈ (W : Set E)
    rw [← hB]
    exact hyA.1
  have hyV : y.1 ∈ V := hV ⟨y, hyW⟩
  have hσ := hs (⟨y, hyW⟩ : W)
  have hg := F.germ_res_apply (homOfLE hAV) y.1 hyA s
  change σ.1 (⟨y, trivial⟩ : (⊤ : Opens E)) =
    (⟨y.1, F.germ V y.1 hyV s⟩ : GermPullback.Germs F) at hσ
  exact hσ.trans (congrArg (fun ξ ↦ (⟨y.1, ξ⟩ : GermPullback.Germs F)) hg.symm)

/-- A family of compatible germs on a subset of a scheme is locally the family of germs of a section
on a quasi-compact open. -/
private lemma germPullback_local_compact_section
    {X : AlgebraicGeometry.Scheme.{u}} (F : X.toTopCat.Sheaf (Type u))
    (E : Set X)
    (σ : (GermPullback.sheaf (ConcreteCategory.hom (DCAG.subsetInclusion (TopCat.of X) E))
      F.presheaf).presheaf.obj (op ⊤)) (x : E) :
    ∃ (V : Opens X), IsCompact (V : Set X) ∧
      ∃ (_ : x.1 ∈ V) (s : F.presheaf.obj (op V)),
      ∀ (y : E) (hy : y.1 ∈ V),
        σ.1 (⟨y, trivial⟩ : (⊤ : Opens E)) =
          (⟨y.1, F.presheaf.germ V y.1 hy s⟩ : GermPullback.Germs F.presheaf) := by
  obtain ⟨W, hxW, s, hs⟩ := germPullback_local_section F.presheaf E σ x
  obtain ⟨A, hAc, hAo, hAx, hAW⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between
      (K := {x.1}) (U := (W : Set X)) isCompact_singleton W.isOpen (by rintro _ rfl; exact hxW)
  let V : Opens X := ⟨A, hAo⟩
  have hVW : V ≤ W := hAW
  have hxV : x.1 ∈ V := hAx (Set.mem_singleton x.1)
  refine ⟨V, hAc, hxV, F.presheaf.map (homOfLE hVW).op s, ?_⟩
  intro y hyV
  exact (hs y (hVW hyV)).trans (congrArg (fun ξ ↦ (⟨y.1, ξ⟩ : GermPullback.Germs F.presheaf))
    (F.presheaf.germ_res_apply (homOfLE hVW) y.1 hyV s).symm)

/-- Two sections `s` and `t` on quasi-compact opens `V` and `W` with the same germs on `E ∩ V ∩ W`
have the same germs on some `U k ∩ V ∩ W`. -/
private lemma exists_stage_germ_agree_on_compact_overlap
    {X : AlgebraicGeometry.Scheme.{u}} {I : Type u}
    [QuasiSeparatedSpace X] [Nonempty I]
    (F : X.toTopCat.Sheaf (Type u)) (U : I → Opens X)
    (hqc : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j)
    (E : Set X) (hE : E = ⋂ i, (U i : Set X))
    (V W : Opens X) (hV : IsCompact (V : Set X)) (hW : IsCompact (W : Set X))
    (s : F.presheaf.obj (op V)) (t : F.presheaf.obj (op W))
    (h : ∀ (x : E) (hxV : x.1 ∈ V) (hxW : x.1 ∈ W),
      F.presheaf.germ V x.1 hxV s = F.presheaf.germ W x.1 hxW t) :
    ∃ k : I, ∀ (p : X) (_ : p ∈ U k) (hpV : p ∈ V) (hpW : p ∈ W),
      F.presheaf.germ V p hpV s = F.presheaf.germ W p hpW t := by
  have hVW : IsCompact ((V ⊓ W : Opens X) : Set X) :=
    QuasiSeparatedSpace.inter_isCompact _ _ V.isOpen hV W.isOpen hW
  obtain ⟨k, hk⟩ := exists_opens_le_of_iInter_subset (fun i ↦ U i ⊓ (V ⊓ W))
    (fun i ↦ QuasiSeparatedSpace.inter_isCompact _ _ (U i).isOpen (hqc i) (V ⊓ W).isOpen hVW)
    (fun i j ↦ (hdir i j).imp fun k hk x hx ↦ ⟨⟨(hk hx.1).1, hx.2⟩, (hk hx.1).2, hx.2⟩)
    (E ∩ (V ⊓ W : Opens X)) (by rw [hE, Set.iInter_inter]; rfl)
    ⟨_, isOpen_germ_agree_two F.presheaf V W s t⟩
    fun x hx ↦ ⟨hx.2.1, hx.2.2, h ⟨x, hx.1⟩ hx.2.1 hx.2.2⟩
  exact ⟨k, fun p hp hpV hpW ↦ (hk ⟨hp, hpV, hpW⟩).2.2⟩

/-- Every family of compatible germs on `E` is given by sections with the same germs on the members
of an open covering of some `U i`. -/
private lemma exists_stage_covering_of_germs
    {X : AlgebraicGeometry.Scheme.{u}} {I : Type u}
    [QuasiSeparatedSpace X] [Nonempty I]
    (F : X.toTopCat.Sheaf (Type u)) (U : I → Opens X)
    (hqc : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j)
    (E : Set X) (hE : E = ⋂ i, (U i : Set X))
    (σ : (GermPullback.sheaf (ConcreteCategory.hom (DCAG.subsetInclusion (TopCat.of X) E))
      F.presheaf).presheaf.obj (op ⊤)) :
    ∃ (i : I) (T : Type u) (A : T → Opens X) (r : ∀ x, F.presheaf.obj (op (A x))),
      (∀ x, A x ≤ U i) ∧ (∀ p ∈ U i, ∃ x, p ∈ A x) ∧
      (∀ x y p (hx : p ∈ A x) (hy : p ∈ A y),
        F.presheaf.germ (A x) p hx (r x) = F.presheaf.germ (A y) p hy (r y)) ∧
      ∀ x (y : E) (hy : y.1 ∈ A x), σ.1 (⟨y, trivial⟩ : (⊤ : Opens E)) =
        (⟨y.1, F.presheaf.germ (A x) y.1 hy (r x)⟩ : GermPullback.Germs F.presheaf) := by
  have : IsDirectedOrder (intersectionIndex U) := ⟨fun i j ↦ (hdir i.val j.val).elim fun k hk ↦
    ⟨⟨k⟩, hk.trans Set.inter_subset_left, hk.trans Set.inter_subset_right⟩⟩
  choose V hVc hx s hs using fun x : E ↦ germPullback_local_compact_section F E σ x
  obtain ⟨T, hT⟩ := (isCompact_iInter_opens U hqc hdir E hE).elim_finite_subcover
    (fun x : E ↦ (V x : Set X)) (fun x ↦ (V x).isOpen) fun p hp ↦
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hx ⟨p, hp⟩⟩
  obtain ⟨c, hc⟩ := exists_opens_le_of_iInter_subset U hqc hdir E hE
    ⟨⋃ x ∈ T, (V x : Set X), isOpen_biUnion fun x _ ↦ (V x).isOpen⟩ hT
  choose k hk using fun x y : T ↦ exists_stage_germ_agree_on_compact_overlap F U hqc hdir E hE
    (V x.1) (V y.1) (hVc x.1) (hVc y.1) (s x.1) (s y.1) fun p hpX hpY ↦
      SpectralSheafSystem.germs_snd_eq ((hs x.1 p hpX).symm.trans (hs y.1 p hpY))
  obtain ⟨m, hm⟩ := Finite.exists_le fun a : Option (T × T) ↦
    (⟨a.elim c fun xy ↦ k xy.1 xy.2⟩ : intersectionIndex U)
  refine ⟨m.val, T, fun x ↦ U m.val ⊓ V x.1,
    fun x ↦ F.presheaf.map (homOfLE inf_le_right).op (s x.1), fun x ↦ inf_le_left,
    fun p hp ↦ ?_, fun x y p hpX hpY ↦ ?_, fun x y hy ↦ ?_⟩
  · obtain ⟨x, hxT, hpV⟩ := Set.mem_iUnion₂.mp (hc (hm none hp))
    exact ⟨⟨x, hxT⟩, hp, hpV⟩
  · rw [F.presheaf.germ_res_apply, F.presheaf.germ_res_apply]
    exact hk x y p (hm (some (x, y)) hpX.1) hpX.2 hpY.2
  · rw [F.presheaf.germ_res_apply]
    exact hs x.1 y hy.2

/-- Every family of compatible germs on `E` comes from a section on some `U i`. -/
private lemma germPullback_stage_surjective
    {X : AlgebraicGeometry.Scheme.{u}} {I : Type u}
    [QuasiSeparatedSpace X] [Nonempty I]
    (F : X.toTopCat.Sheaf (Type u)) (U : I → Opens X)
    (hqc : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j)
    (E : Set X) (hE : E = ⋂ i, (U i : Set X))
    (σ : (GermPullback.sheaf (ConcreteCategory.hom (DCAG.subsetInclusion (TopCat.of X) E))
      F.presheaf).presheaf.obj (op ⊤)) :
    ∃ (i : I) (s : F.presheaf.obj (op (U i))),
      GermPullback.ofSection (g := ConcreteCategory.hom (DCAG.subsetInclusion (TopCat.of X) E))
        (W := ⊤) (V := U i)
        (fun z ↦ subset_of_eq_iInter hE i z.1.2) s = σ := by
  obtain ⟨i, T, A, r, hA, hcov, hr, hσ⟩ := exists_stage_covering_of_germs F U hqc hdir E hE σ
  obtain ⟨t, ht⟩ := SpectralSheafSystem.exists_section_of_germ_agree F (U i) A hA hcov r hr
  refine ⟨i, t, GermPullback.ext fun z ↦ ?_⟩
  have hz : z.1.1 ∈ U i := subset_of_eq_iInter hE i z.1.2
  obtain ⟨x, hx⟩ := hcov _ hz
  change (⟨z.1.1, F.presheaf.germ (U i) z.1.1 hz t⟩ : GermPullback.Germs F.presheaf) = σ.1 z
  rw [ht x z.1.1 hx hz]
  exact (hσ x z.1 hx).symm

/-- Two sections with the same germs on `E` are equal in `colim Γ(U i, F)`. -/
private lemma colimit_sections_eq_of_germ_eq
    {X : AlgebraicGeometry.Scheme.{u}} {I : Type u}
    [QuasiSeparatedSpace X] [Nonempty I]
    (F : X.toTopCat.Sheaf (Type u)) (U : I → Opens X)
    (hqc : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j)
    (E : Set X) (hE : E = ⋂ i, (U i : Set X))
    (i j : intersectionIndex U)
    (s : (sectionsDiagram F U).obj i) (t : (sectionsDiagram F U).obj j)
    (he : GermPullback.ofSection
        (g := ConcreteCategory.hom (DCAG.subsetInclusion (TopCat.of X) E))
        (W := ⊤) (V := U i.val)
        (fun z ↦ subset_of_eq_iInter hE i.val z.1.2) s =
      GermPullback.ofSection (g := ConcreteCategory.hom (DCAG.subsetInclusion (TopCat.of X) E))
        (W := ⊤) (V := U j.val)
        (fun z ↦ subset_of_eq_iInter hE j.val z.1.2) t) :
    colimit.ι (sectionsDiagram F U) i s =
      colimit.ι (sectionsDiagram F U) j t := by
  let S : Opens X := ⟨{p | ∃ (hpI : p ∈ U i.val) (hpJ : p ∈ U j.val),
      F.presheaf.germ (U i.val) p hpI s = F.presheaf.germ (U j.val) p hpJ t},
    isOpen_germ_agree_two F.presheaf (U i.val) (U j.val) s t⟩
  have hES : E ⊆ S := by
    intro p hp
    have hpI : p ∈ U i.val := subset_of_eq_iInter hE i.val hp
    have hpJ : p ∈ U j.val := subset_of_eq_iInter hE j.val hp
    have hval := congrArg (fun σ ↦ σ.1 (⟨⟨p, hp⟩, trivial⟩ : (⊤ : Opens E))) he
    change (⟨p, F.presheaf.germ (U i.val) p hpI s⟩ : GermPullback.Germs F.presheaf) =
      ⟨p, F.presheaf.germ (U j.val) p hpJ t⟩ at hval
    exact ⟨hpI, hpJ, SpectralSheafSystem.germs_snd_eq hval⟩
  obtain ⟨k, hk⟩ := exists_opens_le_of_iInter_subset U hqc hdir E hE S hES
  have hkI : U k ≤ U i.val := fun p hp ↦ (hk hp).1
  have hkJ : U k ≤ U j.val := fun p hp ↦ (hk hp).2.1
  let ik : intersectionIndex U := ⟨k⟩
  let fi : i ⟶ ik := homOfLE hkI
  let fj : j ⟶ ik := homOfLE hkJ
  apply Types.colimit_sound' fi fj
  apply TopCat.Presheaf.section_ext F (U k)
  intro p hp
  have hg := (hk hp).2.2
  change F.presheaf.germ (U i.val) p (hkI hp) s =
    F.presheaf.germ (U j.val) p (hkJ hp) t at hg
  change F.presheaf.germ (U k) p hp
      (F.presheaf.map (homOfLE hkI).op s) =
    F.presheaf.germ (U k) p hp
      (F.presheaf.map (homOfLE hkJ).op t)
  exact (F.presheaf.germ_res_apply (homOfLE hkI) p hp s).trans
    (hg.trans (F.presheaf.germ_res_apply (homOfLE hkJ) p hp t).symm)

/-- Let `E` be the intersection of a nonempty directed family of quasi-compact opens `U i` of a
quasi-separated scheme. Then `Γ(E, F) = colim Γ(U i, F)` for every sheaf of sets `F`. -/
@[stacks 0APH]
theorem colimit_sections_equiv_sections_iInter
    {X : AlgebraicGeometry.Scheme.{u}} {I : Type u}
    [QuasiSeparatedSpace X] [Nonempty I]
    (F : X.toTopCat.Sheaf (Type u)) (U : I → Opens X)
    (hqc : ∀ i, IsCompact (U i : Set X))
    (hdir : ∀ i j, ∃ k, (U k : Set X) ⊆ U i ∩ U j) (E : Set X)
    (hE : E = ⋂ i, (U i : Set X)) :
    ∃ e : colimit (sectionsDiagram F U) ≃ sectionsOnSubset E F,
      ∀ (i : intersectionIndex U) (s : (sectionsDiagram F U).obj i),
        e (colimit.ι (sectionsDiagram F U) i s) =
          stageToSubset F U E
            (fun j ↦ by rw [hE]; exact Set.iInter_subset _ j) i s := by
  classical
  let hEi := subset_of_eq_iInter hE
  let g := DCAG.subsetInclusion (TopCat.of X) E
  let m := (pullbackToGerm g F).hom.app (op ⊤)
  have hm : Function.Injective m := by
    have : IsIso (pullbackToGerm g F) := DCAG.GermPullbackComparison.pullbackToGerm_isIso g F
    have : IsIso (pullbackToGerm g F).hom := by
      change IsIso ((TopCat.Sheaf.forget (Type u) (TopCat.of E)).map
        (pullbackToGerm g F))
      infer_instance
    have : IsIso m := NatIso.isIso_app_of_isIso _ _
    exact ((isIso_iff_bijective m).mp inferInstance).injective
  let φ := canonicalMap F U E hEi
  have hφinj : Function.Injective φ := by
    intro a b hab
    obtain ⟨i, s, ha⟩ := Types.jointly_surjective' a
    obtain ⟨j, t, hb⟩ := Types.jointly_surjective' b
    rw [← ha, ← hb] at hab ⊢
    have h := congrArg m hab
    rw [canonicalMap_ι, canonicalMap_ι,
      pullbackToGerm_stageToSubset, pullbackToGerm_stageToSubset] at h
    exact colimit_sections_eq_of_germ_eq F U hqc hdir E hE i j s t h
  have hφsurj : Function.Surjective φ := by
    intro y
    obtain ⟨i, s, hs⟩ := germPullback_stage_surjective F U hqc hdir E hE (m y)
    refine ⟨colimit.ι (sectionsDiagram F U) (⟨i⟩ : intersectionIndex U) s, ?_⟩
    exact hm ((congrArg m (canonicalMap_ι F U E hEi ⟨i⟩ s)).trans
      ((pullbackToGerm_stageToSubset F U E hEi ⟨i⟩ s).trans hs))
  exact ⟨Equiv.ofBijective φ ⟨hφinj, hφsurj⟩, canonicalMap_ι F U E hEi⟩

end AlgebraicGeometry
