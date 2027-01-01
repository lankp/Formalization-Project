/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/
LocallyConstructibleLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.Category.Ring.FiniteSubalgebras
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import Preliminaries.Topology.Constructible.MeetConstructible
public import Preliminaries.Topology.Noetherian.ConstructibleDichotomy
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.Clopen
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible
import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.GeneralizationModel

/-!
# The union of the connected components of the fibres meeting a section is constructible

Let `f : X ⟶ Y` be a morphism of finite presentation with a section. The union `X⁰` of the connected
components of the fibres that meet the section is locally constructible in `X`.

## Main results

* `AlgebraicGeometry.ConnectedAlongSection.isLocallyConstructible_locus`: the union of the
  components of the fibres that meet a section is locally constructible, for a morphism of finite
  presentation ([Stacks, Tag 055P]).

## References

* [Stacks Project, Lemma 37.29.4 (Tag 055P)](https://stacks.math.columbia.edu/tag/055P)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace ConnectedAlongSection

/-! ### Constructibility over a Noetherian base -/

/-- The intersection of a preirreducible set with an open set is preirreducible. -/
private theorem isPreirreducible_inter_isOpen {α : Type*} [TopologicalSpace α] {Z O : Set α}
    (hZ : IsPreirreducible Z) (hO : IsOpen O) : IsPreirreducible (Z ∩ O) := by
  rintro A B hA hB ⟨a, haW, haA⟩ ⟨b, hbW, hbB⟩
  obtain ⟨c, hcZ, hcOA, hcOB⟩ := hZ (O ∩ A) (O ∩ B) (hO.inter hA) (hO.inter hB)
    ⟨a, haW.1, haW.2, haA⟩ ⟨b, hbW.1, hbW.2, hbB⟩
  exact ⟨c, ⟨hcZ, hcOA.1⟩, hcOA.2, hcOB.2⟩

/-- On every irreducible closed subset `Z` of the source the locus `X⁰` contains a nonempty open of
`Z`, or it is not dense in `Z`: it is open and closed in the trace of `Z` on a neighbourhood of the
generic point of `Z` ([Stacks, Tag 055N]). This is the condition of
`isConstructible_iff_containsNonemptyOpenOf_or_not_isDenseIn` ([Stacks, Tag 053Z]). -/
private theorem containsNonemptyOpenOf_or_not_isDenseIn_locus (D : ConnectedAlongSection.{u})
    [LocallyOfFiniteType D.f] [QuasiCompact D.f] (Z : Set D.X) (hZ : IsIrreducible Z)
    (hZclosed : IsClosed Z) : ContainsNonemptyOpenOf D.locus Z ∨ ¬ IsDenseIn D.locus Z := by
  let x : D.X := hZ.genericPoint
  have hZx : closure {x} = Z := hZ.closure_genericPoint hZclosed
  have hxZ : x ∈ Z := hZx ▸ subset_closure rfl
  obtain ⟨V, ⟨⟨z, hzV⟩⟩, hVcl⟩ := D.exists_open_isClopen_locus (D.f x)
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp V.isOpen
  have hV (a : closure {D.f x}) : a ∈ V ↔ a.1 ∈ U := (Set.ext_iff.1 he a).symm
  have hxU : D.f x ∈ U := by
    obtain ⟨a, haU, rfl⟩ := (mem_closure_iff.mp z.2) U hU ((hV z).1 hzV)
    exact haU
  let O : Set D.X := D.f ⁻¹' U
  have hO : IsOpen O := hU.preimage D.f.continuous
  have himage (w) (hw : w ∈ Z) : D.f w ∈ closure ({D.f x} : Set D.Y) :=
    specializes_iff_mem_closure.1 ((specializes_iff_mem_closure.2 (hZx ▸ hw)).map D.f.continuous)
  let j : ↥(Z ∩ O) → {w : D.X // D.f w ∈ Set.range (fun z : V ↦ (z.1.1 : D.Y))} :=
    fun w ↦ ⟨w.1, ⟨⟨⟨_, himage w.1 w.2.1⟩, (hV _).2 w.2.2⟩, rfl⟩⟩
  have hclopen : IsClopen {w : ↥(Z ∩ O) | w.1 ∈ D.locus} :=
    hVcl.preimage (f := j) (continuous_subtype_val.subtype_mk _)
  have : PreirreducibleSpace ↥(Z ∩ O) := Subtype.preirreducibleSpace
    (isPreirreducible_inter_isOpen hZ.2 hO)
  rcases isClopen_iff.mp hclopen with hE | hE
  · refine .inr fun hdense ↦ ?_
    obtain ⟨a, haO, haD, haZ⟩ := (mem_closure_iff.mp (hdense hxZ)) O hO hxU
    exact Set.eq_empty_iff_forall_notMem.1 hE ⟨a, haZ, haO⟩ haD
  · exact .inl ⟨O, hO, ⟨x, hxU, hxZ⟩,
      fun a ha ↦ ⟨Set.eq_univ_iff_forall.1 hE ⟨a, ha.2, ha.1⟩, ha.2⟩⟩

/-- The locus `X⁰` is constructible whenever the source is a
Noetherian space. -/
private theorem isConstructible_locus_of_noetherianSpace
    (D : ConnectedAlongSection.{u})
    [TopologicalSpace.NoetherianSpace D.X] [LocallyOfFiniteType D.f] [QuasiCompact D.f] :
    Topology.IsConstructible D.locus :=
  (isConstructible_iff_containsNonemptyOpenOf_or_not_isDenseIn D.locus).2
    (containsNonemptyOpenOf_or_not_isDenseIn_locus D)

/-! ### The case of an affine base -/

/-- The locus `X⁰` is locally constructible for a morphism of finite presentation to an affine
scheme with a section. -/
private theorem isLocallyConstructible_locus_over_spec {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (s : Spec R ⟶ X) (hsec : s ≫ f = 𝟙 (Spec R)) (hf : FinitePresentation f) :
    Topology.IsLocallyConstructible (ConnectedAlongSection.locus ⟨X, Spec R, f, s, hsec⟩) := by
  obtain ⟨D₀, g', g, _, hf₀, -, hpb, hs⟩ := exists_isNoetherian_model f s hsec hf
  have := hf₀.1
  have := hf₀.2.1
  have : CompactSpace D₀.X := QuasiCompact.compactSpace_of_compactSpace D₀.f
  have : IsLocallyNoetherian D₀.X := LocallyOfFiniteType.isLocallyNoetherian D₀.f
  have : IsNoetherian D₀.X := AlgebraicGeometry.IsNoetherian.mk
  rw [locus_eq_preimage_of_isPullback D₀ ⟨X, Spec R, f, s, hsec⟩ g' g hpb hs]
  exact isLocallyConstructible_preimage g'
    (isConstructible_locus_of_noetherianSpace D₀).isLocallyConstructible

/-! ### The general case -/

/-- **Tag 055P**: for a morphism of finite presentation with a section, the union of the connected
components of the fibres that meet the section is locally constructible. -/
@[stacks 055P]
theorem isLocallyConstructible_locus
    (D : ConnectedAlongSection.{u})
    [LocallyOfFinitePresentation D.f] [QuasiCompact D.f] [QuasiSeparated D.f] :
    Topology.IsLocallyConstructible D.locus := by
  let 𝒰 := D.Y.affineCover
  refine .of_isOpenCover (Scheme.OpenCover.isOpenCover_opensRange (𝒰.pullback₁ D.f))
    fun i : 𝒰.I₀ ↦ ?_
  let D' := D.baseChange (𝒰.f i)
  let g : D'.X ⟶ D.X := pullback.fst D.f (𝒰.f i)
  have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  have : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (pullback.fst D.f (𝒰.f i)))
  have hD' : Topology.IsLocallyConstructible D'.locus :=
    isLocallyConstructible_locus_over_spec D'.f D'.s D'.section_fac
      (finitePresentation_pullback_snd _ _ ⟨inferInstance, inferInstance, inferInstance⟩)
  have hg : g ∘ g.isoOpensRange.inv = Subtype.val :=
    funext fun z ↦ congrArg (fun k : g.opensRange.toScheme ⟶ D.X ↦ k z) g.isoOpensRange_inv_comp
  have h : g.isoOpensRange.inv ⁻¹' D'.locus = Subtype.val ⁻¹' D.locus :=
    (congrArg (g.isoOpensRange.inv ⁻¹' ·) (D.locus_baseChange (𝒰.f i))).trans
      (congrArg (· ⁻¹' D.locus) hg)
  exact h ▸ hD'.preimage_of_isOpenEmbedding g.isoOpensRange.inv.isOpenEmbedding

end ConnectedAlongSection

end AlgebraicGeometry
